(* This file is part of the Catala compiler, a specification language for tax
   and social benefits computation rules. Copyright (C) 2020 Inria, contributor:
   Denis Merigoux <denis.merigoux@inria.fr>, Alain Delaët-Tixeuil
   <alain.delaet--tixeuil@inria.fr>

   Licensed under the Apache License, Version 2.0 (the "License"); you may not
   use this file except in compliance with the License. You may obtain a copy of
   the License at

   http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS, WITHOUT
   WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
   License for the specific language governing permissions and limitations under
   the License. *)

open Catala_utils
open Shared_ast

(* A computation carries a fatal bit. A default-typed payload also has a
   presence bit, so absence can be passed as a value to a scope or a function. *)
type layout =
  | No_payload
  | Bit
  | Signed of int
  | Product of layout list
  | Array of int * layout
  | Sum of layout list
  | Default of layout

let reject ~pos fmt = Message.error ~pos ("SystemVerilog: " ^^ fmt)
let max_width = 0x7fff_ffff

let checked_width pos n =
  if n < 1 || n > max_width then
    reject ~pos "the required packed width exceeds the SystemVerilog limit";
  n

let tag_width cases = max 1 (Z.numbits (Z.of_int (List.length cases - 1)))

let rec width pos = function
  | No_payload | Bit -> 1
  | Signed bits -> checked_width pos bits
  | Product fields -> max 1 (fields_width pos fields)
  | Array (length, element) ->
    let bits = width pos element in
    if length > max_width / bits then
      reject ~pos "the array exceeds the SystemVerilog packed width limit";
    max 1 (length * bits)
  | Sum cases -> checked_width pos (tag_width cases + fields_width pos cases)
  | Default payload -> checked_width pos (1 + width pos payload)

and fields_width pos layouts =
  List.fold_left
    (fun offset field -> checked_width pos (offset + width pos field))
    0 layouts

let rec merge pos a b =
  match a, b with
  | No_payload, shape | shape, No_payload -> shape
  | Bit, Bit -> Bit
  | Signed a, Signed b -> Signed (max a b)
  | Product a, Product b -> Product (List.map2 (merge pos) a b)
  | Sum a, Sum b -> Sum (List.map2 (merge pos) a b)
  | Default a, Default b -> Default (merge pos a b)
  | Array (n, a), Array (m, b) ->
    if n <> m then
      reject ~pos "an array must have one static length (here %d and %d)" n m;
    Array (n, merge pos a b)
  | _ -> reject ~pos "incompatible packed value layouts"

let constructors ctx = function
  | TEnum name, _ ->
    EnumConstructor.Map.bindings (EnumName.Map.find name ctx.ctx_enums)
  | TOption ty, pos ->
    [
      ConstantNames.none_constr, (TLit TUnit, pos); ConstantNames.some_constr, ty;
    ]
  | _, pos -> reject ~pos "expected an enumeration"

let fields ctx name =
  StructField.Map.bindings (StructName.Map.find name ctx.ctx_structs)

let rec layout_of_type ~port ctx ((ty, pos) as typ) =
  let layout = layout_of_type ~port ctx in
  match ty with
  | TLit (TUnit | TBool) -> Bit
  | TLit (TInt | TMoney) -> if port then Signed 64 else No_payload
  | TTuple tys -> Product (List.map layout tys)
  | TStruct name ->
    Product (List.map (fun (_, ty) -> layout ty) (fields ctx name))
  | TEnum _ | TOption _ ->
    Sum (List.map (fun (_, ty) -> layout ty) (constructors ctx typ))
  | TArray _ ->
    if port then
      reject ~pos "the length of an array input must be statically known";
    No_payload
  | TDefault ty -> Default (layout ty)
  | _ -> reject ~pos "type %a is outside the supported fragment" Print.typ typ

let rec check_output_layout ctx (ty, pos) layout =
  match ty, layout with
  | TArray _, No_payload ->
    reject ~pos "the length of an array output must be statically known"
  | TArray elt, Array (length, layout) when length > 0 ->
    check_output_layout ctx elt layout
  | TTuple tys, Product layouts ->
    List.iter2 (check_output_layout ctx) tys layouts
  | TStruct name, Product layouts ->
    List.iter2
      (fun (_, ty) -> check_output_layout ctx ty)
      (fields ctx name) layouts
  | _ -> ()

type signal = { name : string; low : int; bits : int; whole : bool }

let signal name bits = { name; low = 0; bits; whole = true }

let slice signal low bits =
  if low = 0 && bits = signal.bits then signal
  else { signal with low = signal.low + low; bits; whole = false }

let show { name; low; bits; whole } =
  if whole then name
  else if bits = 1 then Printf.sprintf "%s[%d]" name low
  else Printf.sprintf "%s[%d:%d]" name (low + bits - 1) low

let concat = function
  | [] -> "1'b0"
  | [field] -> field
  | fields -> "{" ^ String.concat ", " fields ^ "}"

let pack fields = concat (List.rev fields)
let zero = "1'b0"

let or_ bits =
  match List.filter (( <> ) zero) bits with
  | [] -> zero
  | [bit] -> bit
  | bits -> "(" ^ String.concat " | " bits ^ ")"

let mux test yes no = Printf.sprintf "(%s ? %s : %s)" test yes no

let literal bits n =
  Printf.sprintf "%d'h%s" bits (Z.format "%x" (Z.extract n 0 bits))

let signed_literal n =
  let bits = 1 + Z.numbits (if Z.sign n < 0 then Z.lognot n else n) in
  Signed bits, literal bits n

let signed bits data = Printf.sprintf "%d'($signed(%s))" bits data

let declaration ?(signed = false) bits name =
  let typ = if signed then "logic signed" else "logic" in
  if bits = 1 then typ ^ " " ^ name
  else Printf.sprintf "%s [%d:0] %s" typ (bits - 1) name

type circuit = {
  mutable wires : (signal * string) list;
  mutable next_wire : int;
}

let wire circuit bits rhs =
  let name = "v" ^ string_of_int circuit.next_wire in
  circuit.next_wire <- circuit.next_wire + 1;
  let net = signal name bits in
  circuit.wires <- (net, rhs) :: circuit.wires;
  net

type value = { layout : layout; data : signal; fatal : string }

let value circuit pos layout fatal rhs =
  { layout; data = wire circuit (width pos layout) rhs; fatal }

let split pos layouts data =
  let _, fields =
    List.fold_left_map
      (fun offset layout ->
        let bits = width pos layout in
        offset + bits, slice data offset bits)
      0 layouts
  in
  fields

(* Repack values only when control flow or an array needs a common layout.
   Numeric fields are always widened with their sign. *)
let rec repack pos from target data =
  if from = target then show data
  else
    match from, target with
    | No_payload, _ -> literal (width pos target) Z.zero
    | Signed _, Signed bits -> signed bits (show data)
    | Product from, Product target -> pack (repack_fields pos from target data)
    | Array (n, from), Array (_, target) ->
      pack
        (repack_fields pos
           (List.init n (fun _ -> from))
           (List.init n (fun _ -> target))
           data)
    | Sum from, Sum target ->
      let tag = slice data (fields_width pos from) (tag_width from) in
      concat (show tag :: List.rev (repack_fields pos from target data))
    | Default from, Default target ->
      let present = slice data (width pos from) 1 in
      concat
        [show present; repack pos from target (slice data 0 (width pos from))]
    | _ -> reject ~pos "incompatible packed value layouts"

and repack_fields pos from target data =
  List.map2
    (fun (layout, data) target -> repack pos layout target data)
    (List.combine from (split pos from data))
    target

let select circuit pos test yes no =
  let layout = merge pos yes.layout no.layout in
  let fatal =
    if yes.fatal = no.fatal then yes.fatal
    else show (wire circuit 1 (mux test yes.fatal no.fatal))
  in
  value circuit pos layout fatal
    (mux test
       (repack pos yes.layout layout yes.data)
       (repack pos no.layout layout no.data))

let with_fatal circuit bits result =
  let fatal = or_ (result.fatal :: bits) in
  {
    result with
    fatal =
      (if fatal = result.fatal then fatal else show (wire circuit 1 fatal));
  }

let strict circuit values =
  with_fatal circuit (List.map (fun v -> v.fatal) values)

let aggregate circuit pos layout fields =
  let result =
    value circuit pos layout zero
      (pack (List.map (fun v -> show v.data) fields))
  in
  strict circuit fields result

let array circuit pos values =
  let element =
    List.fold_left (fun shape v -> merge pos shape v.layout) No_payload values
  in
  let layout = Array (List.length values, element) in
  let data =
    pack (List.map (fun v -> repack pos v.layout element v.data) values)
  in
  strict circuit values (value circuit pos layout zero data)

let present pos layout data = show (slice data (width pos layout) 1)

let default_payload ~pos v =
  match v.layout with
  | Default layout -> layout, present pos layout v.data
  | _ -> reject ~pos "expected a default-typed result"

let resolve_default circuit pos exceptions baseline =
  (* The second active sibling is fatal even when the payloads agree.
     The baseline has no influence once a sibling applies or fails. *)
  let _, conflict, chosen =
    List.fold_left
      (fun (seen, conflict, chosen) candidate ->
        let _, present = default_payload ~pos candidate in
        let active =
          show
            (wire circuit 1
               (Printf.sprintf "(%s & ~%s)" present candidate.fatal))
        in
        let multiple = Printf.sprintf "(%s & %s)" seen active in
        ( show (wire circuit 1 (or_ [seen; active])),
          show (wire circuit 1 (or_ [conflict; candidate.fatal; multiple])),
          select circuit pos active candidate chosen ))
      (zero, zero, baseline) exceptions
  in
  with_fatal circuit [conflict] chosen

type expr = typed Ast.expr

type binding =
  | Value of value
  | Function of (expr, binding) Var.Map.t * (expr, expr) mbinder

let find env pos var =
  match Var.Map.find_opt var env with
  | Some binding -> binding
  | None -> reject ~pos "a call or reference could not be resolved statically"

let rec bind_function env (e : expr) =
  match Mark.remove e with
  | EAbs { binder; _ } -> Function (env, binder)
  | EVar var -> find env (Expr.pos e) var
  | EAppOp { op = Tag _, _; args = [e]; _ } -> bind_function env e
  | _ ->
    reject ~pos:(Expr.pos e) "expected a statically resolved local function"

let is_function ty =
  match Mark.remove ty with TArrow _ | TForAll _ -> true | _ -> false

let project pos aggregate layouts index =
  let layout = List.nth layouts index in
  let data = List.nth (split pos layouts aggregate.data) index in
  { aggregate with layout; data }

let array_shape ~pos v =
  match v.layout with
  | Array (n, layout) -> n, layout
  | _ -> reject ~pos "the array length must be statically known"

let array_element pos v layout index =
  let bits = width pos layout in
  { v with layout; data = slice v.data (index * bits) bits }

let array_elements ~pos v =
  let n, layout = array_shape ~pos v in
  List.init n (array_element pos v layout)

let number_bits ~pos v =
  match v.layout with
  | Signed bits -> bits
  | No_payload -> 1
  | _ -> reject ~pos "expected an integer or money amount"

let compile_primitive circuit pos (op : dcalc operator) args =
  let data v = show v.data in
  let unary op v = Bit, Printf.sprintf "(%s%s)" op (data v) in
  let binary op a b = Bit, Printf.sprintf "(%s %s %s)" (data a) op (data b) in
  let arithmetic op result_bits a b =
    let bits = checked_width pos result_bits in
    ( Signed bits,
      Printf.sprintf "(%s %s %s)"
        (signed bits (data a))
        op
        (signed bits (data b)) )
  in
  let bits = number_bits ~pos in
  let layout, rhs =
    match op, args with
    | Not, [v] -> unary "~" v
    | And, [a; b] -> binary "&" a b
    | Or, [a; b] -> binary "|" a b
    | Xor, [a; b] -> binary "^" a b
    | (Minus_int | Minus_mon), [v] ->
      let bits = checked_width pos (bits v + 1) in
      Signed bits, "-" ^ signed bits (data v)
    | (Add_int_int | Add_mon_mon), [a; b] ->
      arithmetic "+" (max (bits a) (bits b) + 1) a b
    | (Sub_int_int | Sub_mon_mon), [a; b] ->
      arithmetic "-" (max (bits a) (bits b) + 1) a b
    | (Mult_int_int | Mult_mon_int), [a; b] ->
      arithmetic "*" (bits a + bits b) a b
    | ToMoney_int, [v] ->
      let factor = value circuit pos (Signed 8) zero "8'd100" in
      arithmetic "*" (bits v + 8) v factor
    | (Eq | Lt | Lte | Gt | Gte), [a; b] ->
      let symbol =
        match op with
        | Eq -> "=="
        | Lt -> "<"
        | Lte -> "<="
        | Gt -> ">"
        | _ -> ">="
      in
      let layout = merge pos a.layout b.layout in
      begin match layout with
      | Signed bits ->
        ( Bit,
          Printf.sprintf "(%s %s %s)"
            (signed bits (data a))
            symbol
            (signed bits (data b)) )
      | Bit | No_payload -> binary symbol a b
      | _ -> reject ~pos "comparison requires scalar operands"
      end
    | _ ->
      reject ~pos "operator %s has no exact lowering in the supported fragment"
        (Operator.name op)
  in
  strict circuit args (value circuit pos layout zero rhs)

let rec compile circuit ctx env (e : expr) =
  let pos = Expr.pos e in
  let lower = compile circuit ctx env in
  let emit layout = value circuit pos layout zero in
  let fallback () = layout_of_type ~port:false ctx (Expr.ty e) in
  let empty layout =
    emit (Default layout) (literal (width pos (Default layout)) Z.zero)
  in
  let tag_info typ constructor =
    let cases = constructors ctx typ in
    let index =
      List.find_index (fun (c, _) -> EnumConstructor.equal constructor c) cases
    in
    Option.get index, cases
  in
  match Mark.remove e with
  | EVar var ->
    begin match find env pos var with
    | Value v -> v
    | Function _ ->
      reject ~pos "functions cannot be represented as hardware values"
    end
  | ELit (LBool b) -> emit Bit (if b then "1'b1" else zero)
  | ELit LUnit -> emit Bit zero
  | ELit (LInt n | LMoney n) ->
    let layout, rhs = signed_literal n in
    emit layout rhs
  | ELit _ ->
    reject ~pos "only Boolean, unit, integer and money literals are supported"
  | EFatalError _ ->
    let layout = fallback () in
    value circuit pos layout "1'b1" (literal (width pos layout) Z.zero)
  | EEmpty ->
    begin match fallback () with
    | Default layout -> empty layout
    | _ -> reject ~pos "expected a default-typed result"
    end
  | EPureDefault e ->
    let v = lower e in
    value circuit pos (Default v.layout) v.fatal (concat ["1'b1"; show v.data])
  | EErrorOnEmpty e ->
    let v = lower e in
    let layout, present = default_payload ~pos v in
    let fatal = or_ [v.fatal; "~" ^ present] in
    {
      layout;
      data = slice v.data 0 (width pos layout);
      fatal = show (wire circuit 1 fatal);
    }
  | EDefault { excepts; just; cons } ->
    let exceptions = List.map lower excepts in
    let justification = lower just in
    let consequence = lower cons in
    let layout, _ = default_payload ~pos consequence in
    let baseline =
      strict circuit [justification]
        (select circuit pos (show justification.data) consequence (empty layout))
    in
    resolve_default circuit pos exceptions baseline
  | EIfThenElse { cond; etrue; efalse } ->
    let cond = lower cond in
    let yes = lower etrue in
    let no = lower efalse in
    strict circuit [cond] (select circuit pos (show cond.data) yes no)
  | ETuple exprs ->
    let values = List.map lower exprs in
    aggregate circuit pos (Product (List.map (fun v -> v.layout) values)) values
  | EStruct { fields; _ } ->
    let values =
      List.map (fun (_, e) -> lower e) (StructField.Map.bindings fields)
    in
    aggregate circuit pos (Product (List.map (fun v -> v.layout) values)) values
  | ETupleAccess { e; index; _ } -> compile_projection pos (lower e) index
  | EStructAccess { name; e; field } ->
    let index =
      List.find_index
        (fun (f, _) -> StructField.equal f field)
        (fields ctx name)
    in
    compile_projection pos (lower e) (Option.get index)
  | EArray es -> array circuit pos (List.map lower es)
  | EInj { e = payload; cons; _ } ->
    let v = lower payload in
    let index, cases = tag_info (Expr.ty e) cons in
    let layouts =
      List.mapi
        (fun i (_, ty) ->
          if i = index then v.layout else layout_of_type ~port:false ctx ty)
        cases
    in
    let payloads =
      List.mapi
        (fun i layout ->
          if i = index then show v.data else literal (width pos layout) Z.zero)
        layouts
    in
    value circuit pos (Sum layouts) v.fatal
      (concat
         (literal (tag_width layouts) (Z.of_int index) :: List.rev payloads))
  | EMatch { e = scrutinee; cases; _ } ->
    let v = lower scrutinee in
    begin match v.layout with
    | Sum layouts ->
      let tag =
        show (slice v.data (fields_width pos layouts) (tag_width layouts))
      in
      let invalid = value circuit pos (fallback ()) "1'b1" "'0" in
      let result =
        List.fold_left
          (fun otherwise (index, (cons, _)) ->
            let branch = EnumConstructor.Map.find cons cases in
            let payload = project pos v layouts index in
            let branch =
              apply circuit ctx pos (bind_function env branch) [Value payload]
            in
            let test =
              Printf.sprintf "(%s == %s)" tag
                (literal (tag_width layouts) (Z.of_int index))
            in
            select circuit pos test branch otherwise)
          invalid
          (List.mapi
             (fun i case -> i, case)
             (constructors ctx (Expr.ty scrutinee)))
      in
      strict circuit [v] result
    | _ -> reject ~pos "expected an enumeration"
    end
  | EApp { f; args; _ } ->
    let f = bind_function env f in
    let args = List.map (compile_binding circuit ctx env) args in
    apply circuit ctx pos f args
  | EAppOp { op = Tag _, _; args = [e]; _ } -> lower e
  | EAppOp { op = ConstructorCheck (_, cons), _; args = [e]; _ } ->
    let v = lower e in
    let index, _ = tag_info (Expr.ty e) cons in
    begin match v.layout with
    | Sum layouts ->
      let bits = tag_width layouts in
      let tag = show (slice v.data (fields_width pos layouts) bits) in
      value circuit pos Bit v.fatal
        (Printf.sprintf "(%s == %s)" tag (literal bits (Z.of_int index)))
    | _ -> reject ~pos "expected an enumeration"
    end
  | EAppOp { op = Length, _; args = [e]; _ } ->
    let v = lower e in
    let length, _ = array_shape ~pos v in
    let layout, rhs = signed_literal (Z.of_int length) in
    value circuit pos layout v.fatal rhs
  | EAppOp { op = ArrayAccess index, _; args = [e]; _ } ->
    let v = lower e in
    let length, layout = array_shape ~pos v in
    if index < 0 || index >= length then
      reject ~pos "array index %d is out of bounds" index;
    array_element pos v layout index
  | EAppOp { op = Concat, _; args = [a; b]; _ } ->
    let a = lower a in
    let b = lower b in
    strict circuit [a; b]
      (array circuit pos (array_elements ~pos a @ array_elements ~pos b))
  | EAppOp { op = Map, _; args = [f; e]; _ } ->
    let f = bind_function env f in
    let v = lower e in
    let result =
      List.map
        (fun element -> apply circuit ctx pos f [Value element])
        (array_elements ~pos v)
    in
    strict circuit [v] (array circuit pos result)
  | EAppOp { op = Fold, _; args = [f; init; e]; _ } ->
    let f = bind_function env f in
    let init = lower init in
    let v = lower e in
    let result =
      List.fold_left
        (fun acc item -> apply circuit ctx pos f [Value acc; Value item])
        init (array_elements ~pos v)
    in
    strict circuit [v] result
  | EAppOp { op = Filter, _; _ } ->
    reject ~pos "filter produces an array whose length is not statically known"
  | EAppOp { op = op, _; args; _ } ->
    compile_primitive circuit pos op (List.map lower args)
  | EAssert _ -> reject ~pos "assertions are outside the supported fragment"
  | EExternal _ ->
    reject ~pos "external definitions cannot be elaborated into a circuit"
  | EAbs _ | EPos _ | EBad ->
    reject ~pos "expression is outside the supported fragment"
  | _ -> .

and compile_projection pos v index =
  match v.layout with
  | Product layouts -> project pos v layouts index
  | _ -> reject ~pos "expected a product layout"

and compile_binding circuit ctx env e =
  if is_function (Expr.ty e) then bind_function env e
  else Value (compile circuit ctx env e)

and apply circuit ctx pos f args =
  match f with
  | Function (env, binder) ->
    let vars, body = Bindlib.unmbind binder in
    if Array.length vars <> List.length args then
      reject ~pos "a call must supply all arguments";
    let env =
      List.fold_left2
        (fun env var arg -> Var.Map.add var arg env)
        env (Array.to_list vars) args
    in
    let result = compile circuit ctx env body in
    let strict_args =
      List.filter_map (function Value v -> Some v | Function _ -> None) args
    in
    strict circuit strict_args result
  | Value _ -> reject ~pos "expected a statically resolved local function"

type port = { label : string; bits : int; signed : bool }

type scope_module = {
  name : string;
  inputs : port list;
  outputs : (port * signal) list;
  fatal : string;
  wires : (signal * string) list;
}

type program = scope_module list

let unique_name used prefix name =
  let base = prefix ^ String.to_id name in
  let rec choose i =
    let name = if i = 0 then base else base ^ "_" ^ string_of_int i in
    if String.Set.mem name !used then choose (i + 1) else name
  in
  let name = choose 0 in
  used := String.Set.add name !used;
  name

let compile_scope ctx items name scope =
  let pos = Mark.get (ScopeName.get_info name) in
  let circuit = { wires = []; next_wire = 0 } in
  let env, top_values =
    List.fold_left
      (fun (env, top_values) (var, item) ->
        let binding =
          match item with
          | ScopeDef (_, body) ->
            bind_function env (Expr.unbox (Scope.to_expr ctx body))
          | Topdef (_, _, _, e) -> compile_binding circuit ctx env e
        in
        let top_values =
          match binding with
          | Value v -> v :: top_values
          | Function _ -> top_values
        in
        Var.Map.add var binding env, top_values)
      (Var.Map.empty, []) items
  in
  let port_names = ref String.Set.empty in
  let port prefix label layout pos =
    let signed = match layout with Signed _ -> true | _ -> false in
    let label = unique_name port_names prefix label in
    { label; bits = width pos layout; signed }
  in
  let inputs, input_values =
    List.split
      (List.map
         (fun (field, ty) ->
           let layout = layout_of_type ~port:true ctx ty in
           (* Dcalc appends [_in] to its synthesized input record fields. *)
           let label = StructField.to_string field in
           let label = String.sub label 0 (String.length label - 3) in
           let port = port "in_" label layout (Mark.get ty) in
           port, { layout; data = signal port.label port.bits; fatal = zero })
         (fields ctx scope.scope_body_input_struct))
  in
  let input =
    aggregate circuit pos
      (Product (List.map (fun v -> v.layout) input_values))
      input_values
  in
  let body = bind_function env (Expr.unbox (Scope.to_expr ctx scope)) in
  let result =
    strict circuit top_values (apply circuit ctx pos body [Value input])
  in
  let outputs =
    match result.layout with
    | Product layouts ->
      let fields = fields ctx scope.scope_body_output_struct in
      List.map2
        (fun ((field, ty), layout) data ->
          check_output_layout ctx ty layout;
          port "out_" (StructField.to_string field) layout (Mark.get ty), data)
        (List.combine fields layouts)
        (split pos layouts result.data)
    | _ -> reject ~pos "a scope must return an output record"
  in
  inputs, outputs, result.fatal, List.rev circuit.wires

(* Elaborate and check the complete design before opening the output file.
   The formatter only prints the validated ports and combinational netlist. *)
let validate ?(scopes = []) (prg : typed Ast.program) =
  let items = List.of_seq (BoundList.to_seq prg.code_items) in
  let module_names = ref String.Set.empty in
  let selected name =
    match scopes with
    | [] -> ScopeName.path name = []
    | _ -> List.exists (ScopeName.equal name) scopes
  in
  let modules =
    List.filter_map
      (function
        | _, ScopeDef (name, scope) when selected name ->
          let inputs, outputs, fatal, wires =
            compile_scope prg.decl_ctx items name scope
          in
          let name = unique_name module_names "catala_" (ScopeName.base name) in
          Some { name; inputs; outputs; fatal; wires }
        | _ -> None)
      items
  in
  if modules = [] then Message.error "SystemVerilog: no local scope to emit";
  modules

let format ppf (modules : program) =
  let open Format in
  fprintf ppf
    "// Generated by Catala from typed Dcalc. Use binary inputs.\n\
     // Numeric inputs are signed 64-bit words. Money is expressed in cents.\n\
     // Numeric outputs use exact signed widths. Output values are valid when \
     fatal is low.\n\
     // Aggregate fields and array elements are packed from low to high bits.\n\
     // Default inputs put the presence bit above the payload. Enum tags sit \
     above\n\
     // the payload slots in constructor declaration order, starting at tag \
     zero.\n";
  List.iter
    (fun (m : scope_module) ->
      let port direction { label; bits; signed } =
        direction ^ " " ^ declaration ~signed bits label
      in
      let ports =
        List.map (port "input") m.inputs
        @ List.map (fun (p, _) -> port "output" p) m.outputs
        @ ["output logic fatal"]
      in
      fprintf ppf "\nmodule %s (\n  %s\n);\n" m.name
        (String.concat ",\n  " ports);
      List.iter
        (fun ((net : signal), rhs) ->
          fprintf ppf "  %s;\n  assign %s = %s;\n"
            (declaration net.bits net.name)
            net.name rhs)
        m.wires;
      List.iter
        (fun (port, data) ->
          fprintf ppf "  assign %s = %s;\n" port.label (show data))
        m.outputs;
      fprintf ppf "  assign fatal = %s;\nendmodule\n" m.fatal)
    modules
