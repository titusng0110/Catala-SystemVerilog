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
  | Rational of int * int
  | Date
  | Duration
  | Position
  | Product of layout list
  | Array of int * layout
  | Sum of layout list
  | Default of layout

let reject ~pos fmt = Message.error ~pos ("SystemVerilog: " ^^ fmt)
let max_width = 0x7fff_ffff
let numeric_port_bits = 128
let decimal_port = Rational (numeric_port_bits, numeric_port_bits)
let date_bits = 64

(* Dates_calc stores period components as OCaml ints, and several runtime
   helpers convert Catala integers with Z.to_int. *)
let ocaml_int_bits = 63

let checked_width pos n =
  if n < 1 || n > max_width then
    reject ~pos "the required packed width exceeds the SystemVerilog limit";
  n

let tag_width cases = max 1 (Z.numbits (Z.of_int (List.length cases - 1)))

let rec width pos = function
  | No_payload | Bit | Position -> 1
  | Signed bits -> checked_width pos bits
  | Rational (num, den) -> checked_width pos (num + den)
  | Date -> date_bits
  | Duration -> 3 * ocaml_int_bits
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
  | Date, Date -> Date
  | Duration, Duration -> Duration
  | Position, Position -> Position
  | Signed a, Signed b -> Signed (max a b)
  | Rational (an, ad), Rational (bn, bd) -> Rational (max an bn, max ad bd)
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
  | TLit (TInt | TMoney) ->
    if port then Signed numeric_port_bits else No_payload
  | TLit TRat -> if port then decimal_port else Rational (1, 1)
  | TLit TDate -> Date
  | TLit TDuration -> Duration
  | TLit TPos when not port -> Position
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
  | TLit TPos, _ -> reject ~pos "source positions cannot be emitted as values"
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

let signed_width n = 1 + Z.numbits (if Z.sign n < 0 then Z.lognot n else n)

let signed_literal n =
  let bits = signed_width n in
  Signed bits, literal bits n

let signed bits data = Printf.sprintf "%d'($signed(%s))" bits data
let unsigned bits data = Printf.sprintf "%d'($unsigned(%s))" bits data

type ratio = { num : signal; den : signal }

let ratio_slices num den data =
  { num = slice data den num; den = slice data 0 den }

let declaration ?(signed = false) bits name =
  let typ = if signed then "logic signed" else "logic" in
  if bits = 1 then typ ^ " " ^ name
  else Printf.sprintf "%s [%d:0] %s" typ (bits - 1) name

type circuit = {
  mutable wires : (signal * string) list;
  mutable next_wire : int;
  mutable gcd_widths : int list;
  mutable uses_calendar : bool;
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
   Sign-extend signed data and zero-extend denominators. *)
let rec repack pos from target data =
  if from = target then show data
  else
    match from, target with
    | No_payload, _ -> literal (width pos target) Z.zero
    | Signed _, Signed bits -> signed bits (show data)
    | Rational (num, den), Rational (target_num, target_den) ->
      let ratio = ratio_slices num den data in
      concat
        [
          signed target_num (show ratio.num);
          unsigned target_den (show ratio.den);
        ]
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

type intrinsic =
  | Of_ymd
  | To_ymd
  | Last_day
  | Add_rounded of date_rounding
  | Nth_element

type binding =
  | Value of value
  | Function of (expr, binding) Var.Map.t * (expr, expr) mbinder
  | Intrinsic of intrinsic

let find env pos var =
  match Var.Map.find_opt var env with
  | Some binding -> binding
  | None -> reject ~pos "a call or reference could not be resolved statically"

let standard_library_intrinsic ctx = function
  | External_value name ->
    Option.bind
      (Uid.Path.last_member (TopdefName.path name))
      (fun modul ->
        let intrinsic =
          match ModuleName.to_string modul, TopdefName.base name with
          | "Date_internal", "of_ymd" -> Some Of_ymd
          | "Date_internal", "to_ymd" -> Some To_ymd
          | "Date_internal", "last_day_of_month" -> Some Last_day
          | "Date_internal", "add_rounded_up" -> Some (Add_rounded RoundUp)
          | "Date_internal", "add_rounded_down" -> Some (Add_rounded RoundDown)
          | "List_internal", "nth_element" -> Some Nth_element
          | _ -> None
        in
        match intrinsic with
        | Some _
          when Program.modules_to_list ctx.ctx_modules
               |> List.exists (fun (m, id) ->
                   ModuleName.equal m modul && id.is_stdlib) ->
          intrinsic
        | _ -> None)
  | External_scope _ -> None

let rec bind_function ctx env (e : expr) =
  match Mark.remove e with
  | EAbs { binder; _ } -> Function (env, binder)
  | EVar var -> find env (Expr.pos e) var
  | EAppOp { op = Tag _, _; args = [e]; _ } -> bind_function ctx env e
  | EExternal { name = name, pos } ->
    begin match standard_library_intrinsic ctx name with
    | Some intrinsic -> Intrinsic intrinsic
    | None -> reject ~pos "expected a statically resolved local function"
    end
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

let ratio_value circuit pos ratio =
  value circuit pos
    (Rational (ratio.num.bits, ratio.den.bits))
    zero
    (concat [show ratio.num; show ratio.den])

let unsigned_literal circuit n =
  let bits = max 1 (Z.numbits n) in
  wire circuit bits (literal bits n)

let as_ratio circuit pos v =
  match v.layout with
  | Rational (num, den) -> ratio_slices num den v.data
  | Signed _ | No_payload ->
    { num = v.data; den = unsigned_literal circuit Z.one }
  | _ -> reject ~pos "expected a numeric operand"

let signed_op circuit pos op bits a b =
  let bits = checked_width pos bits in
  wire circuit bits
    (Printf.sprintf "(%s %s %s)"
       (signed bits (show a))
       op
       (signed bits (show b)))

let scale_num circuit pos num factor =
  (* A signed n-bit numerator times an unsigned d-bit factor fits n+d bits.
     The explicit zero bit keeps even the largest denominator positive. *)
  let bits = checked_width pos (num.bits + factor.bits) in
  wire circuit bits
    (Printf.sprintf "(%s * %s)"
       (signed bits (show num))
       (signed bits (concat [zero; show factor])))

let multiply_den circuit pos lhs rhs =
  let bits = checked_width pos (lhs.bits + rhs.bits) in
  wire circuit bits
    (Printf.sprintf "(%s * %s)"
       (unsigned bits (show lhs))
       (unsigned bits (show rhs)))

let negative num = show (slice num (num.bits - 1) 1)

let change_sign circuit bits neg num =
  let data = unsigned bits (show num) in
  wire circuit bits (mux neg ("-" ^ data) data)

let magnitude circuit num = change_sign circuit num.bits (negative num) num

let negate circuit pos num =
  let bits = checked_width pos (num.bits + 1) in
  wire circuit bits ("-" ^ signed bits (show num))

let is_zero data = Printf.sprintf "(%s == '0)" (show data)

let signed_overflow bits data =
  if data.bits <= bits then zero
  else
    Printf.sprintf "(%s != %s)" (show data)
      (signed data.bits (show (slice data 0 bits)))

let divide_unsigned circuit bits dividend divisor =
  let operand_bits = max dividend.bits divisor.bits in
  let rhs =
    Printf.sprintf "(%s / %s)"
      (unsigned operand_bits (show dividend))
      (unsigned operand_bits (show divisor))
  in
  wire circuit bits (mux (is_zero divisor) "'0" (unsigned bits rhs))

let combine_ratios circuit pos op a b =
  let left = scale_num circuit pos a.num b.den in
  let right = scale_num circuit pos b.num a.den in
  {
    num = signed_op circuit pos op (1 + max left.bits right.bits) left right;
    den = multiply_den circuit pos a.den b.den;
  }

let multiply_ratios circuit pos a b =
  {
    num = signed_op circuit pos "*" (a.num.bits + b.num.bits) a.num b.num;
    den = multiply_den circuit pos a.den b.den;
  }

let divide_ratios circuit pos a b =
  let num = scale_num circuit pos a.num b.den in
  let bits = checked_width pos (num.bits + 1) in
  let extended = wire circuit bits (signed bits (show num)) in
  {
    num = change_sign circuit bits (negative b.num) extended;
    den = multiply_den circuit pos a.den (magnitude circuit b.num);
  }

let round_ratio circuit pos ~nearest ratio =
  let abs = magnitude circuit ratio.num in
  let num, den =
    if nearest then
      (* Catala rounds ties away from zero: floor((2*abs(num)+den)/(2*den)). *)
      let bits = checked_width pos (1 + max (abs.bits + 1) ratio.den.bits) in
      let num =
        wire circuit bits
          (Printf.sprintf "(%s + %s)"
             (unsigned bits (concat [show abs; zero]))
             (unsigned bits (show ratio.den)))
      in
      let den =
        wire circuit (ratio.den.bits + 1) (concat [show ratio.den; zero])
      in
      num, den
    else abs, ratio.den
  in
  let quotient = divide_unsigned circuit ratio.num.bits num den in
  change_sign circuit ratio.num.bits (negative ratio.num) quotient

let duration_fields data =
  List.init 3 (fun i -> slice data ((2 - i) * ocaml_int_bits) ocaml_int_bits)

let duration circuit pos fields =
  value circuit pos Duration zero (concat (List.map show fields))

let negate_duration circuit pos v =
  duration_fields v.data
  |> List.map (fun field ->
      wire circuit ocaml_int_bits ("-" ^ signed ocaml_int_bits (show field)))
  |> duration circuit pos

let days_duration circuit pos days =
  let empty = literal ocaml_int_bits Z.zero in
  value circuit pos Duration zero
    (concat [empty; empty; signed ocaml_int_bits (show days)])

let compare_signed circuit pos op a b =
  let bits = max a.bits b.bits in
  value circuit pos Bit zero
    (Printf.sprintf "(%s %s %s)"
       (signed bits (show a))
       op
       (signed bits (show b)))

let compare_duration circuit pos op a b =
  let components data =
    match duration_fields data with
    | [years; months; days] -> years, months, days
    | _ -> assert false
  in
  let ay, am, ad = components a in
  let by, bm, bd = components b in
  let months_only = Printf.sprintf "(%s & %s)" (is_zero ad) (is_zero bd) in
  let days_only =
    Printf.sprintf "(%s & %s & %s & %s)" (is_zero ay) (is_zero am) (is_zero by)
      (is_zero bm)
  in
  let total_months years months =
    wire circuit ocaml_int_bits
      (Printf.sprintf "(%s * 63'sd12 + %s)"
         (signed ocaml_int_bits (show years))
         (signed ocaml_int_bits (show months)))
  in
  let calendar =
    compare_signed circuit pos op (total_months ay am) (total_months by bm)
  in
  let days = compare_signed circuit pos op ad bd in
  let comparison = mux months_only (show calendar.data) (show days.data) in
  (* Equality first compares all three components, even for mixed units. *)
  let identical =
    if op = "==" then Printf.sprintf "(%s == %s)" (show a) (show b) else zero
  in
  let fatal =
    Printf.sprintf "~(%s | %s | %s)" months_only days_only identical
  in
  with_fatal circuit [fatal]
    (value circuit pos Bit zero (or_ [identical; comparison]))

let compare_scalar circuit pos op a b =
  let compare = compare_signed circuit pos op in
  match merge pos a.layout b.layout with
  | Signed _ | Date -> compare a.data b.data
  | Duration -> compare_duration circuit pos op a.data b.data
  | Rational _ ->
    let a = as_ratio circuit pos a in
    let b = as_ratio circuit pos b in
    compare
      (scale_num circuit pos a.num b.den)
      (scale_num circuit pos b.num a.den)
  | Bit | No_payload ->
    value circuit pos Bit zero
      (Printf.sprintf "(%s %s %s)" (show a.data) op (show b.data))
  | _ -> reject ~pos "comparison requires scalar operands"

let equal_values circuit ctx pos typ a b =
  let yes = lazy (value circuit pos Bit zero "1'b1") in
  let no = lazy (value circuit pos Bit zero zero) in
  (* Compound equality stops at the first different field. In particular, a
     duration comparison in a later field can fail even for two valid values. *)
  let rec compare_all = function
    | [] -> Lazy.force yes
    | [result] -> result
    | first :: rest ->
      strict circuit [first]
        (select circuit pos (show first.data) (compare_all rest) (Lazy.force no))
  in
  let tag layouts data =
    slice data (fields_width pos layouts) (tag_width layouts)
  in
  let rec equal ((ty, _) as typ) a b =
    match ty, a.layout, b.layout with
    | TLit TUnit, _, _ -> Lazy.force yes
    | _, No_payload, _ | _, _, No_payload ->
      (* An unavailable payload belongs to a failed computation or an
         uninhabited constructor slot. Its comparison is never observed. *)
      Lazy.force no
    | TTuple types, Product left, Product right ->
      equal_fields types a left b right
    | TStruct name, Product left, Product right ->
      equal_fields (List.map snd (fields ctx name)) a left b right
    | (TEnum _ | TOption _), Sum left, Sum right ->
      let a_tag = tag left a.data in
      let b_tag = tag right b.data in
      let same_tag =
        value circuit pos Bit zero
          (Printf.sprintf "(%s == %s)" (show a_tag) (show b_tag))
      in
      let types = List.map snd (constructors ctx typ) in
      if List.for_all (fun (ty, _) -> ty = TLit TUnit) types then same_tag
      else
        let comparisons =
          List.mapi
            (fun i ty ->
              i, equal ty (project pos a left i) (project pos b right i))
            types
        in
        let contents =
          List.fold_right
            (fun (i, result) otherwise ->
              let test =
                Printf.sprintf "(%s == %s)" (show a_tag)
                  (literal a_tag.bits (Z.of_int i))
              in
              select circuit pos test result otherwise)
            comparisons (Lazy.force no)
        in
        select circuit pos (show same_tag.data) contents (Lazy.force no)
    | TArray ty, Array (n, _), Array (m, _) ->
      if n <> m then Lazy.force no
      else
        compare_all
          (List.map2 (equal ty) (array_elements ~pos a) (array_elements ~pos b))
    | TLit (TBool | TInt | TMoney | TRat | TDate | TDuration), _, _ ->
      compare_scalar circuit pos "==" a b
    | _ -> reject ~pos "equality is not supported on type %a" Print.typ typ
  and equal_fields types a left b right =
    List.mapi
      (fun i ty -> equal ty (project pos a left i) (project pos b right i))
      types
    |> compare_all
  in
  strict circuit [a; b] (equal typ a b)

let calendar_date circuit rhs =
  circuit.uses_calendar <- true;
  let call = wire circuit (date_bits + 1) rhs in
  {
    layout = Date;
    data = slice call 0 date_bits;
    fatal = show (slice call date_bits 1);
  }

let shift_date circuit round date period =
  let mode =
    match round with
    | Catala_runtime.AbortOnRound -> 0
    | Catala_runtime.RoundDown -> 1
    | Catala_runtime.RoundUp -> 2
  in
  let args = show date.data :: List.map show (duration_fields period.data) in
  calendar_date circuit
    (Printf.sprintf "catala_shift_date(%s, 2'd%d)" (String.concat ", " args)
       mode)

(* The standard weekday helper indexes fixed tables through List.nth_element.
   Its indices are one-based and an index outside the table returns Absent. *)
let nth_element circuit pos list index =
  let length, element = array_shape ~pos list in
  let layout = Sum [Bit; element] in
  let absent = value circuit pos layout zero "'0" in
  let selected =
    List.init length (fun i -> i)
    |> List.fold_left
         (fun otherwise i ->
           let item = array_element pos list element i in
           let number = Z.of_int (i + 1) in
           let bits = signed_width number in
           let n = wire circuit bits (literal bits number) in
           let test = compare_signed circuit pos "==" index.data n in
           let present =
             value circuit pos layout zero
               (concat ["1'b1"; show item.data; zero])
           in
           select circuit pos (show test.data) present otherwise)
         absent
  in
  with_fatal circuit [signed_overflow ocaml_int_bits index.data] selected

let apply_intrinsic circuit pos intrinsic args =
  let result =
    match intrinsic, args with
    | Of_ymd, [_position; year; month; day] ->
      let fields = List.map (fun v -> v.data) [year; month; day] in
      let args = List.map (fun field -> signed date_bits (show field)) fields in
      let result =
        calendar_date circuit
          ("catala_make_date(" ^ String.concat ", " args ^ ")")
      in
      with_fatal circuit (List.map (signed_overflow date_bits) fields) result
    | To_ymd, [date] ->
      circuit.uses_calendar <- true;
      (* The helper returns {year, month, day}; tuples store field zero low. *)
      let parts =
        wire circuit (3 * date_bits)
          ("catala_date_parts(" ^ show date.data ^ ")")
      in
      value circuit pos
        (Product (List.init 3 (fun _ -> Signed date_bits)))
        zero
        (pack
           (List.init 3 (fun i ->
                show (slice parts ((2 - i) * date_bits) date_bits))))
    | Last_day, [date] ->
      calendar_date circuit ("catala_last_day(" ^ show date.data ^ ")")
    | Add_rounded round, [date; period] -> shift_date circuit round date period
    | Nth_element, [list; index] -> nth_element circuit pos list index
    | _ -> reject ~pos "invalid arguments to a standard library intrinsic"
  in
  strict circuit args result

let compile_primitive circuit pos (op : dcalc operator) args =
  let data v = show v.data in
  let emit layout = value circuit pos layout zero in
  let integer data = { layout = Signed data.bits; data; fatal = zero } in
  let unary op v = emit Bit (Printf.sprintf "(%s%s)" op (data v)) in
  let binary op a b =
    emit Bit (Printf.sprintf "(%s %s %s)" (data a) op (data b))
  in
  let arithmetic op result_bits a b =
    integer (signed_op circuit pos op result_bits a.data b.data)
  in
  let bits = number_bits ~pos in
  let ratio = as_ratio circuit pos in
  let fraction = ratio_value circuit pos in
  let hundred () = unsigned_literal circuit (Z.of_int 100) in
  let whole num = fraction { num; den = unsigned_literal circuit Z.one } in
  let rounded v = round_ratio circuit pos ~nearest:true v in
  let quotient ~money a b =
    let a = ratio a in
    let b = ratio b in
    let q = divide_ratios circuit pos a b in
    let result = if money then integer (rounded q) else fraction q in
    with_fatal circuit [is_zero b.num] result
  in
  let result =
    match op, args with
    | Not, [v] -> unary "~" v
    | And, [a; b] -> binary "&" a b
    | Or, [a; b] -> binary "|" a b
    | Xor, [a; b] -> binary "^" a b
    | (Minus_int | Minus_mon), [v] -> integer (negate circuit pos v.data)
    | Minus_dur, [v] -> negate_duration circuit pos v
    | Minus_rat, [v] ->
      let v = ratio v in
      fraction { v with num = negate circuit pos v.num }
    | (Add_int_int | Add_mon_mon), [a; b] ->
      arithmetic "+" (max (bits a) (bits b) + 1) a b
    | (Sub_int_int | Sub_mon_mon), [a; b] ->
      arithmetic "-" (max (bits a) (bits b) + 1) a b
    | (Mult_int_int | Mult_mon_int), [a; b] ->
      arithmetic "*" (bits a + bits b) a b
    | Add_dat_dur round, [date; period] -> shift_date circuit round date period
    | Sub_dat_dur round, [date; period] ->
      shift_date circuit round date (negate_duration circuit pos period)
    | Sub_dat_dat, [a; b] ->
      let seconds = signed_op circuit pos "-" (date_bits + 1) a.data b.data in
      let days =
        wire circuit ocaml_int_bits
          (signed ocaml_int_bits
             (Printf.sprintf "(%s / 65'sd86400)"
                (signed seconds.bits (show seconds))))
      in
      days_duration circuit pos days
    | (Add_dur_dur | Sub_dur_dur), [a; b] ->
      let symbol = match op with Add_dur_dur -> "+" | _ -> "-" in
      List.map2
        (signed_op circuit pos symbol ocaml_int_bits)
        (duration_fields a.data) (duration_fields b.data)
      |> duration circuit pos
    | Mult_dur_int, [period; factor] ->
      let fields =
        List.map
          (fun part ->
            signed_op circuit pos "*" ocaml_int_bits part factor.data)
          (duration_fields period.data)
      in
      with_fatal circuit
        [signed_overflow ocaml_int_bits factor.data]
        (duration circuit pos fields)
    | Div_dur_dur, [a; b] ->
      let days period =
        match duration_fields period.data with
        | [years; months; days] ->
          ( integer days,
            Printf.sprintf "(%s != '0 || %s != '0)" (show years) (show months) )
        | _ -> assert false
      in
      let a, invalid_a = days a in
      let b, invalid_b = days b in
      with_fatal circuit [invalid_a; invalid_b] (quotient ~money:false a b)
    | Add_rat_rat, [a; b] ->
      fraction (combine_ratios circuit pos "+" (ratio a) (ratio b))
    | Sub_rat_rat, [a; b] ->
      fraction (combine_ratios circuit pos "-" (ratio a) (ratio b))
    | Mult_rat_rat, [a; b] ->
      fraction (multiply_ratios circuit pos (ratio a) (ratio b))
    | Mult_mon_rat, [a; b] ->
      integer (rounded (multiply_ratios circuit pos (ratio a) (ratio b)))
    | (Div_int_int | Div_rat_rat | Div_mon_mon), [a; b] ->
      quotient ~money:false a b
    | (Div_mon_int | Div_mon_rat), [a; b] -> quotient ~money:true a b
    | ToRat_int, [v] -> whole v.data
    | ToRat_mon, [v] -> fraction { num = v.data; den = hundred () }
    | ToMoney_int, [v] -> integer (scale_num circuit pos v.data (hundred ()))
    | ToMoney_rat, [v] ->
      let v = ratio v in
      integer
        (rounded { v with num = scale_num circuit pos v.num (hundred ()) })
    | ToInt_rat, [v] ->
      integer (round_ratio circuit pos ~nearest:false (ratio v))
    | ToInt_mon, [v] -> integer (rounded { num = v.data; den = hundred () })
    | Round_rat, [v] -> whole (rounded (ratio v))
    | Round_mon, [v] ->
      let factor = hundred () in
      integer
        (scale_num circuit pos (rounded { num = v.data; den = factor }) factor)
    | (Lt | Lte | Gt | Gte), [a; b] ->
      let symbol =
        match op with Lt -> "<" | Lte -> "<=" | Gt -> ">" | _ -> ">="
      in
      compare_scalar circuit pos symbol a b
    | _ ->
      reject ~pos "operator %s has no exact lowering in the supported fragment"
        (Operator.name op)
  in
  strict circuit args result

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
    | Function _ | Intrinsic _ ->
      reject ~pos "functions cannot be represented as hardware values"
    end
  | ELit (LBool b) -> emit Bit (if b then "1'b1" else zero)
  | ELit LUnit -> emit Bit zero
  | ELit (LInt n | LMoney n) ->
    let layout, rhs = signed_literal n in
    emit layout rhs
  | ELit (LRat q) ->
    let num, den = Q.num q, Q.den q in
    if Z.sign den <= 0 then
      reject ~pos "a decimal requires a positive denominator";
    let num_bits = signed_width num in
    let den_bits = Z.numbits den in
    emit
      (Rational (num_bits, den_bits))
      (concat [literal num_bits num; literal den_bits den])
  | ELit (LDate date) ->
    let timestamp = Systemverilog_calendar.timestamp date in
    if not (Z.fits_int64 timestamp) then
      reject ~pos "date exceeds the signed 64-bit Unix timestamp range";
    emit Date (literal date_bits timestamp)
  | ELit (LDuration period) ->
    let years, months, days =
      Catala_runtime.duration_to_years_months_days period
    in
    emit Duration
      (concat
         (List.map
            (fun n -> literal ocaml_int_bits (Z.of_int n))
            [years; months; days]))
  | EPos _ -> emit Position zero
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
              apply circuit ctx pos
                (bind_function ctx env branch)
                [Value payload]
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
    let f = bind_function ctx env f in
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
    let f = bind_function ctx env f in
    let v = lower e in
    let result =
      List.map
        (fun element -> apply circuit ctx pos f [Value element])
        (array_elements ~pos v)
    in
    strict circuit [v] (array circuit pos result)
  | EAppOp { op = Fold, _; args = [f; init; e]; _ } ->
    let f = bind_function ctx env f in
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
  | EAppOp { op = Eq, _; args = [a; b]; _ } ->
    let left = lower a in
    let right = lower b in
    equal_values circuit ctx pos (Expr.ty a) left right
  | EAppOp { op = op, _; args; _ } ->
    compile_primitive circuit pos op (List.map lower args)
  | EAssert pred ->
    let pred = lower pred in
    let result = value circuit pos Bit pred.fatal zero in
    if Global.options.no_fail_on_assert then result
    else with_fatal circuit ["~" ^ show pred.data] result
  | EExternal _ ->
    reject ~pos "external definitions cannot be elaborated into a circuit"
  | EAbs _ | EBad -> reject ~pos "expression is outside the supported fragment"
  | _ -> .

and compile_projection pos v index =
  match v.layout with
  | Product layouts -> project pos v layouts index
  | _ -> reject ~pos "expected a product layout"

and compile_binding circuit ctx env e =
  if is_function (Expr.ty e) then bind_function ctx env e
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
      List.filter_map
        (function Value v -> Some v | Function _ | Intrinsic _ -> None)
        args
    in
    strict circuit strict_args result
  | Value _ -> reject ~pos "expected a statically resolved local function"
  | Intrinsic intrinsic ->
    let args =
      List.map
        (function
          | Value v -> v
          | _ ->
            reject ~pos
              "expected a value argument to a standard library intrinsic")
        args
    in
    apply_intrinsic circuit pos intrinsic args

let rec contains_layout kind layout =
  kind layout
  ||
  match layout with
  | Product fields | Sum fields -> List.exists (contains_layout kind) fields
  | Array (_, payload) | Default payload -> contains_layout kind payload
  | _ -> false

let is_decimal = function Rational _ -> true | _ -> false
let is_calendar = function Date | Duration -> true | _ -> false
let needs_input_check = function Date | Rational _ -> true | _ -> false

(* Only present defaults and selected enum slots can contribute a boundary
   error. The other payload bits are immaterial. *)
let rec map_boundary ?(check_tags = false) circuit pos kind f v =
  if not (contains_layout kind v.layout) then v
  else
    let map = map_boundary ~check_tags circuit pos kind f in
    let payload layout data = map { layout; data; fatal = zero } in
    let fields layouts = List.map2 payload layouts (split pos layouts v.data) in
    let gate test error = if error = zero then zero else mux test error zero in
    let result =
      match v.layout with
      | Product layouts ->
        let fields = fields layouts in
        aggregate circuit pos
          (Product (List.map (fun field -> field.layout) fields))
          fields
      | Array (n, elt) ->
        array circuit pos (fields (List.init n (fun _ -> elt)))
      | Sum layouts ->
        let tag = slice v.data (fields_width pos layouts) (tag_width layouts) in
        let fields = fields layouts in
        let errors =
          List.mapi
            (fun i field ->
              let test =
                Printf.sprintf "(%s == %s)" (show tag)
                  (literal tag.bits (Z.of_int i))
              in
              gate test field.fatal)
            fields
        in
        let errors =
          if
            check_tags && Z.numbits (Z.of_int (List.length layouts)) <= tag.bits
          then
            Printf.sprintf "(%s >= %s)" (show tag)
              (literal tag.bits (Z.of_int (List.length layouts)))
            :: errors
          else errors
        in
        let layout = Sum (List.map (fun field -> field.layout) fields) in
        let data =
          concat (show tag :: List.rev_map (fun field -> show field.data) fields)
        in
        with_fatal circuit errors (value circuit pos layout zero data)
      | Default elt ->
        let present = present pos elt v.data in
        let field = payload elt (slice v.data 0 (width pos elt)) in
        let result =
          value circuit pos (Default field.layout) zero
            (concat [present; show field.data])
        in
        with_fatal circuit [gate present field.fatal] result
      | _ -> f v
    in
    with_fatal circuit [v.fatal] result

let check_input circuit pos v =
  let invalid =
    match v.layout with
    | Date ->
      Printf.sprintf "(%s %% 64'sd86400 != 64'sd0)"
        (signed date_bits (show v.data))
    | _ -> is_zero (as_ratio circuit pos v).den
  in
  with_fatal circuit [invalid] v

let narrow_decimal_output circuit pos v =
  let ratio = as_ratio circuit pos v in
  let bits = numeric_port_bits in
  let ratio =
    if ratio.num.bits <= bits && ratio.den.bits <= bits then ratio
    else
      let abs = magnitude circuit ratio.num in
      let gcd_bits = max abs.bits ratio.den.bits in
      ignore (checked_width pos (2 * gcd_bits));
      if not (List.mem gcd_bits circuit.gcd_widths) then
        circuit.gcd_widths <- gcd_bits :: circuit.gcd_widths;
      let gcd =
        wire circuit gcd_bits
          (Printf.sprintf "catala_gcd_%d(%s, %s)" gcd_bits
             (unsigned gcd_bits (show abs))
             (unsigned gcd_bits (show ratio.den)))
      in
      let num = divide_unsigned circuit ratio.num.bits abs gcd in
      {
        num = change_sign circuit num.bits (negative ratio.num) num;
        den = divide_unsigned circuit ratio.den.bits ratio.den gcd;
      }
  in
  let num_overflow = signed_overflow bits ratio.num in
  let den_overflow =
    if ratio.den.bits <= bits then zero
    else "(|" ^ show (slice ratio.den bits (ratio.den.bits - bits)) ^ ")"
  in
  let result =
    value circuit pos decimal_port v.fatal
      (concat [signed bits (show ratio.num); unsigned bits (show ratio.den)])
  in
  with_fatal circuit [is_zero ratio.den; num_overflow; den_overflow] result

type port = { label : string; bits : int; port_layout : layout }

type proof_check = {
  label : string;
  line : int;
  assumption : bool;
  predicate : value;
}

type proof = {
  invalid_inputs : string;
  checks : proof_check list;
  circuit : circuit;
}

type scope_module = {
  name : string;
  inputs : port list;
  outputs : (port * signal) list;
  fatal : string;
  wires : (signal * string) list;
  gcd_widths : int list;
  uses_calendar : bool;
  proof : proof;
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

let compile_scope_body circuit ctx scope env input =
  (* Keep the opened bindings for the proof obligations, which refer to the
     same variables as the circuit environment. *)
  let input_var, body = Bindlib.unbind scope.scope_body_expr in
  let rec compile_body env bindings = function
    | Last result -> compile circuit ctx env result, env, List.rev bindings
    | Cons (binding, next) ->
      let var, body = Bindlib.unbind next in
      let compiled = compile_binding circuit ctx env binding.scope_let_expr in
      let result, env, bindings =
        compile_body
          (Var.Map.add var compiled env)
          ((var, binding) :: bindings)
          body
      in
      let result =
        match compiled with
        | Value v -> strict circuit [v] result
        | Function _ | Intrinsic _ -> result
      in
      result, env, bindings
  in
  let result, env, bindings =
    compile_body (Var.Map.add input_var (Value input) env) [] body
  in
  strict circuit [input] result, env, bindings

(* Adapted from compiler/verification/conditions.ml.
   Copyright (C) 2022 Inria, contributors Denis Merigoux, Alain Delaët,
   and Aymeric Fromherz. *)
module Proof = struct
  open Ast

  type vc_return = typed expr

  let conjunction (args : vc_return list) (mark : typed mark) : vc_return =
    let acc, list =
      match args with hd :: tl -> hd, tl | [] -> (ELit (LBool true), mark), []
    in
    List.fold_left
      (fun acc arg ->
        ( EAppOp
            {
              op = And, Expr.mark_pos mark;
              tys = [TLit TBool, Expr.pos acc; TLit TBool, Expr.pos arg];
              args = [arg; acc];
            },
          mark ))
      acc list

  let negation (arg : vc_return) (mark : typed mark) : vc_return =
    ( EAppOp
        {
          op = Not, Expr.mark_pos mark;
          tys = [TLit TBool, Expr.pos arg];
          args = [arg];
        },
      mark )

  let disjunction (args : vc_return list) (mark : typed mark) : vc_return =
    let acc, list =
      match args with
      | hd :: tl -> hd, tl
      | [] -> (ELit (LBool false), mark), []
    in
    List.fold_left
      (fun (acc : vc_return) arg ->
        ( EAppOp
            {
              op = Or, Expr.mark_pos mark;
              tys = [TLit TBool, Expr.pos acc; TLit TBool, Expr.pos arg];
              args = [arg; acc];
            },
          mark ))
      acc list

  (** [half_product [a1,...,an] [b1,...,bm] returns
       [(a1,b1),...(a1,bn),...(an,b1),...(an,bm)]] *)
  let half_product (l1 : 'a list) (l2 : 'b list) : ('a * 'b) list =
    l1
    |> List.mapi (fun i ei ->
        List.filteri (fun j _ -> i < j) l2 |> List.map (fun ej -> ei, ej))
    |> List.concat

  (** This code skims through the topmost layers of the terms like this:
      [log (error_on_empty < reentrant_variable () | true :- e1 >)] for scope
      variables, or [fun () -> e1] for subscope variables. But what we really
      want to analyze is only [e1], so we match this outermost structure
      explicitely and have a clean verification condition generator that only
      runs on [e1] *)
  let ignore_outer_reentrant_default ~input_vars (e : typed expr) : typed expr =
    match Mark.remove e with
    | EErrorOnEmpty
        ( EDefault
            {
              excepts =
                [(EApp { f = EVar x, _; args = [(ELit LUnit, _)]; _ }, _)];
              just = ELit (LBool true), _;
              cons;
            },
          _ )
      when List.exists (fun x' -> Var.equal x x') input_vars ->
      (* scope variables*)
      cons
    | EAbs { binder; pos = _; tys = [(TLit TUnit, _)] } ->
      (* context sub-scope variables *)
      let _, body = Bindlib.unmbind binder in
      body
    | EAbs { binder; _ } -> (
      (* context scope variables *)
      let _, body = Bindlib.unmbind binder in
      match Mark.remove body with
      | EErrorOnEmpty e -> e
      | _ ->
        Message.error ~pos:(Expr.pos e)
          "Internal error: this expression does not have the structure \
           expected by the VC generator:\n\
           %a"
          (Print.expr ()) e)
    | EErrorOnEmpty d ->
      d (* input subscope variables and non-input scope variable *)
    | _ -> e

  let scope_assertion ~input_vars expr =
    let e = Expr.unbox (Expr.remove_tags expr) in
    match Mark.remove e with
    | EAssert e -> ignore_outer_reentrant_default ~input_vars e
    | _ ->
      Message.error ~pos:(Expr.pos e)
        "Internal error: this assertion does not have the structure expected \
         by the VC generator:\n\
         %a"
        (Print.expr ()) e

  let scope_definition ~input_vars expr =
    ignore_outer_reentrant_default ~input_vars
      (Expr.unbox (Expr.remove_tags expr))

  (** {1 Verification conditions generator}*)

  (** [must_not_return_empty e] returns the dcalc boolean expression [b] such
      that if [b] is true, then [e] will never return an empty error. It also
      returns a map of all the types of locally free variables inside the
      expression. *)
  let rec must_not_return_empty (e : typed expr) : vc_return =
    match Mark.remove e with
    | EAbs { binder; _ } ->
      (* Hot take: for a function never to return an empty error when called, it
         has to do so whatever its input. So we universally quantify over the
         variable of the function when inspecting the body, resulting in simply
         traversing through in the code here. *)
      let _vars, body = Bindlib.unmbind binder in
      must_not_return_empty body
    | EDefault { excepts; just; cons } ->
      (* <e1 ... en | ejust :- econs > never returns empty if and only if: - first
         we look if e1 .. en ejust can return empty; - if no, we check that if
         ejust is true, whether econs can return empty. *)
      disjunction
        (List.map must_not_return_empty excepts
        @ [
            conjunction
              [
                must_not_return_empty just;
                (let vc_just_expr = must_not_return_empty cons in
                 ( EIfThenElse
                     {
                       cond = just;
                       (* Comment from Alain: the justification is not checked for
                          holding an default term. In such cases, we need to
                          encode the logic of the default terms within the
                          generation of the verification condition
                          (Z3encoding.translate_expr). Answer from Denis:
                          Normally, there is a structural invariant from the
                          surface language to intermediate representation
                          translation preventing any default terms to appear in
                          justifications.*)
                       etrue = vc_just_expr;
                       efalse = ELit (LBool false), Mark.get e;
                     },
                   Mark.get e ));
              ]
              (Mark.get e);
          ])
        (Mark.get e)
    | EEmpty -> Mark.copy e (ELit (LBool false))
    | EVar _
    (* Per default calculus semantics, you cannot call a function with an argument
       that evaluates to the empty error. Thus, all variable evaluate to
       non-empty-error terms. *)
    | ELit _ ->
      Mark.copy e (ELit (LBool true))
    | EApp { f; args; _ } ->
      (* Invariant: For the [EApp] case, we assume here that function calls never
         return empty error, which implies all functions have been checked never
         to return empty errors. *)
      conjunction
        (must_not_return_empty f
        :: List.flatten
             (List.map
                (fun arg ->
                  match Mark.remove arg with
                  | EStruct { fields; _ } ->
                    List.map
                      (fun field ->
                        match Mark.remove field with
                        | EAbs { binder; pos = _; tys = [(TLit TUnit, _)] } -> (
                          (* Invariant: when calling a function with a thunked
                             emptyerror, this means we're in a direct scope call
                             with a context argument. In that case, we don't apply
                             the standard [EAbs] rule and suppose, in coherence
                             with the [EApp] invariant, that the subscope will
                             never return empty error so the thunked emptyerror
                             can be ignored *)
                          let _vars, body = Bindlib.unmbind binder in
                          match Mark.remove body with
                          | EEmpty -> Mark.copy field (ELit (LBool true))
                          | _ ->
                            (* same as basic [EAbs case]*)
                            must_not_return_empty field)
                        | EEmpty -> Mark.copy field (ELit (LBool true))
                        | EPureDefault _ -> Mark.copy field (ELit (LBool false))
                        | _ -> must_not_return_empty field)
                      (StructField.Map.values fields)
                  | _ -> [must_not_return_empty arg])
                args))
        (Mark.get e)
    | _ ->
      conjunction
        (Expr.shallow_fold (fun e acc -> must_not_return_empty e :: acc) e [])
        (Mark.get e)

  (** [must_not_return_conflict e] returns the dcalc boolean expression [b] such
      that if [b] is true, then [e] will never return a conflict error. It also
      returns a map of all the types of locally free variables inside the
      expression. *)
  let rec must_not_return_conflict (e : typed expr) : vc_return =
    (* See the code of [must_not_return_empty] for a list of
       invariants on which this function relies on. *)
    match Mark.remove e with
    | EAbs { binder; _ } ->
      let _vars, body = Bindlib.unmbind binder in
      must_not_return_conflict body
    | EVar _ | ELit _ -> Mark.copy e (ELit (LBool true))
    | EDefault { excepts; just; cons } ->
      (* <e1 ... en | ejust :- econs > never returns conflict if and only if: -
         neither e1 nor ... nor en nor ejust nor econs return conflict - there is
         no two differents ei ej that are not empty. *)
      let quadratic =
        negation
          (disjunction
             (List.map
                (fun (e1, e2) ->
                  conjunction
                    [must_not_return_empty e1; must_not_return_empty e2]
                    (Mark.get e))
                (half_product excepts excepts))
             (Mark.get e))
          (Mark.get e)
      in
      let others =
        List.map must_not_return_conflict (just :: cons :: excepts)
      in
      let out = conjunction (quadratic :: others) (Mark.get e) in
      out
    | _ ->
      conjunction
        (Expr.shallow_fold
           (fun e acc -> must_not_return_conflict e :: acc)
           e [])
        (Mark.get e)
end

let compile_proof circuit ctx name env bindings inputs (input : value) =
  let pos = Mark.get (ScopeName.get_info name) in
  let check_tags port =
    let v =
      {
        layout = port.port_layout;
        data = signal port.label port.bits;
        fatal = zero;
      }
    in
    let is_sum = function Sum _ -> true | _ -> false in
    (map_boundary ~check_tags:true circuit pos is_sum Fun.id v).fatal
  in
  let invalid_inputs = or_ (input.fatal :: List.map check_tags inputs) in
  let _, assertions, definitions =
    List.fold_left
      (fun (input_vars, assertions, definitions) (var, binding) ->
        let expr = binding.scope_let_expr in
        match binding.scope_let_kind with
        | DestructuringInputStruct -> var :: input_vars, assertions, definitions
        | Assertion ->
          let assertion = Proof.scope_assertion ~input_vars expr in
          input_vars, assertion :: assertions, definitions
        | ScopeVarDefinition ->
          let definition = Proof.scope_definition ~input_vars expr in
          let binding = var, binding.scope_let_pos, definition in
          input_vars, assertions, binding :: definitions
        | CallingSubScope | DestructuringSubScopeResults ->
          input_vars, assertions, definitions)
      ([], [], []) bindings
  in
  let check ~assumption ~label ~pos expr =
    let predicate = compile circuit ctx env expr in
    if predicate.layout <> Bit then
      reject ~pos "expected a Boolean verification condition";
    { label; line = Pos.get_start_line pos; assumption; predicate }
  in
  let assumptions =
    List.mapi
      (fun i expr ->
        check ~assumption:true
          ~label:(Printf.sprintf "assumption_%d" (i + 1))
          ~pos:(Expr.pos expr) expr)
      (List.rev assertions)
  in
  let used = ref String.Set.empty in
  let obligations =
    List.concat_map
      (fun (var, pos, definition) ->
        let obligation prefix guard =
          let label = unique_name used prefix (Bindlib.name_of var) in
          check ~assumption:false ~label ~pos
            (Mark.copy definition (Mark.remove guard))
        in
        let no_empty =
          obligation "no_empty_" (Proof.must_not_return_empty definition)
        in
        let no_overlap =
          obligation "no_overlap_" (Proof.must_not_return_conflict definition)
        in
        [no_empty; no_overlap])
      (List.rev definitions)
  in
  { invalid_inputs; checks = assumptions @ obligations; circuit }

let compile_scope ctx items name scope =
  let pos = Mark.get (ScopeName.get_info name) in
  let circuit =
    { wires = []; next_wire = 0; gcd_widths = []; uses_calendar = false }
  in
  let env, top_values =
    List.fold_left
      (fun (env, top_values) (var, item) ->
        let binding =
          match item with
          | ScopeDef (_, body) ->
            bind_function ctx env (Expr.unbox (Scope.to_expr ctx body))
          | Topdef (_, _, _, e) -> compile_binding circuit ctx env e
        in
        let top_values =
          match binding with
          | Value v -> v :: top_values
          | Function _ | Intrinsic _ -> top_values
        in
        Var.Map.add var binding env, top_values)
      (Var.Map.empty, []) items
  in
  let port_names = ref String.Set.empty in
  let port prefix label layout pos =
    if contains_layout (( = ) Position) layout then
      reject ~pos "source positions cannot be emitted as values";
    let label = unique_name port_names prefix label in
    { label; bits = width pos layout; port_layout = layout }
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
           let v =
             { layout; data = signal port.label port.bits; fatal = zero }
           in
           let pos = Mark.get ty in
           ( port,
             map_boundary circuit pos needs_input_check
               (check_input circuit pos) v ))
         (fields ctx scope.scope_body_input_struct))
  in
  let input =
    aggregate circuit pos
      (Product (List.map (fun v -> v.layout) input_values))
      input_values
  in
  let result, env, bindings = compile_scope_body circuit ctx scope env input in
  let result = strict circuit top_values result in
  let outputs, output_errors =
    match result.layout with
    | Product layouts ->
      let fields = fields ctx scope.scope_body_output_struct in
      List.split
      @@ List.map2
           (fun ((field, ty), layout) data ->
             let pos = Mark.get ty in
             check_output_layout ctx ty layout;
             let output =
               map_boundary circuit pos is_decimal
                 (narrow_decimal_output circuit pos)
                 { layout; data; fatal = zero }
             in
             ( ( port "out_" (StructField.to_string field) output.layout pos,
                 output.data ),
               output.fatal ))
           (List.combine fields layouts)
           (split pos layouts result.data)
    | _ -> reject ~pos "a scope must return an output record"
  in
  let result = with_fatal circuit output_errors result in
  let proof_circuit =
    {
      wires = [];
      next_wire = circuit.next_wire;
      gcd_widths = [];
      uses_calendar = false;
    }
  in
  let proof = compile_proof proof_circuit ctx name env bindings inputs input in
  ( inputs,
    outputs,
    result.fatal,
    List.rev circuit.wires,
    circuit.gcd_widths,
    circuit.uses_calendar,
    proof )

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
          let inputs, outputs, fatal, wires, gcd_widths, uses_calendar, proof =
            compile_scope prg.decl_ctx items name scope
          in
          let name = unique_name module_names "catala_" (ScopeName.base name) in
          Some
            {
              name;
              inputs;
              outputs;
              fatal;
              wires;
              gcd_widths;
              uses_calendar;
              proof;
            }
        | _ -> None)
      items
  in
  if modules = [] then Message.error "SystemVerilog: no local scope to emit";
  modules

let format_gcd ppf bits =
  (* Binary GCD. Every active iteration decreases the sum of the operands'
     bit lengths by at least one, so the loop has a static bound. *)
  Format.fprintf ppf
    {|  function automatic logic [%d:0] catala_gcd_%d(
    input logic [%d:0] a, input logic [%d:0] b
  );
    logic [%d:0] x, y;
    integer shift;
    begin
      x = a;
      y = b;
      shift = 0;
      for (integer i = 0; i < %d; i = i + 1) begin
        if (x != '0 && y != '0) begin
          if (!x[0] && !y[0]) begin
            x = x >> 1;
            y = y >> 1;
            shift = shift + 1;
          end else if (!x[0]) x = x >> 1;
          else if (!y[0]) y = y >> 1;
          else if (x >= y) x = (x - y) >> 1;
          else y = (y - x) >> 1;
        end
      end
      catala_gcd_%d = (x | y) << shift;
    end
  endfunction
|}
    (bits - 1) bits (bits - 1) (bits - 1) (bits - 1) (2 * bits) bits

let format_wires ppf wires =
  List.iter
    (fun ((net : signal), rhs) ->
      Format.fprintf ppf "  %s;\n  assign %s = %s;\n"
        (declaration net.bits net.name)
        net.name rhs)
    wires

let format_formal ppf m =
  let open Format in
  let proof = m.proof in
  fprintf ppf "`ifdef FORMAL\n";
  List.iter (format_gcd ppf)
    (List.filter
       (fun bits -> not (List.mem bits m.gcd_widths))
       proof.circuit.gcd_widths);
  if proof.circuit.uses_calendar && not m.uses_calendar then
    Systemverilog_calendar.format ppf;
  format_wires ppf (List.rev proof.circuit.wires);
  fprintf ppf "  always @* begin\n    valid_input_encoding: assume (!(%s));\n"
    proof.invalid_inputs;
  List.iter
    (fun check ->
      let value = show check.predicate.data in
      let error = check.predicate.fatal in
      fprintf ppf "    // Catala source line %d\n" check.line;
      fprintf ppf "    defined_%s: assert (!(%s));\n" check.label error;
      (* Leave evaluation errors visible to the definedness check. *)
      let keyword = if check.assumption then "assume" else "assert" in
      fprintf ppf "    %s: %s (%s || %s);\n" check.label keyword error value)
    proof.checks;
  fprintf ppf "  end\n`endif\n"

let format_simulation_decimal ppf =
  (* Verilator's numeric plusarg conversion goes through a 64-bit integer.
     Read the argument as text to preserve the entire signed port width. *)
  Format.fprintf ppf
    {|  localparam integer DECIMAL_BITS = %d;
  function automatic logic [DECIMAL_BITS-1:0] read_decimal(input string port_name);
    string text;
    bit negative;
    integer first_digit;
    logic [7:0] character;
    logic [DECIMAL_BITS-1:0] digit, magnitude, limit;
    if (!$value$plusargs({port_name, "=%%s"}, text))
      $fatal(1, "Expected +%%s=<value>", port_name);
    negative = text[0] == "-";
    first_digit = (negative || text[0] == "+") ? 1 : 0;
    if (first_digit == text.len())
      $fatal(1, "Expected decimal digits for +%%s", port_name);
    limit = DECIMAL_BITS'(1) << (DECIMAL_BITS - 1);
    if (!negative) limit = limit - 1'b1;
    magnitude = '0;
    for (integer i = first_digit; i < text.len(); i = i + 1) begin
      character = text[i];
      if (character < "0" || character > "9")
        $fatal(1, "Expected decimal digits for +%%s", port_name);
      digit = DECIMAL_BITS'(character) - DECIMAL_BITS'("0");
      if (magnitude > (limit - digit) / DECIMAL_BITS'(10))
        $fatal(1, "Value for +%%s is outside the signed port range", port_name);
      magnitude = magnitude * DECIMAL_BITS'(10) + digit;
    end
    read_decimal = negative ? -magnitude : magnitude;
  endfunction
|}
    numeric_port_bits

let format_simulation ppf m =
  let open Format in
  let outputs = List.map fst m.outputs in
  let ports = m.inputs @ outputs in
  let radix port =
    match port.port_layout with Bit | Signed _ | Date -> 'd' | _ -> 'h'
  in
  fprintf ppf "\nmodule _%s_sim;\n" m.name;
  List.iter
    (fun port ->
      let signed =
        match port.port_layout with Signed _ | Date -> true | _ -> false
      in
      fprintf ppf "  %s;\n" (declaration ~signed port.bits port.label))
    ports;
  let connections =
    List.map
      (fun (port : port) -> Printf.sprintf ".%s(%s)" port.label port.label)
      ports
    @ [".fatal(fatal)"]
  in
  fprintf ppf "  logic fatal;\n  %s dut (\n    %s\n  );\n" m.name
    (String.concat ",\n    " connections);
  if
    List.exists
      (fun port -> match port.port_layout with Signed _ -> true | _ -> false)
      m.inputs
  then format_simulation_decimal ppf;
  fprintf ppf "  initial begin\n";
  List.iter
    (fun (port : port) ->
      match port.port_layout with
      | Signed _ ->
        fprintf ppf "    %s = read_decimal(\"%s\");\n" port.label port.label
      | _ ->
        fprintf ppf
          "    if (!$value$plusargs(\"%s=%%%c\", %s) || $isunknown(%s))\n\
          \      $fatal(1, \"Expected +%s=<value>\");\n"
          port.label (radix port) port.label port.label port.label)
    m.inputs;
  fprintf ppf
    "    #1;\n\
    \    $display(\"fatal=%%b\", fatal);\n\
    \    if (fatal !== 1'b0) $fatal(1, \"Catala evaluation failed\");\n";
  List.iter
    (fun port ->
      let format = if radix port = 'h' then "0x%0h" else "%0d" in
      fprintf ppf "    $display(\"%s=%s\", %s);\n" port.label format port.label)
    outputs;
  fprintf ppf "    $finish;\n  end\nendmodule\n"

let format ppf (modules : program) =
  let open Format in
  fprintf ppf
    "// Generated by Catala from typed Dcalc. Use binary inputs.\n\
     // Integer and money inputs are signed 128-bit words. Money is in cents.\n\
     // Integer and money outputs are widened as needed. Outputs are valid \
     when fatal is low.\n\
     // Aggregate fields and array elements are packed from low to high bits.\n\
     // Default inputs put the presence bit above the payload. Enum tags sit \
     above\n\
     // the payload slots in constructor declaration order, starting at tag \
     zero.\n";
  let has_port kind =
    let matches port = contains_layout kind port.port_layout in
    List.exists
      (fun m ->
        List.exists matches m.inputs
        || List.exists (fun (port, _) -> matches port) m.outputs)
      modules
  in
  if has_port is_decimal then
    fprintf ppf
      {|// Decimal ports use exact fractions with a positive denominator.
// The numerator occupies the high bits. Fractions may be unreduced.
`ifndef CATALA_DEC_T
`define CATALA_DEC_T
typedef struct packed {
  logic signed [127:0] num;
  logic        [127:0] den;
} catala_dec_t;
`endif
|};
  if has_port is_calendar then
    fprintf ppf
      {|// Dates are signed Unix seconds at UTC midnight, including pre-1970 dates.
// Durations contain separate calendar fields, ordered from high to low bits.
`ifndef CATALA_CALENDAR_T
`define CATALA_CALENDAR_T
typedef logic signed [63:0] catala_date_t;
typedef struct packed {
  logic signed [62:0] years;
  logic signed [62:0] months;
  logic signed [62:0] days;
} catala_duration_t;
`endif
|};
  List.iter
    (fun (m : scope_module) ->
      let port direction ({ label; bits; port_layout } : port) =
        let typ =
          match port_layout with
          | Rational _ -> "catala_dec_t " ^ label
          | Date -> "catala_date_t " ^ label
          | Duration -> "catala_duration_t " ^ label
          | Signed _ -> declaration ~signed:true bits label
          | _ -> declaration bits label
        in
        direction ^ " " ^ typ
      in
      let ports =
        List.map (port "input") m.inputs
        @ List.map (fun (p, _) -> port "output" p) m.outputs
        @ ["output logic fatal"]
      in
      fprintf ppf "\nmodule %s (\n  %s\n);\n" m.name
        (String.concat ",\n  " ports);
      List.iter (format_gcd ppf) m.gcd_widths;
      if m.uses_calendar then Systemverilog_calendar.format ppf;
      format_wires ppf m.wires;
      List.iter
        (fun ((port : port), data) ->
          fprintf ppf "  assign %s = %s;\n" port.label (show data))
        m.outputs;
      fprintf ppf "  assign fatal = %s;\n" m.fatal;
      format_formal ppf m;
      fprintf ppf "endmodule\n")
    modules;
  fprintf ppf "\n`ifdef SIM\n";
  List.iter (format_simulation ppf) modules;
  fprintf ppf "`endif\n"

let format_sby ~filename ppf (modules : program) =
  let open Format in
  let path =
    if Filename.is_relative filename then
      Filename.concat (Sys.getcwd ()) filename
    else filename
  in
  (* SymbiYosys splits the [files] section on whitespace. For paths with
     spaces, let Yosys read the quoted path directly. *)
  let copy_source =
    not
      (String.exists
         (function
           | ' ' | '\t' | '\r' | '\n' | '\011' | '\012' -> true | _ -> false)
         path)
  in
  if
    (not copy_source)
    && String.exists (function '"' | '\r' | '\n' -> true | _ -> false) path
  then
    Message.error "SystemVerilog: cannot quote output path %s in SymbiYosys"
      filename;
  let multiple = List.length modules > 1 in
  if multiple then begin
    fprintf ppf "[tasks]\n";
    List.iter (fun m -> fprintf ppf "%s\n" m.name) modules;
    fprintf ppf "\n"
  end;
  fprintf ppf
    "[options]\nmode prove\ndepth 1\n\n[engines]\nsmtbmc bitwuzla\n\n[script]\n";
  if copy_source then fprintf ppf "read -formal -sv catala.sv\n"
  else fprintf ppf "read -formal -sv \"%s\"\n" path;
  List.iter
    (fun m ->
      if multiple then fprintf ppf "%s: " m.name;
      fprintf ppf "prep -top %s\n" m.name)
    modules;
  if copy_source then fprintf ppf "\n[files]\ncatala.sv %s\n" path

let write ~source_file ~output_file design =
  let output_file, with_output =
    File.get_main_out_formatter ~source_file ~output_file ~ext:"sv" ()
  in
  let sby =
    Option.map
      (fun filename ->
        if filename = File.(filename -.- "sby") then
          Message.error "SystemVerilog: the circuit output cannot end in .sby";
        Format.asprintf "%a" (format_sby ~filename) design)
      output_file
  in
  Message.debug "Writing to %a" File.format
    (Option.value ~default:"stdout" output_file);
  with_output (fun ppf -> format ppf design);
  Option.iter
    (fun config ->
      File.with_secondary_out_channel ~output_file ~ext:"sby" (fun _ ppf ->
          Format.pp_print_string ppf config))
    sby
