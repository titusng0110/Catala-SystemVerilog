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

type program

val validate : ?scopes:ScopeName.t list -> typed Ast.program -> program
(** Elaborates the bounded, pure fragment and its verification conditions. When
    [scopes] is omitted, every local scope is emitted. *)

val format : Format.formatter -> program -> unit

val write :
  source_file:File.t Global.input_src ->
  output_file:File.t option ->
  program ->
  unit
(** Writes the SystemVerilog output and its SymbiYosys configuration. An
    explicit stdout destination emits only the SystemVerilog. *)
