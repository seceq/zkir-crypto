(** * Simple Test for Code Generation *)

Require Import String List ZArith.
From ZkirCrypto.DSL Require Import Gadget CExpr WExpr.
From ZkirCrypto.Field Require Import Mersenne31.
From ZkirCrypto.Synthesis Require Import PrettyPrint.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** Simple ADD gadget: z = x + y *)
Definition simple_add_gadget : Gadget := {|
  gadget_name := 999;
  num_inputs := 2;  (* x, y *)
  num_outputs := 1; (* z *)
  num_internals := 0;
  constraints := [
    (* z - x - y = 0 *)
    CSub (CVar 2%nat) (CAdd (CVar 0%nat) (CVar 1%nat))
  ];
  witness := [];
  spec := fun inputs => match inputs with
                        | [x; y] => [(x + y) mod Mersenne31.p]
                        | _ => []
                        end
|}.

(** Generate Rust code for the simple ADD gadget *)
Definition simple_add_rust : string :=
  gen_gadget_module "SimpleAdd" simple_add_gadget.

(** Compute and display the generated code *)
Eval compute in simple_add_rust.
