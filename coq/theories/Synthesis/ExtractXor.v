(** * Code Generation for XOR Gadget *)

Require Import String List ZArith.
From ZkirCrypto.DSL Require Import Gadget CExpr WExpr.
From ZkirCrypto.Gadgets.Bitwise Require Import Xor.
From ZkirCrypto.Synthesis Require Import PrettyPrint.

Import ListNotations.
Open Scope string_scope.

(** Generate Rust code for the XOR gadget *)
Definition xor_rust_code : string :=
  gen_gadget_module_full "Xor" xor_lookup_gadget.

(** Compute and display the generated code.
    Use: Eval vm_compute in xor_rust_code.
    or extract to OCaml/Haskell for file output *)

(** For testing, we can also use the simpler module generator *)
Definition xor_rust_simple : string :=
  gen_gadget_module "Xor" xor_lookup_gadget.
