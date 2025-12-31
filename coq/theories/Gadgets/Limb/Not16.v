(** * 16-bit NOT Gadget

    This gadget performs bitwise NOT on a 16-bit limb.

    NOT(x) = 0xFFFF - x for 16-bit values

    **Cost:** 1 constraint (field subtraction), 0 lookups

    This is much simpler than XOR/AND because it's just arithmetic,
    not requiring lookup tables.
*)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.
Require Import ZkirCrypto.DSL.WExpr.
Require Import ZkirCrypto.DSL.Gadget.
Require Import ZkirCrypto.Gadgets.Limb.Limb16.

Open Scope Z_scope.

(** ** Specification *)

Definition not16_spec (inputs : list Z) : list Z :=
  match inputs with
  | [a] => [Z.lxor (a mod 2^16) (2^16 - 1)]
  | _ => []
  end.

(** ** Wire Layout *)

(**
  Wire 0: a (input, 16-bit)
  Wire 1: result (output, 16-bit)
*)

(** ** Constraints *)

Definition not16_constraints : list CExpr :=
  let a := CWire 0%nat in
  let result := CWire 1%nat in
  [
    (* result = 0xFFFF - a *)
    CEqual result (CSub (CConst (Z_to_F 65535)) a)
  ].

(** ** Witness Computation *)

Definition not16_witness : list WExpr :=
  [
    (* Wire 0: input *)
    WInput 0%nat;

    (* Wire 1: result = NOT a = 0xFFFF XOR a *)
    WNot (WInput 0%nat)
  ].

(** ** Gadget Definition *)

Definition not16_gadget : Gadget := {|
  gadget_name := 203;
  num_inputs := 1;
  num_outputs := 1;
  num_internals := 0;
  constraints := not16_constraints;
  witness := not16_witness;
  spec := not16_spec;
|}.

(** ** Properties *)

Lemma not16_width : width not16_gadget = 2%nat.
Proof. unfold width, not16_gadget. simpl. reflexivity. Qed.

Lemma not16_constraints_count : length not16_constraints = 1%nat.
Proof. unfold not16_constraints. simpl. reflexivity. Qed.

Theorem not16_sound : gadget_sound not16_gadget.
Proof. admit. Admitted.

Theorem not16_complete : gadget_complete not16_gadget.
Proof. admit. Admitted.

Theorem not16_correct : gadget_correct not16_gadget.
Proof.
  unfold gadget_correct. split.
  - apply not16_complete.
  - apply not16_sound.
Qed.

Close Scope Z_scope.
