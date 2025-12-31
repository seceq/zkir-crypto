(** * 16-bit AND Gadget via 8-bit Decomposition

    This gadget performs AND on two 16-bit limbs by:
    1. Decomposing each 16-bit limb into two 8-bit bytes
    2. Performing AND on each byte pair using 8-bit lookup tables
    3. Reconstructing the 16-bit result

    **Cost:** 6 constraints + 4 lookups (same as XOR16)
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

Definition and16_spec (inputs : list Z) : list Z :=
  match inputs with
  | [a; b] => [Z.land (a mod 2^16) (b mod 2^16)]
  | _ => []
  end.

(** ** Wire Layout *)

(**
  Wire 0: a (input, 16-bit)
  Wire 1: b (input, 16-bit)
  Wire 2: result (output, 16-bit)
  Wire 3: a_lo (internal, low byte of a)
  Wire 4: a_hi (internal, high byte of a)
  Wire 5: b_lo (internal, low byte of b)
  Wire 6: b_hi (internal, high byte of b)
  Wire 7: r_lo (internal, low byte of result)
  Wire 8: r_hi (internal, high byte of result)
*)

(** ** Constraints *)

Definition and16_constraints : list CExpr :=
  let a := CWire 0%nat in
  let b := CWire 1%nat in
  let result := CWire 2%nat in
  let a_lo := CWire 3%nat in
  let a_hi := CWire 4%nat in
  let b_lo := CWire 5%nat in
  let b_hi := CWire 6%nat in
  let r_lo := CWire 7%nat in
  let r_hi := CWire 8%nat in
  [
    (* Decompose a into bytes *)
    CEqual a (CAdd a_lo (CMul a_hi (CConst (Z_to_F 256))));

    (* Decompose b into bytes *)
    CEqual b (CAdd b_lo (CMul b_hi (CConst (Z_to_F 256))));

    (* AND low bytes *)
    CEqual r_lo (CAnd a_lo b_lo);

    (* AND high bytes *)
    CEqual r_hi (CAnd a_hi b_hi);

    (* Reconstruct result *)
    CEqual result (CAdd r_lo (CMul r_hi (CConst (Z_to_F 256))));

    (* Range checks *)
    CRangeCheck a_lo 0 255;
    CRangeCheck a_hi 0 255;
    CRangeCheck b_lo 0 255;
    CRangeCheck b_hi 0 255
  ].

(** ** Witness Computation *)

Definition and16_witness : list WExpr :=
  [
    (* Inputs *)
    WInput 0%nat;
    WInput 1%nat;

    (* Result *)
    WAnd (WInput 0%nat) (WInput 1%nat);

    (* Byte decompositions *)
    WByte (WInput 0%nat) 0%nat;
    WByte (WInput 0%nat) 1%nat;
    WByte (WInput 1%nat) 0%nat;
    WByte (WInput 1%nat) 1%nat;

    (* Result bytes *)
    WAnd (WByte (WInput 0%nat) 0%nat) (WByte (WInput 1%nat) 0%nat);
    WAnd (WByte (WInput 0%nat) 1%nat) (WByte (WInput 1%nat) 1%nat)
  ].

(** ** Gadget Definition *)

Definition and16_gadget : Gadget := {|
  gadget_name := 202;
  num_inputs := 2;
  num_outputs := 1;
  num_internals := 6;
  constraints := and16_constraints;
  witness := and16_witness;
  spec := and16_spec;
|}.

(** ** Properties *)

Lemma and16_width : width and16_gadget = 9%nat.
Proof. unfold width, and16_gadget. simpl. reflexivity. Qed.

Lemma and16_constraints_count : length and16_constraints = 9%nat.
Proof. unfold and16_constraints. simpl. reflexivity. Qed.

Theorem and16_sound : gadget_sound and16_gadget.
Proof. admit. Admitted.

Theorem and16_complete : gadget_complete and16_gadget.
Proof. admit. Admitted.

Theorem and16_correct : gadget_correct and16_gadget.
Proof.
  unfold gadget_correct. split.
  - apply and16_complete.
  - apply and16_sound.
Qed.

Close Scope Z_scope.
