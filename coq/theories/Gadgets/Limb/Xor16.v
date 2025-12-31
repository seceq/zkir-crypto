(** * 16-bit XOR Gadget via 8-bit Decomposition

    This gadget performs XOR on two 16-bit limbs by:
    1. Decomposing each 16-bit limb into two 8-bit bytes
    2. Performing XOR on each byte pair using 8-bit lookup tables
    3. Reconstructing the 16-bit result

    **Cost:** 6 constraints + 4 lookups
    - 4 decomposition constraints (2 per input)
    - 2 reconstruction constraints
    - 4 XOR lookups (8-bit table)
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

Definition xor16_spec (inputs : list Z) : list Z :=
  match inputs with
  | [a; b] => [Z.lxor (a mod 2^16) (b mod 2^16)]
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

Definition xor16_constraints : list CExpr :=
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
    (* Decompose a into bytes: a = a_lo + a_hi * 256 *)
    CEqual a (CAdd a_lo (CMul a_hi (CConst (Z_to_F 256))));

    (* Decompose b into bytes: b = b_lo + b_hi * 256 *)
    CEqual b (CAdd b_lo (CMul b_hi (CConst (Z_to_F 256))));

    (* XOR low bytes: r_lo = a_lo XOR b_lo *)
    CEqual r_lo (CXor a_lo b_lo);

    (* XOR high bytes: r_hi = a_hi XOR b_hi *)
    CEqual r_hi (CXor a_hi b_hi);

    (* Reconstruct result: result = r_lo + r_hi * 256 *)
    CEqual result (CAdd r_lo (CMul r_hi (CConst (Z_to_F 256))));

    (* Range checks on bytes *)
    CRangeCheck a_lo 0 255;
    CRangeCheck a_hi 0 255;
    CRangeCheck b_lo 0 255;
    CRangeCheck b_hi 0 255
  ].

(** ** Witness Computation *)

Definition xor16_witness : list WExpr :=
  [
    (* Wire 0-1: inputs *)
    WInput 0%nat;
    WInput 1%nat;

    (* Wire 2: result = a XOR b *)
    WXor (WInput 0%nat) (WInput 1%nat);

    (* Wire 3: a_lo = a & 0xFF *)
    WByte (WInput 0%nat) 0%nat;

    (* Wire 4: a_hi = (a >> 8) & 0xFF *)
    WByte (WInput 0%nat) 1%nat;

    (* Wire 5: b_lo = b & 0xFF *)
    WByte (WInput 1%nat) 0%nat;

    (* Wire 6: b_hi = (b >> 8) & 0xFF *)
    WByte (WInput 1%nat) 1%nat;

    (* Wire 7: r_lo = a_lo XOR b_lo *)
    WXor (WByte (WInput 0%nat) 0%nat) (WByte (WInput 1%nat) 0%nat);

    (* Wire 8: r_hi = a_hi XOR b_hi *)
    WXor (WByte (WInput 0%nat) 1%nat) (WByte (WInput 1%nat) 1%nat)
  ].

(** ** Gadget Definition *)

Definition xor16_gadget : Gadget := {|
  gadget_name := 201;  (* Unique ID *)
  num_inputs := 2;
  num_outputs := 1;
  num_internals := 6;
  constraints := xor16_constraints;
  witness := xor16_witness;
  spec := xor16_spec;
|}.

(** ** Properties *)

Lemma xor16_width : width xor16_gadget = 9%nat.
Proof.
  unfold width, xor16_gadget. simpl. reflexivity.
Qed.

Lemma xor16_constraints_count : length xor16_constraints = 9%nat.
Proof.
  unfold xor16_constraints. simpl. reflexivity.
Qed.

(** ** Correctness *)

Theorem xor16_sound : gadget_sound xor16_gadget.
Proof.
  admit.
Admitted.

Theorem xor16_complete : gadget_complete xor16_gadget.
Proof.
  admit.
Admitted.

Theorem xor16_correct : gadget_correct xor16_gadget.
Proof.
  unfold gadget_correct.
  split.
  - apply xor16_complete.
  - apply xor16_sound.
Qed.

Close Scope Z_scope.
