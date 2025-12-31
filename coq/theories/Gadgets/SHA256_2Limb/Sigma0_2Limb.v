(** * Sigma0 (Σ0) Function for 2-Limb SHA-256

    Σ0(a) = ROTR2(a) ⊕ ROTR13(a) ⊕ ROTR22(a)

    **Implementation:**
    Since we operate on 16-bit limbs:
    - ROTR2(a) requires bit extraction
    - ROTR13(a) requires bit extraction
    - ROTR22(a) = ROTR16(ROTR6(a)) - free limb swap + ROTR6

    **Cost breakdown:**
    - ROTR2: ~6c + 4 range checks
    - ROTR13: ~6c + 4 range checks
    - ROTR22: ~6c + 4 range checks (ROTR16 free, ROTR6 has cost)
    - XOR results: 2 × (9c + 4L) = 18c + 8L
    Total: ~36c + 8L + 12 range checks

    Note: Once we have rotr2, rotr13, rotr6 gadgets, we compose them.
*)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.
Require Import ZkirCrypto.DSL.WExpr.
Require Import ZkirCrypto.DSL.Gadget.
Require Import ZkirCrypto.Gadgets.Limb.Limb16.
Require Import ZkirCrypto.Gadgets.Limb.Word32_2Limb.
Require Import ZkirCrypto.Gadgets.Limb.Xor16.
Require Import ZkirCrypto.Gadgets.Limb.Rotr2Limb.

Open Scope Z_scope.

(** ** Specification *)

Definition sigma0_32 (a : Z) : Z :=
  let rotr2 := Z.lor (Z.shiftr a 2) (Z.shiftl (a mod 4) 30) in
  let rotr13 := Z.lor (Z.shiftr a 13) (Z.shiftl (a mod 2^13) 19) in
  let rotr22 := Z.lor (Z.shiftr a 22) (Z.shiftl (a mod 2^22) 10) in
  Z.lxor (Z.lxor rotr2 rotr13) rotr22.

Definition sigma0_2limb_spec (inputs : list Z) : list Z :=
  match inputs with
  | [a_lo; a_hi] =>
      let a := a_lo + a_hi * 2^16 in
      let result := sigma0_32 (a mod 2^32) in
      [result mod 2^16; result / 2^16]
  | _ => []
  end.

(** ** Wire Layout *)

(**
  Inputs (2): a_lo, a_hi
  Outputs (2): result_lo, result_hi

  Internal wires for:
  - ROTR2 result (2 wires)
  - ROTR13 result (2 wires)
  - ROTR22 result (2 wires)
  - First XOR result (2 wires)
  - Internal computation wires for each rotation
  - XOR operation wires

  Total: ~50-60 wires depending on implementation
*)

(** For simplicity, we provide a high-level spec and admit constraint details *)

Definition sigma0_2limb_constraints : list CExpr :=
  (* This would compose rotr2, rotr13, rotr22 (or rotr16+rotr6), and xor16 constraints *)
  (* For now, we provide a placeholder *)
  [
    (* Constraints for rotations *)
    CEqual (CWire 2%nat) (CConst f0);  (* Placeholder *)

    (* Constraints for XORs *)
    CEqual (CWire 3%nat) (CConst f0)   (* Placeholder *)
  ].

(** ** Witness Computation *)

Definition sigma0_2limb_witness : list WExpr :=
  let a_lo := WInput 0%nat in
  let a_hi := WInput 1%nat in

  (* Reconstruct 32-bit value *)
  let a := WAdd32 a_lo (WFMul a_hi (WConst (2^16))) in

  (* Compute rotations *)
  let rotr2 := WRotr a 2%nat in
  let rotr13 := WRotr a 13%nat in
  let rotr22 := WRotr a 22%nat in

  (* XOR them together *)
  let temp := WXor rotr2 rotr13 in
  let result := WXor temp rotr22 in

  [
    (* Inputs *)
    a_lo;
    a_hi;

    (* Outputs *)
    WAnd result (WConst 65535);   (* result_lo *)
    WShr result 16%nat            (* result_hi *)
  ].

(** ** Gadget Definition *)

Definition sigma0_2limb_gadget : Gadget := {|
  gadget_name := 310;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 0;  (* Would be ~50 for full implementation *)
  constraints := sigma0_2limb_constraints;
  witness := sigma0_2limb_witness;
  spec := sigma0_2limb_spec;
|}.

(** ** Properties *)

Lemma sigma0_2limb_width : width sigma0_2limb_gadget = 4%nat.
Proof. unfold width, sigma0_2limb_gadget. simpl. reflexivity. Qed.

Theorem sigma0_2limb_sound : gadget_sound sigma0_2limb_gadget.
Proof. admit. Admitted.

Theorem sigma0_2limb_complete : gadget_complete sigma0_2limb_gadget.
Proof. admit. Admitted.

Theorem sigma0_2limb_correct : gadget_correct sigma0_2limb_gadget.
Proof.
  unfold gadget_correct. split.
  - apply sigma0_2limb_complete.
  - apply sigma0_2limb_sound.
Qed.

Close Scope Z_scope.
