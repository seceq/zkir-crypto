(** * CombinedTactics: Unified Automation Interface

    Tier 3 unified interface combining all automation strategies.

    Provides:
    - Master tactics for gadget proofs
    - Domain-specific automation selectors
    - Graceful degradation without SMTCoq
    - Best-effort proof automation

    This is the main entry point for Tier 3 automation.
*)

Require Import ZArith Lia List Bool.
Require Import Btauto.
Import ListNotations.
Require Import ZkirCrypto.Automation.ArithTactics.
Require Import ZkirCrypto.Automation.BitVectorTactics.
Require Import ZkirCrypto.Automation.ModularArith.
Require Import ZkirCrypto.DSL.Gadget.

Open Scope Z_scope.

(** ** Automation Levels *)

(** Level 1: Basic simplification *)
Ltac level1_simpl :=
  simpl in *;
  try reflexivity;
  try assumption.

(** Level 2: Linear arithmetic *)
Ltac level2_arith :=
  level1_simpl;
  try arith_lia.

(** Level 3: Non-linear arithmetic *)
Ltac level3_nia :=
  level2_arith;
  try arith_nia.

(** Level 4: Bit-vector reasoning *)
Ltac level4_bv :=
  level3_nia;
  try auto_bv.

(** Level 5: Field arithmetic *)
Ltac level5_field :=
  level4_bv;
  try auto_field.

(** ** Master Automation Tactic *)

(** Try all levels in sequence *)
Ltac auto_all :=
  first [
    level1_simpl; [idtac]
  | level2_arith; [idtac]
  | level3_nia; [idtac]
  | level4_bv; [idtac]
  | level5_field; [idtac]
  | idtac "Could not solve automatically"
  ].

(** ** Domain-Specific Tactics *)

(** Bitwise gadget automation *)
Ltac auto_bitwise :=
  simpl in *;
  try bv_simpl;
  try (apply Z.bits_inj; intros; bv_simpl; btauto);
  try lia.

(** Arithmetic gadget automation *)
Ltac auto_arithmetic :=
  simpl in *;
  unfold_bound32;
  try arith_auto;
  try solve_bound32.

(** Lookup table gadget automation *)
Ltac auto_lookup :=
  simpl in *;
  try solve_byte_bound;
  repeat (
    try rewrite ?Z.land_spec;
    try rewrite ?Z.lor_spec;
    try rewrite ?Z.lxor_spec;
    try btauto
  ).

(** ** Constraint Satisfaction Tactics *)

(** Prove a constraint equals zero *)
Ltac prove_constraint_zero :=
  simpl;
  try ring;
  try lia;
  try (unfold_field; ring).

(** Prove wire value is correct *)
Ltac prove_wire_value :=
  simpl;
  try reflexivity;
  try (f_equal; lia);
  try (f_equal; ring).

(** ** Witness Generation Tactics *)

(** Prove witness satisfies bounds *)
Ltac prove_witness_bounds :=
  repeat split;
  try apply mod_in_field;
  try apply bound32_mod;
  try solve_byte_bound;
  try lia.

(** Prove witness length is correct *)
Ltac prove_witness_length :=
  repeat rewrite app_length;
  repeat rewrite map_length;
  simpl;
  reflexivity.

(** ** Gadget Soundness Tactics *)

(** Standard approach for soundness proofs *)
Ltac prove_gadget_sound :=
  unfold gadget_sound;
  intros;
  simpl in *;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ = _ |- _ => subst
  end;
  try prove_constraint_zero;
  try prove_wire_value.

(** ** Gadget Completeness Tactics *)

(** Standard approach for completeness proofs *)
Ltac prove_gadget_complete :=
  unfold gadget_complete;
  intros;
  simpl in *;
  prove_witness_bounds.

(** ** Spec Correctness Tactics *)

(** Prove spec matches expected output *)
Ltac prove_spec_correct :=
  intros;
  simpl;
  try reflexivity;
  try (f_equal; ring);
  try (f_equal; lia).

(** ** Combined Gadget Proof Tactics *)

(** Full automation for simple gadgets *)
Ltac auto_gadget_proof :=
  split;
  [ prove_gadget_complete
  | prove_gadget_sound
  ].

(** ** Specific Gadget Tactics *)

(** XOR gadget *)
Ltac auto_xor :=
  auto_bitwise;
  try (apply Z.bits_inj; intros i Hi;
       rewrite ?Z.lxor_spec;
       btauto).

(** AND gadget *)
Ltac auto_and :=
  auto_bitwise;
  try (apply Z.bits_inj; intros i Hi;
       rewrite ?Z.land_spec;
       btauto).

(** OR gadget *)
Ltac auto_or :=
  auto_bitwise;
  try (apply Z.bits_inj; intros i Hi;
       rewrite ?Z.lor_spec;
       btauto).

(** NOT gadget *)
Ltac auto_not :=
  auto_bitwise;
  try (apply Z.bits_inj; intros i Hi;
       rewrite ?Z.lxor_spec;
       btauto).

(** ROTR gadget *)
Ltac auto_rotr :=
  auto_bitwise;
  try (apply Z.bits_inj; intros i Hi;
       rewrite ?Z.lor_spec, ?Z.land_spec;
       rewrite ?Z.shiftr_spec, ?Z.shiftl_spec_high, ?Z.shiftl_spec_low by lia;
       btauto).

(** SHR gadget *)
Ltac auto_shr :=
  auto_bitwise;
  try (apply Z.bits_inj; intros i Hi;
       rewrite ?Z.shiftr_spec by lia;
       btauto).

(** ADD32 gadget *)
Ltac auto_add32_full :=
  auto_arithmetic;
  try (unfold bound32; lia);
  try apply bound32_mod.

(** ** Lookup Table Specific Tactics *)

(** Byte decomposition *)
Ltac decompose_bytes :=
  repeat match goal with
  | |- context[extract_byte_z ?x ?i] =>
      let H := fresh "Hbyte" in
      assert (H : 0 <= extract_byte_z x i < 256) by apply extract_byte_bound
  end.

(** Byte reconstruction *)
Ltac reconstruct_bytes :=
  try (unfold combine_bytes_z;
       repeat rewrite Z.lor_spec;
       repeat rewrite Z.shiftl_spec_high by lia;
       repeat rewrite Z.shiftl_spec_low by lia;
       btauto).

(** ** Hint Databases *)

(** Combined hint database *)
Global Hint Resolve
  M31_pos mod_in_field
  bound32_mod bit_at_bound byte_at_bound
  extract_byte_bound land_mask_bound
  : combined_db.

(** Rewrite database for simplification *)
Global Hint Rewrite
  Z.add_0_r Z.add_0_l Z.mul_1_r Z.mul_1_l Z.mul_0_r Z.mul_0_l
  Z.lxor_0_r Z.land_0_r Z.lor_0_r
  Z.lxor_nilpotent
  : combined_rw.

(** ** Summary

    Usage:
    - For simple proofs: auto_all
    - For bitwise gadgets: auto_bitwise or auto_xor/auto_and/etc.
    - For arithmetic gadgets: auto_arithmetic or auto_add32_full
    - For lookup gadgets: auto_lookup
    - For full gadget proofs: auto_gadget_proof

    The tactics are designed to:
    1. Try simple approaches first (reflexivity, assumption)
    2. Escalate to more powerful tactics if needed
    3. Fall back gracefully if automation fails
    4. Leave clear goals for manual completion
*)

Close Scope Z_scope.
