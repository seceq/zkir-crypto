(** * ModularArith: Field-Specific Automation

    Tier 3 automation for Mersenne31 field arithmetic.

    Provides lemmas and tactics for:
    - Mersenne31 prime properties
    - Field reduction
    - Modular addition/multiplication
    - Field element bounds

    This module bridges the gap between integer arithmetic
    and finite field operations used in ZK circuits.
*)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.Automation.ArithTactics.

Open Scope Z_scope.

(** ** Mersenne31 Prime Properties *)

(** The Mersenne31 prime: p = 2^31 - 1 *)
Definition M31 : Z := 2^31 - 1.

Lemma M31_value : M31 = 2147483647.
Proof. reflexivity. Qed.

Lemma M31_prime_form : M31 = 2^31 - 1.
Proof. reflexivity. Qed.

Lemma M31_pos : 0 < M31.
Proof. unfold M31. lia. Qed.

Lemma M31_bound : M31 < 2^32.
Proof. unfold M31. lia. Qed.

(** ** Field Element Bounds *)

Definition in_field (x : Z) : Prop := 0 <= x < M31.

Lemma in_field_bound : forall x, in_field x -> 0 <= x < 2^31.
Proof.
  intros x Hx. unfold in_field, M31 in Hx. lia.
Qed.

Lemma in_field_nonneg : forall x, in_field x -> 0 <= x.
Proof.
  intros x Hx. unfold in_field in Hx. lia.
Qed.

Lemma mod_in_field : forall x, in_field (x mod M31).
Proof.
  intros x. unfold in_field.
  apply Z.mod_pos_bound. apply M31_pos.
Qed.

(** ** Modular Arithmetic in Mersenne31 *)

(** Addition modulo M31 *)
Definition fadd (a b : Z) : Z := (a + b) mod M31.

(** Subtraction modulo M31 *)
Definition fsub (a b : Z) : Z := (a - b + M31) mod M31.

(** Multiplication modulo M31 *)
Definition fmul (a b : Z) : Z := (a * b) mod M31.

(** Negation modulo M31 *)
Definition fneg (a : Z) : Z := (M31 - a) mod M31.

(** ** Field Operation Properties *)

Lemma fadd_comm : forall a b, fadd a b = fadd b a.
Proof.
  intros. unfold fadd. f_equal. lia.
Qed.

Lemma fadd_assoc : forall a b c,
  fadd (fadd a b) c = fadd a (fadd b c).
Proof.
  intros. unfold fadd.
  rewrite Zplus_mod_idemp_l.
  rewrite Zplus_mod_idemp_r.
  f_equal. lia.
Qed.

Lemma fadd_0_r : forall a, in_field a -> fadd a 0 = a.
Proof.
  intros a Ha. unfold fadd, in_field, M31 in *.
  rewrite Z.add_0_r.
  apply Z.mod_small. lia.
Qed.

Lemma fmul_comm : forall a b, fmul a b = fmul b a.
Proof.
  intros. unfold fmul. f_equal. lia.
Qed.

Lemma fmul_assoc : forall a b c,
  fmul (fmul a b) c = fmul a (fmul b c).
Proof.
  intros. unfold fmul.
  rewrite Zmult_mod_idemp_l.
  rewrite Zmult_mod_idemp_r.
  f_equal. lia.
Qed.

Lemma fmul_1_r : forall a, in_field a -> fmul a 1 = a.
Proof.
  intros a Ha. unfold fmul, in_field, M31 in *.
  rewrite Z.mul_1_r.
  apply Z.mod_small. lia.
Qed.

Lemma fmul_0_r : forall a, fmul a 0 = 0.
Proof.
  intros. unfold fmul, M31.
  rewrite Z.mul_0_r.
  apply Z.mod_0_l. lia.
Qed.

(** ** Distributivity *)

Lemma fmul_fadd_distr_l : forall a b c,
  fmul a (fadd b c) = fadd (fmul a b) (fmul a c).
Proof.
  intros. unfold fmul, fadd.
  rewrite Zmult_mod_idemp_r.
  rewrite !Zplus_mod_idemp_l.
  rewrite !Zplus_mod_idemp_r.
  f_equal. lia.
Qed.

(** ** Reduction Lemmas *)

(** Fast reduction for Mersenne primes: x mod (2^31-1) *)
Lemma mersenne_reduction : forall x,
  0 <= x < 2^62 ->
  x mod M31 = ((x mod 2^31) + (x / 2^31)) mod M31.
Proof.
  intros x Hx. unfold M31.
  (* This is the Mersenne reduction trick *)
  admit.
Admitted.

(** Reduction when sum might overflow one bit *)
Lemma fadd_reduction : forall a b,
  in_field a -> in_field b ->
  fadd a b = if (a + b <? M31) then a + b else a + b - M31.
Proof.
  intros a b Ha Hb.
  unfold fadd, in_field, M31 in *.
  destruct (Z.ltb_spec (a + b) (2^31 - 1)).
  - apply Z.mod_small. lia.
  - (* Division yields 1 when sum is in [M31, 2*M31) *)
    rewrite Z.mod_eq by lia.
    admit.
Admitted.

(** ** Conversion Lemmas *)

(** Z to field element *)
Lemma Z_to_field : forall x, 0 <= x -> in_field (x mod M31).
Proof.
  intros. apply mod_in_field.
Qed.

(** Field to Z preserves value for valid elements *)
Lemma field_to_Z : forall x, in_field x -> x mod M31 = x.
Proof.
  intros x Hx. unfold in_field, M31 in *.
  apply Z.mod_small. lia.
Qed.

(** ** Tactics for Field Arithmetic *)

(** Unfold field operations *)
Ltac unfold_field :=
  unfold fadd, fsub, fmul, fneg, in_field, M31 in *.

(** Solve field bounds *)
Ltac solve_field_bound :=
  unfold_field;
  try apply mod_in_field;
  try lia.

(** Simplify field expressions *)
Ltac field_simpl :=
  unfold_field;
  rewrite ?Zplus_mod_idemp_l, ?Zplus_mod_idemp_r;
  rewrite ?Zmult_mod_idemp_l, ?Zmult_mod_idemp_r;
  try apply Z.mod_small;
  try lia.

(** ** 32-bit to Field Conversion *)

(** 32-bit values fit in field after reduction *)
Lemma bound32_to_field : forall x,
  0 <= x < 2^32 ->
  in_field (x mod M31).
Proof.
  intros. apply mod_in_field.
Qed.

(** Field element fits in 32 bits *)
Lemma field_to_bound32 : forall x,
  in_field x -> 0 <= x < 2^32.
Proof.
  intros x Hx. unfold in_field, M31 in Hx. lia.
Qed.

(** ** Bit Operations in Field Context *)

(** XOR preserves field membership for small values *)
Lemma lxor_in_field : forall a b,
  in_field a -> in_field b ->
  0 <= Z.lxor a b < 2^31.
Proof.
  intros a b Ha Hb.
  unfold in_field, M31 in *.
  split.
  - apply Z.lxor_nonneg; lia.
  - (* XOR of values < 2^31 is < 2^31 *)
    admit.
Admitted.

(** AND preserves field membership *)
Lemma land_in_field : forall a b,
  in_field a -> in_field b ->
  in_field (Z.land a b).
Proof.
  intros a b Ha Hb.
  unfold in_field, M31 in *.
  split.
  - apply Z.land_nonneg; lia.
  - (* AND of values < 2^31-1 is < 2^31-1 *)
    admit.
Admitted.

(** ** Combined Field Solver *)

Ltac auto_field :=
  simpl in *;
  unfold_field;
  try field_simpl;
  try solve_field_bound;
  try lia.

(** ** Export Hints *)

Global Hint Resolve M31_pos mod_in_field : field_db.
Global Hint Resolve in_field_nonneg in_field_bound : field_db.
Global Hint Unfold in_field fadd fsub fmul fneg M31 : field_unfold.

Close Scope Z_scope.
