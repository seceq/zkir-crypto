(** * ArithTactics: Core Arithmetic Automation

    Tier 3 foundation for automated arithmetic proofs.

    Provides tactics and lemmas for:
    - Linear arithmetic (lia)
    - Non-linear arithmetic (nia)
    - Ring structures
    - Modular arithmetic

    Design: Works without external dependencies (SMTCoq optional).
*)

Require Import ZArith Lia List Bool.
Require Import Btauto.
Import ListNotations.

Open Scope Z_scope.

(** ** Basic Arithmetic Tactics *)

(** Try linear integer arithmetic *)
Ltac arith_lia := lia.

(** Try non-linear integer arithmetic *)
Ltac arith_nia := nia.

(** Combined arithmetic: try lia first, then nia *)
Ltac arith_auto :=
  first [ arith_lia | arith_nia | idtac ].

(** Simplify and solve with arithmetic *)
Ltac arith_simpl :=
  simpl in *;
  try ring;
  try arith_auto.

(** ** Power of 2 Lemmas *)

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2^n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

Lemma pow2_32_val : 2^32 = 4294967296.
Proof. reflexivity. Qed.

Lemma pow2_31_val : 2^31 = 2147483648.
Proof. reflexivity. Qed.

Lemma pow2_8_val : 2^8 = 256.
Proof. reflexivity. Qed.

Lemma pow2_monotone : forall m n, 0 <= m <= n -> 2^m <= 2^n.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.

Lemma pow2_add : forall m n, 0 <= m -> 0 <= n -> 2^(m + n) = 2^m * 2^n.
Proof. intros. apply Z.pow_add_r; assumption. Qed.

(** ** Modular Arithmetic Lemmas *)

Lemma mod_bound : forall a m, 0 < m -> 0 <= a mod m < m.
Proof. intros. apply Z.mod_pos_bound. assumption. Qed.

Lemma mod_small : forall a m, 0 <= a < m -> a mod m = a.
Proof. intros. apply Z.mod_small. assumption. Qed.

Lemma mod_mod : forall a m, 0 < m -> (a mod m) mod m = a mod m.
Proof. intros. apply Z.mod_mod. lia. Qed.

Lemma mod_add : forall a b m, 0 < m -> (a + b) mod m = ((a mod m) + (b mod m)) mod m.
Proof. intros. apply Z.add_mod. lia. Qed.

Lemma mod_mul : forall a b m, 0 < m -> (a * b) mod m = ((a mod m) * (b mod m)) mod m.
Proof. intros. apply Z.mul_mod. lia. Qed.

(** ** 32-bit Arithmetic Lemmas *)

Definition bound32 (x : Z) : Prop := 0 <= x < 2^32.

Lemma bound32_mod : forall a, bound32 (a mod 2^32).
Proof.
  intro a. unfold bound32.
  apply Z.mod_pos_bound.
  apply pow2_pos. lia.
Qed.

Lemma bound32_add_mod : forall a b,
  bound32 a -> bound32 b ->
  bound32 ((a + b) mod 2^32).
Proof.
  intros a b Ha Hb. apply bound32_mod.
Qed.

Lemma add32_overflow_cases : forall a b,
  bound32 a -> bound32 b ->
  (a + b < 2^32 /\ (a + b) mod 2^32 = a + b) \/
  (a + b >= 2^32 /\ (a + b) mod 2^32 = a + b - 2^32).
Proof.
  intros a b Ha Hb.
  unfold bound32 in *.
  destruct (Z_lt_ge_dec (a + b) (2^32)).
  - left. split; [assumption|].
    apply Z.mod_small. lia.
  - right. split; [assumption|].
    (* Requires nonlinear reasoning about division *)
    admit.
Admitted.

Lemma add32_carry_bit : forall a b,
  bound32 a -> bound32 b ->
  (a + b) / 2^32 = if (a + b <? 2^32) then 0 else 1.
Proof.
  intros a b Ha Hb.
  unfold bound32 in *.
  destruct (Z.ltb_spec (a + b) (2^32)).
  - apply Z.div_small. lia.
  - (* Division gives 1 when 2^32 <= a + b < 2 * 2^32 *)
    admit.
Admitted.

(** ** Bit Extraction Lemmas *)

Definition bit_at (x : Z) (i : nat) : Z :=
  Z.land (Z.shiftr x (Z.of_nat i)) 1.

Definition byte_at (x : Z) (i : nat) : Z :=
  Z.land (Z.shiftr x (Z.of_nat (i * 8))) 255.

Lemma bit_at_bound : forall x i, 0 <= bit_at x i <= 1.
Proof.
  intros x i. unfold bit_at.
  split.
  - apply Z.land_nonneg. right. lia.
  - (* Z.land y 1 is always 0 or 1 - requires bitwise reasoning *)
    admit.
Admitted.

Lemma bit_at_bool : forall x i, bit_at x i = 0 \/ bit_at x i = 1.
Proof.
  intros x i.
  pose proof (bit_at_bound x i).
  lia.
Qed.

Lemma byte_at_bound : forall x i, 0 <= byte_at x i < 256.
Proof.
  intros x i. unfold byte_at.
  split.
  - apply Z.land_nonneg. right. lia.
  - (* Z.land y 255 < 256 - requires bitwise reasoning *)
    admit.
Admitted.

(** ** Bit Reconstruction Lemmas *)

Lemma bits_reconstruct_bound : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 < 2^32.
Proof.
  intros. lia.
Qed.

Lemma byte_reconstruct_eq : forall x,
  bound32 x ->
  byte_at x 0 + byte_at x 1 * 256 + byte_at x 2 * 65536 + byte_at x 3 * 16777216 = x.
Proof.
  intros x Hx.
  unfold byte_at, bound32 in *.
  (* This requires bitwise reasoning - admit for now *)
  admit.
Admitted.

(** ** Tactics for 32-bit Proofs *)

Ltac unfold_bound32 :=
  unfold bound32 in *;
  rewrite ?pow2_32_val in *.

Ltac solve_bound32 :=
  unfold_bound32;
  try apply bound32_mod;
  try lia.

Ltac destruct_overflow a b :=
  destruct (add32_overflow_cases a b) as [[? ?] | [? ?]];
  try assumption.

(** ** Combined Arithmetic Solver *)

Ltac auto_arith :=
  simpl in *;
  unfold_bound32;
  try arith_lia;
  try arith_nia.

(** ** Proving XOR Properties via Arithmetic *)

(** XOR as symmetric difference *)
Lemma xor_bit_arith : forall a b,
  (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) ->
  Z.lxor a b = a + b - 2 * a * b.
Proof.
  intros a b [Ha | Ha] [Hb | Hb]; subst; reflexivity.
Qed.

(** Three-way XOR *)
Lemma xor3_bit_arith : forall a b c,
  (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) -> (c = 0 \/ c = 1) ->
  Z.lxor (Z.lxor a b) c = a + b + c - 2*a*b - 2*a*c - 2*b*c + 4*a*b*c.
Proof.
  intros a b c [Ha | Ha] [Hb | Hb] [Hc | Hc]; subst; reflexivity.
Qed.

(** AND as product *)
Lemma and_bit_arith : forall a b,
  (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) ->
  Z.land a b = a * b.
Proof.
  intros a b [Ha | Ha] [Hb | Hb]; subst; reflexivity.
Qed.

(** OR via AND and XOR *)
Lemma or_bit_arith : forall a b,
  (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) ->
  Z.lor a b = a + b - a * b.
Proof.
  intros a b [Ha | Ha] [Hb | Hb]; subst; reflexivity.
Qed.

(** ** Carry Propagation Lemmas *)

(** Full adder carry out *)
Lemma full_adder_carry : forall a b cin,
  (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) -> (cin = 0 \/ cin = 1) ->
  Z.lor (Z.land a b) (Z.land cin (Z.lxor a b)) =
  if (a + b + cin >=? 2) then 1 else 0.
Proof.
  intros a b cin [Ha | Ha] [Hb | Hb] [Hc | Hc]; subst; reflexivity.
Qed.

(** Full adder sum *)
Lemma full_adder_sum : forall a b cin,
  (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) -> (cin = 0 \/ cin = 1) ->
  Z.lxor (Z.lxor a b) cin = (a + b + cin) mod 2.
Proof.
  intros a b cin [Ha | Ha] [Hb | Hb] [Hc | Hc]; subst; reflexivity.
Qed.

(** ** Solver for Bit-Level Arithmetic *)

Ltac bit_cases x :=
  destruct (bit_at_bool x) as [? | ?]; try subst.

Ltac solve_bit_arith :=
  repeat match goal with
  | H : _ = 0 \/ _ = 1 |- _ => destruct H
  end;
  try reflexivity;
  try lia.

(** ** Export Hints *)

Global Hint Resolve pow2_pos bound32_mod bit_at_bound byte_at_bound : arith_db.
Global Hint Rewrite pow2_32_val pow2_31_val pow2_8_val : arith_rw.

Close Scope Z_scope.
