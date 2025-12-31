(** * Mersenne-31 Field Arithmetic

    This module defines the Mersenne-31 prime field used in Plonky3.
    p = 2^31 - 1 = 2147483647
*)

Require Import ZArith.
Require Import Lia.
Require Import ProofIrrelevance.

Open Scope Z_scope.

(** ** Field Definition *)

Definition p : Z := 2^31 - 1.

Lemma p_value : p = 2147483647.
Proof. reflexivity. Qed.

Lemma p_pos : 0 < p.
Proof. unfold p. lia. Qed.

Definition F : Type := { x : Z | 0 <= x < p }.

(** ** Field Operations *)

Definition fadd (a b : F) : F.
Proof.
  destruct a as [a Ha], b as [b Hb].
  exists ((a + b) mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

Definition fsub (a b : F) : F.
Proof.
  destruct a as [a Ha], b as [b Hb].
  exists ((a - b) mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

Definition fmul (a b : F) : F.
Proof.
  destruct a as [a Ha], b as [b Hb].
  exists ((a * b) mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

Definition fneg (a : F) : F.
Proof.
  destruct a as [a Ha].
  exists ((-a) mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

(** ** Field Constants *)

Definition f0 : F.
Proof. exists 0. unfold p. lia. Defined.

Definition f1 : F.
Proof. exists 1. unfold p. lia. Defined.

Definition f2 : F.
Proof. exists 2. unfold p. lia. Defined.

(** ** Conversion Functions *)

Definition Z_to_F (x : Z) : F.
Proof.
  exists (x mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

Definition F_to_Z (x : F) : Z := proj1_sig x.

(** ** Basic Properties *)

Lemma F_eq_dec : forall (a b : F), {a = b} + {a <> b}.
Proof.
  intros [a Ha] [b Hb].
  destruct (Z.eq_dec a b); [left | right].
  - subst. f_equal. apply proof_irrelevance.
  - intro H. injection H. auto.
Qed.

Lemma fadd_comm : forall a b : F, fadd a b = fadd b a.
Proof.
  intros [a Ha] [b Hb].
  unfold fadd. simpl. f_equal. rewrite Z.add_comm. reflexivity.
Qed.

Lemma fmul_comm : forall a b : F, fmul a b = fmul b a.
Proof.
  intros [a Ha] [b Hb].
  unfold fmul. simpl. f_equal. rewrite Z.mul_comm. reflexivity.
Qed.

(** ** Test Theorems *)

Theorem one_plus_one : F_to_Z (fadd f1 f1) = 2.
Proof.
  unfold F_to_Z, fadd, f1. simpl. reflexivity.
Qed.

Theorem two_plus_two : F_to_Z (fadd f2 f2) = 4.
Proof.
  unfold F_to_Z, fadd, f2. simpl. reflexivity.
Qed.

Theorem two_times_three : F_to_Z (fmul f2 (Z_to_F 3)) = 6.
Proof.
  unfold F_to_Z, fmul, f2, Z_to_F. simpl. reflexivity.
Qed.

Close Scope Z_scope.
