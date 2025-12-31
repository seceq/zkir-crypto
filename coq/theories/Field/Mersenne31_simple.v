(** * Mersenne-31 Field Arithmetic - Simplified Version  

    This module defines the Mersenne-31 prime field used in Plonky3.
    p = 2^31 - 1 = 2147483647
    
    This is a working version focusing on core definitions.
    Full proofs will be added incrementally.
*)

Require Import ZArith.
Require Import Lia.
Require Import ProofIrrelevance.

Open Scope Z_scope.

(** ** Field Definition *)

(** The Mersenne-31 prime *)
Definition p : Z := 2^31 - 1.

(** Proof that p is actually 2147483647 *)
Lemma p_value : p = 2147483647.
Proof. reflexivity. Qed.

(** p is positive *)
Lemma p_pos : 0 < p.
Proof. unfold p. lia. Qed.

(** Field element: integer in range [0, p) *)
Definition F : Type := { x : Z | 0 <= x < p }.

(** ** Field Operations *)

(** Addition in the field *)
Definition fadd (a b : F) : F.
Proof.
  destruct a as [a Ha], b as [b Hb].
  exists ((a + b) mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

(** Subtraction in the field *)
Definition fsub (a b : F) : F.
Proof.
  destruct a as [a Ha], b as [b Hb].
  exists ((a - b) mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

(** Multiplication in the field *)
Definition fmul (a b : F) : F.
Proof.
  destruct a as [a Ha], b as [b Hb].
  exists ((a * b) mod p).
  apply Z.mod_pos_bound. apply p_pos.
Defined.

(** Negation in the field *)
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
  unfold fadd. simpl.
  f_equal. rewrite Z.add_comm. reflexivity.
Qed.

Lemma fmul_comm : forall a b : F, fmul a b = fmul b a.
Proof.
  intros [a Ha] [b Hb].
  unfold fmul. simpl.
  f_equal. rewrite Z.mul_comm. reflexivity.
Qed.

(** ** Test Theorems *)

Theorem one_plus_one : fadd f1 f1 = f2.
Proof.
  unfold fadd, f1, f2. simpl.
  f_equal.
Qed.

Theorem two_plus_two : F_to_Z (fadd f2 f2) = 4.
Proof.
  unfold F_to_Z, fadd, f2. simpl.
  reflexivity.
Qed.

Close Scope Z_scope.
