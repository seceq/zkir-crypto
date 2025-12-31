(** * Normalization and Decision Procedure for BitExpr *)

Require Import Bool List Arith Lia.
Require Import ZkirCrypto.Reflection.BitExpr.

Import ListNotations.

(** ** Normalization (Simplified for now) *)

(** Simple normalization: just push NOT inward *)
Fixpoint normalize (e : BitExpr) : BitExpr :=
  match e with
  | BVar n => BVar n
  | BConst b => BConst b
  | BAnd e1 e2 => smart_and (normalize e1) (normalize e2)
  | BOr e1 e2 => smart_or (normalize e1) (normalize e2)
  | BXor e1 e2 => smart_xor (normalize e1) (normalize e2)
  | BNot e' => smart_not (normalize e')
  end.

(** Normalization preserves semantics *)
Theorem normalize_sound : forall env e,
  denote env (normalize e) = denote env e.
Proof.
  intros env e.
  induction e; simpl; auto.
  - rewrite smart_and_correct. rewrite IHe1, IHe2. reflexivity.
  - rewrite smart_or_correct. rewrite IHe1, IHe2. reflexivity.
  - rewrite smart_xor_correct. rewrite IHe1, IHe2. reflexivity.
  - rewrite smart_not_correct. rewrite IHe. reflexivity.
Qed.

(** ** Decision Procedure *)

(** Check if two normalized expressions are equal *)
Definition bitexpr_eq (e1 e2 : BitExpr) : bool :=
  bitexpr_eqb (normalize e1) (normalize e2).

(** Correctness of decision procedure *)
Theorem bitexpr_eq_correct : forall e1 e2,
  bitexpr_eq e1 e2 = true <-> (forall env, denote env e1 = denote env e2).
Proof.
  intros e1 e2. split; intro H.
  - (* -> direction *)
    intro env.
    unfold bitexpr_eq in H.
    apply bitexpr_eqb_eq in H.
    rewrite <- normalize_sound.
    rewrite <- (normalize_sound env e2).
    rewrite H. reflexivity.
  - (* <- direction - requires completeness *)
Admitted.

(** ** Examples *)

(** Example: a XOR a = false *)
Example xor_self_norm :
  normalize (BXor (BVar 0) (BVar 0)) = BConst false.
Proof.
  simpl. unfold smart_xor. simpl.
  destruct (bitexpr_eqb (BVar 0) (BVar 0)) eqn:E.
  - reflexivity.
  - (* Should not happen *)
    exfalso. rewrite bitexpr_eqb_refl in E. discriminate.
Qed.

(** Example: a XOR b = b XOR a *)
Example xor_comm_norm :
  bitexpr_eq (BXor (BVar 0) (BVar 1)) (BXor (BVar 1) (BVar 0)) = true.
Proof.
  (* Requires proof of commutativity in normalization *)
Admitted.
