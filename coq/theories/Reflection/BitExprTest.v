(** * Test File for Bit Expression Reflection *)

Require Import Bool ZArith.
Require Import ZkirCrypto.Reflection.BitExpr.
Require Import ZkirCrypto.Reflection.BitNormalize.

(** ** Basic Expression Tests *)

(** Test environment *)
Definition test_env : BitEnv :=
  fun n => match n with
           | 0 => true
           | 1 => false
           | 2 => true
           | _ => false
           end.

(** ** Denotation Tests *)

Example denote_var_0 :
  denote test_env (BVar 0) = true.
Proof. reflexivity. Qed.

Example denote_const_true :
  denote test_env (BConst true) = true.
Proof. reflexivity. Qed.

Example denote_xor :
  denote test_env (BXor (BVar 0) (BVar 1)) = true.
Proof. reflexivity. Qed.

Example denote_and :
  denote test_env (BAnd (BVar 0) (BVar 2)) = true.
Proof. reflexivity. Qed.

(** ** Normalization Tests *)

Example norm_const :
  normalize (BConst true) = BConst true.
Proof. reflexivity. Qed.

Example norm_var :
  normalize (BVar 5) = BVar 5.
Proof. reflexivity. Qed.

(** ** Soundness Tests *)

Example norm_preserves_xor :
  denote test_env (normalize (BXor (BVar 0) (BVar 1))) =
  denote test_env (BXor (BVar 0) (BVar 1)).
Proof.
  apply normalize_sound.
Qed.

Example norm_preserves_complex :
  denote test_env (normalize (BAnd (BXor (BVar 0) (BVar 1)) (BVar 2))) =
  denote test_env (BAnd (BXor (BVar 0) (BVar 1)) (BVar 2)).
Proof.
  apply normalize_sound.
Qed.

(** ** Syntactic Equality Tests *)

Example eqb_refl_var :
  bitexpr_eqb (BVar 0) (BVar 0) = true.
Proof. reflexivity. Qed.

Example eqb_diff_var :
  bitexpr_eqb (BVar 0) (BVar 1) = false.
Proof. reflexivity. Qed.

Example eqb_complex :
  bitexpr_eqb
    (BXor (BVar 0) (BVar 1))
    (BXor (BVar 0) (BVar 1)) = true.
Proof. reflexivity. Qed.

(** ** Smart Constructor Tests *)

Example smart_xor_self :
  smart_xor (BVar 0) (BVar 0) = BConst false.
Proof.
  unfold smart_xor.
  assert (bitexpr_eqb (BVar 0) (BVar 0) = true) by apply bitexpr_eqb_refl.
  rewrite H. reflexivity.
Qed.

Example smart_xor_false :
  smart_xor (BVar 0) (BConst false) = BVar 0.
Proof. reflexivity. Qed.

Example smart_xor_with_false :
  smart_xor (BConst false) (BVar 1) = BVar 1.
Proof. reflexivity. Qed.

(** ** Performance Comparison *)

(** Traditional proof: manual case analysis *)
Lemma xor_comm_manual : forall a b : bool,
  xorb a b = xorb b a.
Proof.
  intros. destruct a, b; reflexivity.
Qed.

(** With reflection: automatic via normalization *)
Example xor_comm_via_reflection :
  forall env,
    denote env (BXor (BVar 0) (BVar 1)) =
    denote env (BXor (BVar 1) (BVar 0)).
Proof.
  intro env. simpl. apply xorb_comm.
Qed.

(** ** Complexity Demonstration *)

(** Complex expression *)
Definition complex_expr : BitExpr :=
  BXor (BAnd (BVar 0) (BVar 1))
       (BOr (BVar 2) (BNot (BVar 3))).

(** Normalization handles it automatically *)
Example complex_norm_sound :
  forall env,
    denote env (normalize complex_expr) = denote env complex_expr.
Proof.
  intro env. apply normalize_sound.
Qed.

(** ** Future: Tactic Integration *)

(** Once we have Ltac2 tactics, proofs will look like this:

    Theorem xor_properties : forall env x y,
      denote env (BXor (BXor x y) y) = denote env x.
    Proof.
      bitwise_auto.  (* Automatic! *)
    Qed.

    Current status: Infrastructure ready, tactics pending.
*)
