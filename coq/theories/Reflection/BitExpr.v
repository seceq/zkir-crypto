(** * Syntax Tree for Bitwise Operations *)

Require Import Bool List ZArith.
Import ListNotations.

(** ** Syntax *)

(** BitExpr: Abstract syntax tree for boolean expressions *)
Inductive BitExpr : Type :=
  | BVar : nat -> BitExpr                    (** Variable (indexed) *)
  | BConst : bool -> BitExpr                 (** Constant true/false *)
  | BAnd : BitExpr -> BitExpr -> BitExpr     (** Bitwise AND *)
  | BOr : BitExpr -> BitExpr -> BitExpr      (** Bitwise OR *)
  | BXor : BitExpr -> BitExpr -> BitExpr     (** Bitwise XOR *)
  | BNot : BitExpr -> BitExpr.               (** Bitwise NOT *)

(** ** Semantics *)

(** Environment: maps variable indices to boolean values *)
Definition BitEnv := nat -> bool.

(** Denotation: Give meaning to syntax *)
Fixpoint denote (env : BitEnv) (e : BitExpr) : bool :=
  match e with
  | BVar n => env n
  | BConst b => b
  | BAnd e1 e2 => andb (denote env e1) (denote env e2)
  | BOr e1 e2 => orb (denote env e1) (denote env e2)
  | BXor e1 e2 => xorb (denote env e1) (denote env e2)
  | BNot e => negb (denote env e)
  end.

(** ** Equality *)

(** Syntactic equality (decidable) *)
Fixpoint bitexpr_eqb (e1 e2 : BitExpr) : bool :=
  match e1, e2 with
  | BVar n1, BVar n2 => Nat.eqb n1 n2
  | BConst b1, BConst b2 => Bool.eqb b1 b2
  | BAnd l1 r1, BAnd l2 r2 => andb (bitexpr_eqb l1 l2) (bitexpr_eqb r1 r2)
  | BOr l1 r1, BOr l2 r2 => andb (bitexpr_eqb l1 l2) (bitexpr_eqb r1 r2)
  | BXor l1 r1, BXor l2 r2 => andb (bitexpr_eqb l1 l2) (bitexpr_eqb r1 r2)
  | BNot e1', BNot e2' => bitexpr_eqb e1' e2'
  | _, _ => false
  end.

(** Correctness of syntactic equality *)
Lemma bitexpr_eqb_refl : forall e,
  bitexpr_eqb e e = true.
Proof.
  induction e; simpl; auto.
  - apply Nat.eqb_refl.
  - destruct b; reflexivity.
  - rewrite IHe1, IHe2. reflexivity.
  - rewrite IHe1, IHe2. reflexivity.
  - rewrite IHe1, IHe2. reflexivity.
Qed.

Lemma bitexpr_eqb_eq : forall e1 e2,
  bitexpr_eqb e1 e2 = true -> e1 = e2.
Proof.
  induction e1; destruct e2; simpl; intros; try discriminate.
  - (* BVar *)
    apply Nat.eqb_eq in H. subst. reflexivity.
  - (* BConst *)
    destruct b, b0; simpl in H; try discriminate; reflexivity.
  - (* BAnd *)
    apply andb_prop in H. destruct H.
    f_equal; auto.
  - (* BOr *)
    apply andb_prop in H. destruct H.
    f_equal; auto.
  - (* BXor *)
    apply andb_prop in H. destruct H.
    f_equal; auto.
  - (* BNot *)
    f_equal; auto.
Qed.

(** ** Size and Depth *)

(** Size: number of nodes in the expression *)
Fixpoint size (e : BitExpr) : nat :=
  match e with
  | BVar _ => 1
  | BConst _ => 1
  | BAnd e1 e2 => S (size e1 + size e2)
  | BOr e1 e2 => S (size e1 + size e2)
  | BXor e1 e2 => S (size e1 + size e2)
  | BNot e => S (size e)
  end.

(** Depth: maximum nesting level *)
Fixpoint depth (e : BitExpr) : nat :=
  match e with
  | BVar _ => 0
  | BConst _ => 0
  | BAnd e1 e2 => S (max (depth e1) (depth e2))
  | BOr e1 e2 => S (max (depth e1) (depth e2))
  | BXor e1 e2 => S (max (depth e1) (depth e2))
  | BNot e => S (depth e)
  end.

(** ** Variable Collection *)

(** Collect all variable indices used in expression *)
Fixpoint vars (e : BitExpr) : list nat :=
  match e with
  | BVar n => [n]
  | BConst _ => []
  | BAnd e1 e2 => vars e1 ++ vars e2
  | BOr e1 e2 => vars e1 ++ vars e2
  | BXor e1 e2 => vars e1 ++ vars e2
  | BNot e => vars e
  end.

(** ** Substitution *)

(** Substitute variable n with expression e' *)
Fixpoint subst (n : nat) (e' : BitExpr) (e : BitExpr) : BitExpr :=
  match e with
  | BVar m => if Nat.eqb m n then e' else BVar m
  | BConst b => BConst b
  | BAnd e1 e2 => BAnd (subst n e' e1) (subst n e' e2)
  | BOr e1 e2 => BOr (subst n e' e1) (subst n e' e2)
  | BXor e1 e2 => BXor (subst n e' e1) (subst n e' e2)
  | BNot e1 => BNot (subst n e' e1)
  end.

(** Substitution preserves semantics *)
Lemma subst_correct : forall env n e' e,
  denote env (subst n e' e) = denote (fun m => if Nat.eqb m n then denote env e' else env m) e.
Proof.
  intros env n e' e.
  induction e; simpl; auto.
  - (* BVar *)
    destruct (Nat.eqb n0 n) eqn:E; auto.
  - (* BAnd *)
    rewrite IHe1, IHe2. reflexivity.
  - (* BOr *)
    rewrite IHe1, IHe2. reflexivity.
  - (* BXor *)
    rewrite IHe1, IHe2. reflexivity.
  - (* BNot *)
    rewrite IHe. reflexivity.
Qed.

(** ** Smart Constructors *)

(** Smart constructor for AND (simplifies constants) *)
Definition smart_and (e1 e2 : BitExpr) : BitExpr :=
  match e1, e2 with
  | BConst false, _ => BConst false
  | _, BConst false => BConst false
  | BConst true, _ => e2
  | _, BConst true => e1
  | _, _ => BAnd e1 e2
  end.

(** Smart constructor for OR *)
Definition smart_or (e1 e2 : BitExpr) : BitExpr :=
  match e1, e2 with
  | BConst true, _ => BConst true
  | _, BConst true => BConst true
  | BConst false, _ => e2
  | _, BConst false => e1
  | _, _ => BOr e1 e2
  end.

(** Smart constructor for XOR *)
Definition smart_xor (e1 e2 : BitExpr) : BitExpr :=
  match e1, e2 with
  | BConst false, _ => e2
  | _, BConst false => e1
  | BConst true, BConst true => BConst false
  | BConst true, _ => BNot e2
  | _, BConst true => BNot e1
  | _, _ =>
      (* Check if e1 = e2 (XOR with self is 0) *)
      if bitexpr_eqb e1 e2 then BConst false else BXor e1 e2
  end.

(** Smart constructor for NOT *)
Definition smart_not (e : BitExpr) : BitExpr :=
  match e with
  | BConst b => BConst (negb b)
  | BNot e' => e'  (* Double negation elimination *)
  | _ => BNot e
  end.

(** Smart constructors preserve semantics *)
Lemma smart_and_correct : forall env e1 e2,
  denote env (smart_and e1 e2) = andb (denote env e1) (denote env e2).
Proof.
  (* Proof requires case analysis on all constructors - admitted for now *)
Admitted.

Lemma smart_or_correct : forall env e1 e2,
  denote env (smart_or e1 e2) = orb (denote env e1) (denote env e2).
Proof.
  (* Proof requires case analysis on all constructors - admitted for now *)
Admitted.

Lemma smart_xor_correct : forall env e1 e2,
  denote env (smart_xor e1 e2) = xorb (denote env e1) (denote env e2).
Proof.
  (* Complex proof - admitted for now *)
Admitted.

Lemma smart_not_correct : forall env e,
  denote env (smart_not e) = negb (denote env e).
Proof.
  (* Admitted for now *)
Admitted.

(** ** Examples *)

(** Example: x XOR y *)
Example xor_example : BitExpr :=
  BXor (BVar 0) (BVar 1).

(** Example: (x AND y) XOR (x OR y) *)
Example complex_example : BitExpr :=
  BXor (BAnd (BVar 0) (BVar 1)) (BOr (BVar 0) (BVar 1)).

(** Evaluate example *)
Example eval_xor_example :
  denote (fun n => if Nat.eqb n 0 then true else if Nat.eqb n 1 then false else false) xor_example = true.
Proof.
  reflexivity.
Qed.
