(** * DependentTactics: Automation for Dependent Types

    Tier 2 Dependent Types automation infrastructure.

    Provides:
    - Tactics for working with Fin, Vec, BVec
    - Automatic case analysis on finite types
    - Simplification of dependent pattern matching
    - Integration with existing proof automation

    Design Philosophy:
    - Make dependent types easy to work with
    - Automate common patterns
    - Reduce boilerplate in proofs
*)

Require Import Arith Lia List Bool ZArith.
Require Import Coq.Program.Equality.
Require Import ZkirCrypto.Foundations.FiniteTypes.
Require Import ZkirCrypto.Foundations.Vec.
Require Import ZkirCrypto.Foundations.BitVectors.

Import ListNotations.

(** ** Fin Tactics *)

(** Eliminate impossible Fin 0 goals *)
Ltac fin_absurd :=
  match goal with
  | H : Fin 0 |- _ => exact (False_rect _ (fin_0_empty H))
  | |- Fin 0 -> _ => let H := fresh "H" in intro H; exact (False_rect _ (fin_0_empty H))
  end.

(** Destruct Fin (S n) into FZ and FS cases *)
Ltac fin_destruct f :=
  destruct f;
  [ (* FZ case *) | (* FS case *) ].

(** Induct on Fin n *)
Ltac fin_induction f :=
  induction f;
  [ (* FZ case *) | (* FS case *) ].

(** Simplify fin_to_nat expressions *)
Ltac fin_simpl :=
  repeat (
    simpl fin_to_nat in *;
    try rewrite fin_to_nat_bound in *
  ).

(** Solve Fin equality goals *)
Ltac fin_eq :=
  first [
    reflexivity
  | apply fin_to_nat_injective; simpl; lia
  | discriminate
  ].

(** Case analysis on small Fin types *)
Ltac fin_cases_1 f :=
  (* Fin 1: must be FZ *)
  replace f with (@FZ 0) by (symmetry; apply fin_1_unique).

Ltac fin_cases_2 f :=
  (* Fin 2: FZ or FS FZ *)
  destruct (fin_2_cases f) as [Hf | Hf]; rewrite Hf; clear Hf.

(** ** Vec Tactics *)

(** Destruct Vec 0 - must be vnil *)
Ltac vec_0 v :=
  dependent destruction v.

(** Destruct Vec (S n) into head and tail *)
Ltac vec_S v :=
  dependent destruction v.

(** Induction on Vec *)
Ltac vec_induction v :=
  induction v;
  [ (* vnil case *) | (* vcons case *) ].

(** Simplify vec_to_list *)
Ltac vec_to_list_simpl :=
  repeat (
    simpl vec_to_list in *;
    try rewrite vec_to_list_length in *
  ).

(** Prove Vec equality element-wise *)
Ltac vec_eq_ext :=
  apply (f_equal vec_to_list);
  simpl;
  try reflexivity.

(** ** BVec Tactics *)

(** Destruct BVec 0 *)
Ltac bvec_0 v :=
  dependent destruction v.

(** Destruct BVec (S n) *)
Ltac bvec_S v :=
  dependent destruction v.

(** Induction on BVec *)
Ltac bvec_induction v :=
  induction v;
  [ (* bnil case *) | (* bcons case *) ].

(** Simplify BVec operations *)
Ltac bvec_simpl :=
  repeat (
    simpl bvec_xor in *;
    simpl bvec_and in *;
    simpl bvec_or in *;
    simpl bvec_not in *;
    simpl bvec_zero in *;
    simpl bvec_ones in *
  ).

(** Prove BVec equality via Z conversion *)
Ltac bvec_Z_eq :=
  match goal with
  | |- ?v1 = ?v2 =>
      let H := fresh "H" in
      cut (bvec_to_Z v1 = bvec_to_Z v2);
      [ intro H;
        rewrite <- (bvec_to_Z_to_bvec v1);
        rewrite <- (bvec_to_Z_to_bvec v2);
        rewrite H; reflexivity
      | simpl; try ring ]
  end.

(** ** Dependent Equality Tactics *)

(** Simplify dependent equality *)
Ltac dep_eq_simpl :=
  repeat (
    match goal with
    | H : existT _ _ _ = existT _ _ _ |- _ =>
        apply Eqdep_dec.inj_pair2_eq_dec in H; [idtac | decide equality]
    | H : @eq_rect _ _ _ _ _ _ = _ |- _ =>
        try (unfold eq_rect in H; simpl in H)
    end
  ).

(** Rewrite with dependent equalities *)
Ltac dep_rewrite H :=
  match type of H with
  | @eq ?T ?x ?y =>
      match T with
      | Fin _ => rewrite H
      | Vec _ _ => rewrite H
      | BVec _ => rewrite H
      | _ => rewrite H
      end
  end.

(** ** Combined Automation *)

(** Master tactic for Fin goals *)
Ltac auto_fin :=
  repeat (
    try fin_absurd;
    try fin_simpl;
    try fin_eq;
    try lia
  ).

(** Master tactic for Vec goals *)
Ltac auto_vec :=
  repeat (
    try vec_to_list_simpl;
    try vec_eq_ext;
    try reflexivity
  ).

(** Master tactic for BVec goals *)
Ltac auto_bvec :=
  repeat (
    try bvec_simpl;
    try (apply bvec_to_Z_to_bvec);
    try reflexivity
  ).

(** ** Proof Patterns *)

(** Prove properties hold for all elements of Fin n by case analysis *)
Ltac forall_fin_0 :=
  let f := fresh "f" in
  intro f; fin_absurd.

Ltac forall_fin_S :=
  let f := fresh "f" in
  intro f; destruct f.

(** Enumerate all cases for small Fin *)
Ltac fin_exhaustive_1 :=
  let f := fresh "f" in
  intros f; fin_cases_1 f.

Ltac fin_exhaustive_2 :=
  let f := fresh "f" in
  intros f; fin_cases_2 f.

(** ** Vector Access Simplification *)

(** Simplify vget expressions *)
Ltac vget_simpl :=
  repeat (
    simpl vget in *;
    try match goal with
    | |- context[vget (vcons ?x _) FZ] => change (vget (vcons x _) FZ) with x
    | |- context[vget (vcons _ ?v) (FS ?i)] =>
        change (vget (vcons _ v) (FS i)) with (vget v i)
    end
  ).

(** Note: vset operations and vget_vset lemmas would be added when
    vset is defined in Vec.v. Placeholder for future extension. *)

(** ** Index Arithmetic *)

(** Simplify fin_to_nat of constructed Fin values *)
Ltac fin_to_nat_compute :=
  repeat (
    try change (fin_to_nat FZ) with 0;
    try change (fin_to_nat (FS ?f)) with (S (fin_to_nat f))
  );
  simpl.

(** ** Type Casting *)

(** Cast between equal types *)
Ltac type_cast :=
  match goal with
  | |- Vec ?A ?n =>
      match goal with
      | H : Vec A ?m |- _ =>
          let Heq := fresh "Heq" in
          assert (Heq : m = n) by lia;
          rewrite <- Heq; exact H
      end
  | |- BVec ?n =>
      match goal with
      | H : BVec ?m |- _ =>
          let Heq := fresh "Heq" in
          assert (Heq : m = n) by lia;
          rewrite <- Heq; exact H
      end
  end.

(** ** Integration with Standard Tactics *)

(** Enhanced simpl that handles dependent types *)
Ltac dep_simpl :=
  simpl in *;
  fin_simpl;
  vec_to_list_simpl;
  bvec_simpl.

(** Enhanced auto for dependent types *)
Ltac dep_auto :=
  auto;
  try auto_fin;
  try auto_vec;
  try auto_bvec.

(** ** Hint Databases *)

Global Hint Resolve fin_to_nat_bound : dep_db.
Global Hint Resolve fin_0_empty : dep_db.
Global Hint Resolve vec_to_list_length : dep_db.
Global Hint Resolve bvec_to_Z_nonneg : dep_db.
Global Hint Resolve bvec_to_Z_bound : dep_db.

(** ** Examples *)

(** Example: Fin simplification *)
Example fin_simpl_ex : forall (f : Fin 3), fin_to_nat f < 3.
Proof.
  intro f. apply fin_to_nat_bound.
Qed.

(** Example: Vec access *)
Example vec_access_ex : forall (v : Vec nat 3),
  vget v FZ 0 = vhead v.
Proof.
  intro v. vec_S v. reflexivity.
Qed.

(** Example: BVec equality via Z *)
Example bvec_eq_ex :
  bvec_xor (bvec_ones 8) (bvec_ones 8) = bvec_zero 8.
Proof.
  apply bvec_xor_self.
Qed.
