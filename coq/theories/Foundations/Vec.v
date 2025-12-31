(** * Vec: Length-Indexed Vectors

    Tier 2 Dependent Types infrastructure.

    Provides:
    - Vec A n: Vectors of exactly n elements of type A
    - Type-safe operations that preserve length invariants
    - No length proofs needed - correctness in the type

    Design Philosophy:
    - Length is part of the type, not a property to prove
    - Operations that change length reflected in return type
    - Eliminate ~100 length lemmas through types
*)

Require Import List Arith Lia Bool.
Require Import Coq.Program.Equality.
Require Import ZkirCrypto.Foundations.FiniteTypes.
Import ListNotations.

(** ** Vec A n: Vectors of length n *)

(** Vec A n is a vector of exactly n elements of type A.
    It is IMPOSSIBLE to construct a Vec A n with wrong length. *)
Inductive Vec (A : Type) : nat -> Type :=
  | vnil : Vec A 0
  | vcons : A -> forall {n}, Vec A n -> Vec A (S n).

Arguments vnil {A}.
Arguments vcons {A} _ {n} _.

(** ** Notation *)

Notation "[| |]" := vnil (format "[| |]").
Notation "[| x |]" := (vcons x vnil).
Notation "[| x ; y ; .. ; z |]" := (vcons x (vcons y .. (vcons z vnil) ..)).

(** ** Conversion Functions - defined early for use in vget *)

(** Convert Vec to list *)
Fixpoint vec_to_list {A : Type} {n : nat} (v : Vec A n) : list A :=
  match v with
  | vnil => []
  | vcons x v' => x :: vec_to_list v'
  end.

(** Convert list to Vec (returns Vec with length = length of list) *)
Fixpoint list_to_vec {A : Type} (l : list A) : Vec A (length l) :=
  match l with
  | [] => vnil
  | x :: l' => vcons x (list_to_vec l')
  end.

(** ** Basic Operations *)

(** Head of non-empty vector *)
Definition vhead {A : Type} {n : nat} (v : Vec A (S n)) : A :=
  match v with
  | vcons x _ => x
  end.

(** Tail of non-empty vector *)
Definition vtail {A : Type} {n : nat} (v : Vec A (S n)) : Vec A n :=
  match v with
  | vcons _ v' => v'
  end.

(** Get element at index - uses nth on the list representation *)
Definition vget {A : Type} {n : nat} (v : Vec A n) (i : Fin n) (default : A) : A :=
  nth (fin_to_nat i) (vec_to_list v) default.

(** Simple version for non-empty vectors *)
Definition vget' {A : Type} {n : nat} (v : Vec A (S n)) (i : Fin (S n)) : A :=
  nth (fin_to_nat i) (vec_to_list v) (vhead v).

(** ** Length Properties *)

(** vec_to_list has correct length (trivial - it's in the type!) *)
Lemma vec_to_list_length : forall {A n} (v : Vec A n),
  length (vec_to_list v) = n.
Proof.
  intros A n v. induction v; simpl; auto.
Qed.

(** Round-trip: list_to_vec then vec_to_list *)
Lemma list_to_vec_to_list : forall {A} (l : list A),
  vec_to_list (list_to_vec l) = l.
Proof.
  intros A l. induction l; simpl; auto.
  rewrite IHl. reflexivity.
Qed.

(** ** Map and Fold *)

(** Map a function over a vector *)
Fixpoint vmap {A B : Type} {n : nat} (f : A -> B) (v : Vec A n) : Vec B n :=
  match v with
  | vnil => vnil
  | vcons x v' => vcons (f x) (vmap f v')
  end.

(** Fold left *)
Fixpoint vfoldl {A B : Type} {n : nat} (f : B -> A -> B) (acc : B) (v : Vec A n) : B :=
  match v with
  | vnil => acc
  | vcons x v' => vfoldl f (f acc x) v'
  end.

(** Fold right *)
Fixpoint vfoldr {A B : Type} {n : nat} (f : A -> B -> B) (acc : B) (v : Vec A n) : B :=
  match v with
  | vnil => acc
  | vcons x v' => f x (vfoldr f acc v')
  end.

(** ** Concatenation *)

(** Append two vectors *)
Fixpoint vapp {A : Type} {m n : nat} (v1 : Vec A m) (v2 : Vec A n) : Vec A (m + n) :=
  match v1 with
  | vnil => v2
  | vcons x v1' => vcons x (vapp v1' v2)
  end.

(** ** Zipwith *)

(** Helper to get head of Vec B (S n) *)
Definition vec_head_B {B : Type} {n : nat} (v : Vec B (S n)) : B :=
  match v with vcons y _ => y end.

(** Helper to get tail of Vec B (S n) *)
Definition vec_tail_B {B : Type} {n : nat} (v : Vec B (S n)) : Vec B n :=
  match v with vcons _ t => t end.

(** Combine two vectors element-wise *)
Fixpoint vzipwith {A B C : Type} {n : nat}
  (f : A -> B -> C) (v1 : Vec A n) : Vec B n -> Vec C n :=
  match v1 in Vec _ m return Vec B m -> Vec C m with
  | vnil => fun _ => vnil
  | @vcons _ x m v1' => fun v2 =>
      vcons (f x (vec_head_B v2)) (vzipwith f v1' (vec_tail_B v2))
  end.

(** ** Replicate *)

(** Create vector of n copies of x *)
Fixpoint vreplicate {A : Type} (n : nat) (x : A) : Vec A n :=
  match n with
  | 0 => vnil
  | S n' => vcons x (vreplicate n' x)
  end.

(** ** Properties *)

(** vmap preserves length (trivial - it's in the type!) *)
Lemma vmap_to_list : forall {A B n} (f : A -> B) (v : Vec A n),
  vec_to_list (vmap f v) = map f (vec_to_list v).
Proof.
  intros A B n f v. induction v; simpl; auto.
  rewrite IHv. reflexivity.
Qed.

(** vget retrieves correct element *)
Lemma vget_nth : forall {A n} (v : Vec A n) (i : Fin n) (d : A),
  vget v i d = nth (fin_to_nat i) (vec_to_list v) d.
Proof.
  intros. reflexivity.
Qed.

(** ** Specialized Vector Types *)

(** 8 words for SHA-256 state *)
Definition Word32Vec8 := Vec nat 8.

(** 16 words for message block *)
Definition Word32Vec16 := Vec nat 16.

(** 64 words for message schedule *)
Definition Word32Vec64 := Vec nat 64.

(** ** Examples *)

(** Example: 3-element vector *)
Example vec3 : Vec nat 3 := [| 1; 2; 3 |].

(** Example: Head of vec3 *)
Example vec3_head : vhead vec3 = 1.
Proof. reflexivity. Qed.

(** Example: Get second element *)
Example vec3_get_1 : vget' vec3 (FS FZ) = 2.
Proof. reflexivity. Qed.

(** Example: Map over vector *)
Example vec3_map : vmap S vec3 = [| 2; 3; 4 |].
Proof. reflexivity. Qed.

(** ** Export Hints *)

Global Hint Resolve vec_to_list_length : vec_db.
