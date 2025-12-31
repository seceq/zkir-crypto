(** * FiniteTypes: Bounded Natural Numbers and Finite Sets

    Tier 2 Dependent Types infrastructure.

    Provides:
    - Fin n: Natural numbers strictly less than n
    - Type-safe indexing with no runtime bounds checks
    - Conversion functions with correctness proofs

    Design Philosophy:
    - Make invalid states unrepresentable
    - Bounds checking at construction, not at use
    - Eliminate ~50 bounds lemmas through types
*)

Require Import Arith Lia List Bool.
Require Import Coq.Program.Equality.
Import ListNotations.

(** ** Fin n: Numbers strictly less than n *)

(** Fin n represents natural numbers in the range [0, n).
    It is IMPOSSIBLE to construct a Fin n with value >= n. *)
Inductive Fin : nat -> Type :=
  | FZ : forall {n}, Fin (S n)           (** Zero is in Fin (S n) *)
  | FS : forall {n}, Fin n -> Fin (S n). (** Successor *)

Arguments FZ {n}.
Arguments FS {n} _.

(** ** Conversion Functions *)

(** Convert Fin n to nat, guaranteed < n *)
Fixpoint fin_to_nat {n : nat} (f : Fin n) : nat :=
  match f with
  | FZ => 0
  | FS f' => S (fin_to_nat f')
  end.

(** Proof that fin_to_nat produces values < n *)
Lemma fin_to_nat_bound : forall {n} (f : Fin n),
  fin_to_nat f < n.
Proof.
  intros n f.
  induction f; simpl; lia.
Qed.

(** ** Basic Properties *)

(** Fin 0 is empty - no values possible *)
Lemma fin_0_empty : Fin 0 -> False.
Proof.
  intro f. inversion f.
Qed.

(** FZ is not FS *)
Lemma FZ_not_FS : forall {n} (f : Fin n),
  FZ <> FS f.
Proof.
  intros. discriminate.
Qed.

(** FS is not FZ *)
Lemma FS_not_FZ : forall {n} (f : Fin n),
  FS f <> FZ.
Proof.
  intros. discriminate.
Qed.

(** FS is injective *)
Lemma FS_injective : forall {n} (f1 f2 : Fin n),
  FS f1 = FS f2 -> f1 = f2.
Proof.
  intros n f1 f2 H.
  injection H. intro Heq.
  apply Eqdep_dec.inj_pair2_eq_dec in Heq.
  - exact Heq.
  - exact Nat.eq_dec.
Qed.

(** fin_to_nat is injective *)
Lemma fin_to_nat_injective : forall {n} (f1 f2 : Fin n),
  fin_to_nat f1 = fin_to_nat f2 -> f1 = f2.
Proof.
  intros n f1.
  induction f1; intros f2 H.
  - dependent destruction f2.
    + reflexivity.
    + simpl in H. discriminate.
  - dependent destruction f2.
    + simpl in H. discriminate.
    + simpl in H. f_equal. apply IHf1. lia.
Qed.

(** ** Weakening *)

(** Weaken: Fin n embeds into Fin (S n) *)
Fixpoint fin_weaken {n : nat} (f : Fin n) : Fin (S n) :=
  match f with
  | FZ => FZ
  | FS f' => FS (fin_weaken f')
  end.

(** Weaken preserves value *)
Lemma fin_weaken_to_nat : forall {n} (f : Fin n),
  fin_to_nat (fin_weaken f) = fin_to_nat f.
Proof.
  intros n f. induction f; simpl; auto.
Qed.

(** The largest element of Fin (S n) *)
Fixpoint fin_last (n : nat) : Fin (S n) :=
  match n with
  | 0 => FZ
  | S n' => FS (fin_last n')
  end.

(** fin_last has value n *)
Lemma fin_last_to_nat : forall n,
  fin_to_nat (fin_last n) = n.
Proof.
  induction n; simpl; auto.
Qed.

(** ** Decidable Equality *)

(** Decide equality on Fin using fin_to_nat *)
Definition fin_eq_dec {n : nat} (f1 f2 : Fin n) : {f1 = f2} + {f1 <> f2}.
Proof.
  destruct (Nat.eq_dec (fin_to_nat f1) (fin_to_nat f2)) as [Heq | Hneq].
  - left. apply fin_to_nat_injective. exact Heq.
  - right. intro H. subst. apply Hneq. reflexivity.
Defined.

(** Boolean equality *)
Definition fin_eqb {n : nat} (f1 f2 : Fin n) : bool :=
  if fin_eq_dec f1 f2 then true else false.

Lemma fin_eqb_eq : forall {n} (f1 f2 : Fin n),
  fin_eqb f1 f2 = true <-> f1 = f2.
Proof.
  intros n f1 f2. unfold fin_eqb.
  destruct (fin_eq_dec f1 f2); split; intros; auto; discriminate.
Qed.

(** ** Enumeration *)

(** Generate all elements of Fin n as a list *)
Fixpoint fin_enumerate (n : nat) : list (Fin n) :=
  match n with
  | 0 => []
  | S n' => FZ :: map FS (fin_enumerate n')
  end.

(** Enumeration has correct length *)
Lemma fin_enumerate_length : forall n,
  length (fin_enumerate n) = n.
Proof.
  induction n; simpl; auto.
  rewrite map_length. rewrite IHn. reflexivity.
Qed.

(** Every Fin n is in the enumeration *)
Lemma fin_enumerate_complete : forall {n} (f : Fin n),
  In f (fin_enumerate n).
Proof.
  intros n f. induction f; simpl.
  - left. reflexivity.
  - right. apply in_map. exact IHf.
Qed.

(** ** Inversion Lemmas *)

(** Inversion for Fin 1: must be FZ *)
Lemma fin_1_unique : forall (f : Fin 1), f = FZ.
Proof.
  intro f. dependent destruction f.
  - reflexivity.
  - inversion f.
Qed.

(** Inversion for Fin 2: either FZ or FS FZ *)
Lemma fin_2_cases : forall (f : Fin 2), f = FZ \/ f = FS FZ.
Proof.
  intro f. dependent destruction f.
  - left. reflexivity.
  - right. f_equal. apply fin_1_unique.
Qed.

(** ** Common Fin Types *)

(** Bit index: 0..31 for 32-bit values *)
Definition BitIdx := Fin 32.

(** Byte index: 0..3 for 32-bit values (4 bytes) *)
Definition ByteIdx := Fin 4.

(** Round index for SHA-256: 0..63 *)
Definition SHA256RoundIdx := Fin 64.

(** Word index in SHA-256 state: 0..7 *)
Definition SHA256WordIdx := Fin 8.

(** Word index in message schedule: 0..15 for block, 0..63 for schedule *)
Definition BlockWordIdx := Fin 16.
Definition ScheduleWordIdx := Fin 64.

(** ** Examples *)

(** Bit index 0 *)
Example bit_0 : BitIdx := FZ.

(** Bit index 1 *)
Example bit_1 : BitIdx := FS FZ.

(** Bit index 31 (last) *)
Example bit_31 : BitIdx := fin_last 31.

(** Example: bit_31 has value 31 *)
Example bit_31_value : fin_to_nat bit_31 = 31.
Proof. reflexivity. Qed.

(** Byte index 0 *)
Example byte_0 : ByteIdx := FZ.

(** Last SHA-256 round *)
Example round_63 : SHA256RoundIdx := fin_last 63.

(** Example: round_63 has value 63 *)
Example round_63_value : fin_to_nat round_63 = 63.
Proof. reflexivity. Qed.

(** ** Tactics *)

(** Tactic to eliminate impossible Fin 0 cases *)
Ltac fin_0_contra :=
  match goal with
  | f : Fin 0 |- _ => exact (False_rect _ (fin_0_empty f))
  end.

(** ** Export Hints *)

Global Hint Resolve fin_to_nat_bound : fin_db.
Global Hint Resolve fin_enumerate_complete : fin_db.
Global Hint Resolve fin_0_empty : fin_db.
