(** * Lookup Table Framework *)

Require Import ZArith List String Bool.
Require Import ZkirCrypto.Field.Mersenne31.

Import ListNotations.
Open Scope Z_scope.

(** ** Helper: List Equality *)

Fixpoint list_beq {A : Type} (eq : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => andb (eq x y) (list_beq eq xs ys)
  | _, _ => false
  end.

(** ** Lookup Table Definition *)

(** A lookup table maps input tuples to output tuples *)
Record LookupTable := {
  table_id : nat;                      (** Unique identifier *)
  table_name : string;                  (** Human-readable name *)
  input_arity : nat;                    (** Number of inputs *)
  output_arity : nat;                   (** Number of outputs *)
  table_entries : list (list Z * list Z); (** (inputs, outputs) pairs *)
}.

(** ** Lookup Operation *)

(** Look up outputs for given inputs *)
Fixpoint lookup_in_list
  (entries : list (list Z * list Z))
  (inputs : list Z) : option (list Z) :=
  match entries with
  | [] => None
  | (inp, out) :: rest =>
      if list_beq Z.eqb inputs inp
      then Some out
      else lookup_in_list rest inputs
  end.

(** Lookup with table *)
Definition table_lookup (tbl : LookupTable) (inputs : list Z) : option (list Z) :=
  lookup_in_list (table_entries tbl) inputs.

(** ** Table Correctness *)

(** A table is correct if all entries satisfy the specification *)
Definition TableCorrectness
  (spec : list Z -> list Z)
  (entries : list (list Z * list Z)) : Prop :=
  forall inputs outputs,
    In (inputs, outputs) entries ->
    spec inputs = outputs.

(** ** Well-Formedness *)

(** All entries have correct arity *)
Definition table_well_formed (tbl : LookupTable) : Prop :=
  forall inputs outputs,
    In (inputs, outputs) (table_entries tbl) ->
    List.length inputs = input_arity tbl /\
    List.length outputs = output_arity tbl.

(** ** Table Size *)

Definition table_size (tbl : LookupTable) : nat :=
  List.length (table_entries tbl).

(** ** Examples *)

(** Example: Simple 2-bit XOR table *)
Example xor2_entries : list (list Z * list Z) :=
  [ ([0; 0], [0]);
    ([0; 1], [1]);
    ([1; 0], [1]);
    ([1; 1], [0])
  ].

Example xor2_table : LookupTable := {|
  table_id := 1;
  table_name := "XOR2";
  input_arity := 2;
  output_arity := 1;
  table_entries := xor2_entries;
|}.

(** Lookup works *)
Example xor2_lookup_01 :
  table_lookup xor2_table [0; 1] = Some [1].
Proof.
  reflexivity.
Qed.

Example xor2_lookup_11 :
  table_lookup xor2_table [1; 1] = Some [0].
Proof.
  reflexivity.
Qed.

(** Table is well-formed *)
Example xor2_well_formed :
  table_well_formed xor2_table.
Proof.
  unfold table_well_formed, xor2_table, xor2_entries.
  simpl. intros.
  repeat (destruct H as [H | H]; [injection H as H1 H2; subst; simpl; auto|]).
  contradiction.
Qed.
