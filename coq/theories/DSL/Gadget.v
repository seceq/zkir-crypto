(** * Gadget Framework *)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.
Require Import ZkirCrypto.DSL.WExpr.

Record Gadget := mkGadget {
  gadget_name : nat;
  num_inputs : nat;
  num_outputs : nat;
  num_internals : nat;
  constraints : list CExpr;
  witness : list WExpr;
  spec : list Z -> list Z;
}.

Definition width (g : Gadget) : nat :=
  num_inputs g + num_outputs g + num_internals g.

Definition gadget_complete (g : Gadget) : Prop :=
  forall (vals : list Z),
    length vals = num_inputs g ->
    Forall (fun x => (0 <= x < Z.pow 2 32)%Z) vals ->
    let input_fn := fun i => nth i vals 0%Z in
    let wires_Z := map (weval input_fn) (witness g) in
    length wires_Z = width g ->
    let wire_fn := fun i => Z_to_F (nth i wires_Z 0%Z) in
    Forall (satisfied wire_fn) (constraints g).

Definition gadget_sound (g : Gadget) : Prop :=
  forall (vals wires : list Z),
    length vals = num_inputs g ->
    length wires = width g ->
    (forall i, (i < num_inputs g)%nat -> nth i wires 0%Z = nth i vals 0%Z) ->
    let wire_fn := fun i => Z_to_F (nth i wires 0%Z) in
    Forall (satisfied wire_fn) (constraints g) ->
    let outs := firstn (num_outputs g) (skipn (num_inputs g) wires) in
    outs = spec g vals.

Definition gadget_correct (g : Gadget) : Prop :=
  gadget_complete g /\ gadget_sound g.

Definition identity_gadget (n : nat) : Gadget := {|
  gadget_name := O;
  num_inputs := n;
  num_outputs := n;
  num_internals := O;
  constraints := map (fun i => CSub (CVar i) (CVar (n + i))) (seq O n);
  witness := map WInput (seq O n) ++ map WInput (seq O n);
  spec := fun xs => xs;
|}.

Definition const_gadget (c : Z) : Gadget := {|
  gadget_name := 1;
  num_inputs := O;
  num_outputs := 1;
  num_internals := O;
  constraints := [CSub (CVar O) (CConst (Z_to_F c))];
  witness := [WConst c];
  spec := fun _ => [c];
|}.

Lemma width_eq : forall g, width g = num_inputs g + num_outputs g + num_internals g.
Proof. reflexivity. Qed.

Lemma identity_width : forall n, width (identity_gadget n) = 2 * n.
Proof. unfold width, identity_gadget. simpl. lia. Qed.

Lemma const_width : forall c, width (const_gadget c) = 1.
Proof. unfold width, const_gadget. simpl. reflexivity. Qed.
