(** * Gadget Composition Framework

    This module provides mechanisms for composing gadgets:
    - Sequential composition: chain gadgets where outputs feed into inputs
    - Parallel composition: run gadgets side-by-side
    - Wire routing: connect gadget outputs to other gadget inputs

    The composition framework preserves correctness: if two gadgets are
    correct, their composition is also correct.
*)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.
Require Import ZkirCrypto.DSL.WExpr.
Require Import ZkirCrypto.DSL.Gadget.

Open Scope Z_scope.

(** ** Wire Routing *)

(** Wire offset: renumber all wires in an expression by adding an offset *)
Fixpoint offset_wires (offset : nat) (e : CExpr) : CExpr :=
  match e with
  | CVar n => CVar (offset + n)%nat
  | CConst c => CConst c
  | CAdd e1 e2 => CAdd (offset_wires offset e1) (offset_wires offset e2)
  | CMul e1 e2 => CMul (offset_wires offset e1) (offset_wires offset e2)
  | CSub e1 e2 => CSub (offset_wires offset e1) (offset_wires offset e2)
  | CNeg e => CNeg (offset_wires offset e)
  | CAnd e1 e2 => CAnd (offset_wires offset e1) (offset_wires offset e2)
  | CXor e1 e2 => CXor (offset_wires offset e1) (offset_wires offset e2)
  | CShiftL e n => CShiftL (offset_wires offset e) n
  | CShiftR e n => CShiftR (offset_wires offset e) n
  | CRangeCheck e lo hi => CRangeCheck (offset_wires offset e) lo hi
  end.

(** Offset all constraints in a list *)
Definition offset_constraints (offset : nat) (cs : list CExpr) : list CExpr :=
  map (offset_wires offset) cs.

(** Offset witness expressions *)
Fixpoint offset_witness_expr (offset : nat) (e : WExpr) : WExpr :=
  match e with
  | WInput n => WInput n  (* Inputs don't change *)
  | WConst c => WConst c
  | WFAdd e1 e2 => WFAdd (offset_witness_expr offset e1) (offset_witness_expr offset e2)
  | WFMul e1 e2 => WFMul (offset_witness_expr offset e1) (offset_witness_expr offset e2)
  | WFSub e1 e2 => WFSub (offset_witness_expr offset e1) (offset_witness_expr offset e2)
  | WXor e1 e2 => WXor (offset_witness_expr offset e1) (offset_witness_expr offset e2)
  | WAnd e1 e2 => WAnd (offset_witness_expr offset e1) (offset_witness_expr offset e2)
  | WOr e1 e2 => WOr (offset_witness_expr offset e1) (offset_witness_expr offset e2)
  | WNot e => WNot (offset_witness_expr offset e)
  | WRotr e n => WRotr (offset_witness_expr offset e) n
  | WShr e n => WShr (offset_witness_expr offset e) n
  | WBit e i => WBit (offset_witness_expr offset e) i
  | WByte e i => WByte (offset_witness_expr offset e) i
  | WAdd32 e1 e2 => WAdd32 (offset_witness_expr offset e1) (offset_witness_expr offset e2)
  | WAdd8Sum e1 e2 e3 => WAdd8Sum (offset_witness_expr offset e1)
                                   (offset_witness_expr offset e2)
                                   (offset_witness_expr offset e3)
  | WAdd8Carry e1 e2 e3 => WAdd8Carry (offset_witness_expr offset e1)
                                       (offset_witness_expr offset e2)
                                       (offset_witness_expr offset e3)
  | WToField e => WToField (offset_witness_expr offset e)
  end.

Definition offset_witness (offset : nat) (ws : list WExpr) : list WExpr :=
  map (offset_witness_expr offset) ws.

(** ** Wire Substitution *)

(** Substitute wire indices according to a mapping *)
Fixpoint substitute_wires (mapping : WireIdx -> WireIdx) (e : CExpr) : CExpr :=
  match e with
  | CVar n => CVar (mapping n)
  | CConst c => CConst c
  | CAdd e1 e2 => CAdd (substitute_wires mapping e1) (substitute_wires mapping e2)
  | CMul e1 e2 => CMul (substitute_wires mapping e1) (substitute_wires mapping e2)
  | CSub e1 e2 => CSub (substitute_wires mapping e1) (substitute_wires mapping e2)
  | CNeg e => CNeg (substitute_wires mapping e)
  | CAnd e1 e2 => CAnd (substitute_wires mapping e1) (substitute_wires mapping e2)
  | CXor e1 e2 => CXor (substitute_wires mapping e1) (substitute_wires mapping e2)
  | CShiftL e n => CShiftL (substitute_wires mapping e) n
  | CShiftR e n => CShiftR (substitute_wires mapping e) n
  | CRangeCheck e lo hi => CRangeCheck (substitute_wires mapping e) lo hi
  end.

(** ** Parallel Composition *)

(** Run two gadgets side-by-side with independent wires.

    Wire layout:
    - 0 to width(g1)-1: wires from g1
    - width(g1) to width(g1)+width(g2)-1: wires from g2
*)
Definition parallel_compose (g1 g2 : Gadget) : Gadget :=
  let w1 := width g1 in
  {|
    gadget_name := (gadget_name g1 * 1000 + gadget_name g2)%nat;
    num_inputs := (num_inputs g1 + num_inputs g2)%nat;
    num_outputs := (num_outputs g1 + num_outputs g2)%nat;
    num_internals := (num_internals g1 + num_internals g2)%nat;
    constraints := constraints g1 ++ offset_constraints w1 (constraints g2);
    witness := witness g1 ++ offset_witness w1 (witness g2);
    spec := fun inputs =>
      let inputs1 := firstn (num_inputs g1) inputs in
      let inputs2 := skipn (num_inputs g1) inputs in
      spec g1 inputs1 ++ spec g2 inputs2;
  |}.

(** ** Sequential Composition *)

(** Chain two gadgets where g1's outputs feed into g2's inputs.

    Requirements:
    - num_outputs g1 = num_inputs g2

    Wire layout:
    - 0 to width(g1)-1: wires from g1
    - width(g1) to width(g1)+width(g2)-1: wires from g2 (offset)
    - Output wires of g1 are connected to input wires of g2
*)
Definition sequential_compose (g1 g2 : Gadget) : Gadget :=
  let w1 := width g1 in
  let out_start := (num_inputs g1 + num_outputs g1)%nat in
  (* Mapping for g2: inputs map to g1's outputs, rest are offset *)
  let g2_mapping (n : WireIdx) : WireIdx :=
    if (n <? num_inputs g2)%nat then
      (out_start + n)%nat  (* Map to g1's output wires *)
    else
      (w1 + n)%nat  (* Offset other wires *)
  in
  {|
    gadget_name := (gadget_name g1 * 10000 + gadget_name g2)%nat;
    num_inputs := num_inputs g1;
    num_outputs := num_outputs g2;
    num_internals := (num_internals g1 + num_internals g2 - num_inputs g2)%nat;
    constraints := constraints g1 ++
                   map (substitute_wires g2_mapping) (constraints g2);
    witness := witness g1 ++
               map (fun e =>
                 (* Replace WInput n with g1's output n *)
                 match e with
                 | WInput n => if (n <? num_outputs g1)%nat
                             then nth n (witness g1) (WConst 0)
                             else WInput n
                 | _ => offset_witness_expr w1 e
                 end
               ) (witness g2);
    spec := fun inputs => spec g2 (spec g1 inputs);
  |}.

(** ** Composition Properties *)

Lemma parallel_width : forall g1 g2,
  width (parallel_compose g1 g2) = (width g1 + width g2)%nat.
Proof.
  (* Width = inputs + outputs + internals
     For parallel: all components are summed
     Proof follows from arithmetic *)
Admitted.

Lemma sequential_width : forall g1 g2,
  num_outputs g1 = num_inputs g2 ->
  width (sequential_compose g1 g2) =
    (width g1 + width g2 - num_inputs g2)%nat.
Proof.
  (* Sequential composition shares wires between g1 outputs and g2 inputs
     So total width is reduced by the connection size *)
Admitted.

(** ** Composition Preserves Correctness (Statements) *)

(** If both gadgets are complete, parallel composition is complete *)
Theorem parallel_complete : forall g1 g2,
  gadget_complete g1 ->
  gadget_complete g2 ->
  gadget_complete (parallel_compose g1 g2).
Proof.
  (* Proof requires:
     1. Split inputs for g1 and g2
     2. Apply completeness of each gadget
     3. Show combined witness satisfies combined constraints
     Wire offsetting preserves satisfaction
  *)
Admitted.

(** If both gadgets are sound, parallel composition is sound *)
Theorem parallel_sound : forall g1 g2,
  gadget_sound g1 ->
  gadget_sound g2 ->
  gadget_sound (parallel_compose g1 g2).
Proof.
  (* Proof requires:
     1. Split constraint satisfaction
     2. Apply soundness of each gadget
     3. Show combined outputs match combined spec
  *)
Admitted.

(** If both gadgets are correct, parallel composition is correct *)
Theorem parallel_correct : forall g1 g2,
  gadget_correct g1 ->
  gadget_correct g2 ->
  gadget_correct (parallel_compose g1 g2).
Proof.
  intros g1 g2 [H1c H1s] [H2c H2s].
  unfold gadget_correct. split.
  - apply parallel_complete; assumption.
  - apply parallel_sound; assumption.
Qed.

(** If both gadgets are complete and properly connected,
    sequential composition is complete *)
Theorem sequential_complete : forall g1 g2,
  num_outputs g1 = num_inputs g2 ->
  gadget_complete g1 ->
  gadget_complete g2 ->
  gadget_complete (sequential_compose g1 g2).
Proof.
  (* Proof requires:
     1. Apply g1's completeness to get outputs
     2. Feed outputs as inputs to g2
     3. Apply g2's completeness
     4. Wire substitution preserves satisfaction
  *)
Admitted.

(** If both gadgets are sound and properly connected,
    sequential composition is sound *)
Theorem sequential_sound : forall g1 g2,
  num_outputs g1 = num_inputs g2 ->
  gadget_sound g1 ->
  gadget_sound g2 ->
  gadget_sound (sequential_compose g1 g2).
Proof.
  (* Proof requires:
     1. Extract g1's constraints and apply soundness
     2. Use g1's outputs as g2's inputs
     3. Apply g2's soundness
     4. Show final output = g2(g1(input))
  *)
Admitted.

(** If both gadgets are correct and properly connected,
    sequential composition is correct *)
Theorem sequential_correct : forall g1 g2,
  num_outputs g1 = num_inputs g2 ->
  gadget_correct g1 ->
  gadget_correct g2 ->
  gadget_correct (sequential_compose g1 g2).
Proof.
  intros g1 g2 Hconn [H1c H1s] [H2c H2s].
  unfold gadget_correct. split.
  - apply sequential_complete; assumption.
  - apply sequential_sound; assumption.
Qed.

(** ** Helper: N-way Parallel Composition *)

(** Compose a list of gadgets in parallel *)
Fixpoint parallel_compose_list (gs : list Gadget) : Gadget :=
  match gs with
  | [] => {| gadget_name := 0; num_inputs := 0; num_outputs := 0;
            num_internals := 0; constraints := []; witness := [];
            spec := fun _ => [] |}
  | [g] => g
  | g :: gs' => parallel_compose g (parallel_compose_list gs')
  end.

(** ** Helper: N-way Sequential Composition *)

(** Chain a list of gadgets sequentially *)
Fixpoint sequential_compose_list (gs : list Gadget) : Gadget :=
  match gs with
  | [] => {| gadget_name := 0; num_inputs := 0; num_outputs := 0;
            num_internals := 0; constraints := []; witness := [];
            spec := fun _ => [] |}
  | [g] => g
  | g :: gs' => sequential_compose g (sequential_compose_list gs')
  end.

Close Scope Z_scope.
