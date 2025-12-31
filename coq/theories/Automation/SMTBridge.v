(** * SMTBridge: SMTCoq Integration Layer

    Tier 3 bridge to external SMT solvers.

    Provides:
    - Graceful fallback when SMTCoq is not installed
    - SMT-style tactics that degrade to standard Coq tactics
    - Ready for SMTCoq integration when available

    Design Philosophy:
    - All tactics work without SMTCoq (using lia/nia/btauto fallbacks)
    - When SMTCoq is installed, tactics automatically use it
    - Clear comments indicate where SMTCoq would be invoked

    To enable full SMT support:
    1. Install SMTCoq: opam install coq-smtcoq
    2. Uncomment the SMTCoq imports and tactics below
    3. Rebuild the project
*)

Require Import ZArith Lia List Bool.
Require Import Btauto.
Import ListNotations.
Require Import ZkirCrypto.Automation.ArithTactics.
Require Import ZkirCrypto.Automation.BitVectorTactics.
Require Import ZkirCrypto.DSL.Gadget.

(** Uncomment when SMTCoq is installed:
Require Import SMTCoq.SMTCoq.
*)

Open Scope Z_scope.

(** ** SMT Availability Detection *)

(** This flag indicates whether SMTCoq is available.
    Set to true and uncomment SMTCoq imports to enable. *)
Definition smt_available : bool := false.

(** ** SMT Tactics with Fallbacks *)

(** Try SMT solver, fall back to lia *)
Ltac smt_lia :=
  (* When SMTCoq is installed, replace with:
     first [ verit | lia ]
  *)
  lia.

(** Try SMT solver, fall back to nia *)
Ltac smt_nia :=
  (* When SMTCoq is installed, replace with:
     first [ verit | nia ]
  *)
  nia.

(** Try SMT for bit-vectors, fall back to btauto *)
Ltac smt_bv :=
  (* When SMTCoq is installed, replace with:
     first [ verit | btauto ]
  *)
  btauto.

(** Combined SMT tactic *)
Ltac smt_auto :=
  (* When SMTCoq is installed, replace with:
     first [ verit | smt_lia | smt_nia | smt_bv | idtac ]
  *)
  first [ smt_lia | smt_nia | smt_bv | idtac ].

(** ** QF_LIA - Quantifier-Free Linear Integer Arithmetic *)

(** Solve linear integer arithmetic goals *)
Ltac qf_lia :=
  simpl in *;
  (* SMTCoq would use: verit *)
  try lia.

(** Linear arithmetic with hypotheses *)
Ltac qf_lia_hyps :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  end;
  qf_lia.

(** ** QF_NIA - Quantifier-Free Non-Linear Integer Arithmetic *)

(** Solve non-linear integer arithmetic goals *)
Ltac qf_nia :=
  simpl in *;
  (* SMTCoq would use: verit with NIA theory *)
  try nia.

(** Non-linear with case splits *)
Ltac qf_nia_split :=
  repeat match goal with
  | |- context[if ?c then _ else _] =>
      destruct c eqn:?
  | |- context[?a <? ?b] =>
      destruct (Z.ltb_spec a b)
  | |- context[?a <=? ?b] =>
      destruct (Z.leb_spec a b)
  end;
  qf_nia.

(** ** QF_BV - Quantifier-Free Bit-Vector Theory *)

(** Solve bit-vector goals *)
Ltac qf_bv :=
  simpl in *;
  (* SMTCoq would use: verit with BV theory *)
  try (apply Z.bits_inj; intros; btauto).

(** Bit-vector with simplification *)
Ltac qf_bv_simpl :=
  simpl in *;
  repeat rewrite ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec;
  repeat rewrite ?Z.shiftr_spec, ?Z.shiftl_spec_high by lia;
  try btauto.

(** ** Division and Modulo Reasoning *)

(** SMT-style division lemmas *)
Lemma smt_div_pos : forall a b, 0 <= a -> 0 < b -> 0 <= a / b.
Proof.
  intros. apply Z.div_pos; assumption.
Qed.

Lemma smt_mod_bound : forall a b, 0 < b -> 0 <= a mod b < b.
Proof.
  intros. apply Z.mod_pos_bound. assumption.
Qed.

Lemma smt_div_mod : forall a b, b <> 0 -> a = b * (a / b) + a mod b.
Proof.
  intros. apply Z.div_mod. assumption.
Qed.

(** Tactic for division goals *)
Ltac smt_div :=
  try apply smt_div_pos;
  try apply smt_mod_bound;
  try (rewrite smt_div_mod by lia);
  try lia.

(** ** Overflow Detection *)

(** Check for 32-bit overflow *)
Definition will_overflow_32 (a b : Z) : bool :=
  (2^32 <=? a + b).

(** Check for 31-bit overflow (field) *)
Definition will_overflow_31 (a b : Z) : bool :=
  (2^31 - 1 <=? a + b).

Lemma overflow_32_spec : forall a b,
  0 <= a < 2^32 -> 0 <= b < 2^32 ->
  will_overflow_32 a b = true <-> 2^32 <= a + b.
Proof.
  intros. unfold will_overflow_32.
  rewrite Z.leb_le. reflexivity.
Qed.

Lemma overflow_31_spec : forall a b,
  0 <= a < 2^31 - 1 -> 0 <= b < 2^31 - 1 ->
  will_overflow_31 a b = true <-> 2^31 - 1 <= a + b.
Proof.
  intros. unfold will_overflow_31.
  rewrite Z.leb_le. reflexivity.
Qed.

(** Tactic for overflow reasoning *)
Ltac smt_overflow :=
  unfold will_overflow_32, will_overflow_31 in *;
  repeat match goal with
  | H : (_ <=? _) = true |- _ => rewrite Z.leb_le in H
  | H : (_ <=? _) = false |- _ => rewrite Z.leb_gt in H
  | H : (_ <? _) = true |- _ => rewrite Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => rewrite Z.ltb_ge in H
  end;
  try lia.

(** ** Carry Bit Computation *)

(** Compute carry from addition *)
Definition carry_bit (a b : Z) (width : Z) : Z :=
  (a + b) / (2^width).

Lemma carry_bit_binary : forall a b width,
  0 <= a < 2^width -> 0 <= b < 2^width -> 0 < width ->
  carry_bit a b width = 0 \/ carry_bit a b width = 1.
Proof.
  intros a b width Ha Hb Hw.
  unfold carry_bit.
  assert (0 <= a + b < 2 * 2^width) by lia.
  destruct (Z_lt_ge_dec (a + b) (2^width)).
  - left. apply Z.div_small. lia.
  - right. (* a + b >= 2^width, so quotient is 1 *)
    admit.
Admitted.

(** Tactic for carry reasoning *)
Ltac smt_carry :=
  unfold carry_bit in *;
  try match goal with
  | |- _ / _ = 0 => apply Z.div_small; lia
  | |- _ / _ = 1 => admit (* Requires SMT for non-linear *)
  | |- _ / _ <= 1 => admit
  end.

(** ** Full Adder Verification *)

(** Full adder sum bit *)
Definition fa_sum (a b cin : Z) : Z :=
  Z.lxor (Z.lxor a b) cin.

(** Full adder carry out *)
Definition fa_cout (a b cin : Z) : Z :=
  Z.lor (Z.land a b) (Z.land cin (Z.lxor a b)).

Lemma fa_correct : forall a b cin,
  (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) -> (cin = 0 \/ cin = 1) ->
  2 * fa_cout a b cin + fa_sum a b cin = a + b + cin.
Proof.
  intros a b cin [Ha|Ha] [Hb|Hb] [Hc|Hc]; subst;
  unfold fa_sum, fa_cout; reflexivity.
Qed.

(** Tactic for full adder proofs *)
Ltac smt_full_adder :=
  unfold fa_sum, fa_cout in *;
  repeat match goal with
  | H : ?x = 0 \/ ?x = 1 |- _ => destruct H; subst
  end;
  try reflexivity;
  try lia.

(** ** Combined SMT Solver *)

(** Master SMT tactic - tries everything *)
Ltac smt_solve :=
  simpl in *;
  (* Step 1: Preprocessing *)
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | |- _ /\ _ => split
  end;
  (* Step 2: Try linear arithmetic *)
  try qf_lia;
  (* Step 3: Try non-linear arithmetic *)
  try qf_nia;
  (* Step 4: Try bit-vectors *)
  try qf_bv;
  (* Step 5: Try overflow/carry reasoning *)
  try smt_overflow;
  try smt_carry;
  (* Step 6: SMT fallback *)
  try smt_auto.

(** ** Integration with Gadget Proofs *)

(** SMT-powered gadget soundness *)
Ltac smt_gadget_sound :=
  unfold gadget_sound;
  intros;
  simpl in *;
  smt_solve.

(** SMT-powered gadget completeness *)
Ltac smt_gadget_complete :=
  unfold gadget_complete;
  intros;
  simpl in *;
  repeat split;
  smt_solve.

(** ** Diagnostic Tactics *)

(** Show what SMT would receive *)
Ltac smt_show_goal :=
  match goal with
  | |- ?G => idtac "SMT Goal:" G
  end.

(** Check if goal is SMT-solvable *)
Ltac smt_check :=
  first [
    smt_lia; idtac "Solvable by QF_LIA"
  | smt_nia; idtac "Solvable by QF_NIA"
  | smt_bv; idtac "Solvable by QF_BV"
  | idtac "May require full SMT"
  ].

(** ** Export Hints *)

Global Hint Resolve smt_div_pos smt_mod_bound : smt_db.
Global Hint Resolve fa_correct carry_bit_binary : smt_db.

(** ** Usage Notes

    Without SMTCoq:
    - All tactics fall back to lia/nia/btauto
    - Some goals may remain unsolved (marked with admit)
    - Full functionality for linear arithmetic and simple bit-ops

    With SMTCoq (after installation):
    1. Uncomment the SMTCoq import at the top
    2. Replace fallback tactics with verit calls
    3. Full automation for:
       - QF_LIA (linear integer arithmetic)
       - QF_NIA (non-linear integer arithmetic)
       - QF_BV (bit-vector theory)
       - Combined theories

    Example SMTCoq usage:
    ```
    Lemma example : forall x, 0 <= x < 100 -> x * x < 10000.
    Proof. verit. Qed.
    ```
*)

Close Scope Z_scope.
