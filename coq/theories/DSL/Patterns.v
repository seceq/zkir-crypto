(** * Common Constraint Patterns *)

Require Import ZArith.
Require Import Lia.
Require Import List.
Import ListNotations.

Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.

Definition bit_check (x : WireIdx) : CExpr :=
  CMul (CVar x) (CSub (CConst f1) (CVar x)).

Definition xor_bit (a b c : WireIdx) : CExpr :=
  CSub (CVar c) (CSub (CAdd (CVar a) (CVar b))
                      (CMul (CMul (CConst f2) (CVar a)) (CVar b))).

Definition and_bit (a b c : WireIdx) : CExpr :=
  CSub (CVar c) (CMul (CVar a) (CVar b)).

Definition or_bit (a b c : WireIdx) : CExpr :=
  CSub (CVar c) (CSub (CAdd (CVar a) (CVar b))
                      (CMul (CVar a) (CVar b))).

Definition pow2_F (i : nat) : F :=
  Z_to_F (Z.pow 2 (Z.of_nat i)).

Definition bit_contrib (bit_idx : WireIdx) (i : nat) : CExpr :=
  CMul (CVar bit_idx) (CConst (pow2_F i)).

Fixpoint reconstruct_aux (bits_start : WireIdx) (n : nat) : CExpr :=
  match n with
  | O => CConst f0
  | S n' => CAdd (bit_contrib (bits_start + n') n')
                 (reconstruct_aux bits_start n')
  end.

Definition reconstruct (value : WireIdx) (bits_start : WireIdx) (n : nat) : CExpr :=
  CSub (CVar value) (reconstruct_aux bits_start n).

Definition range_check (value : WireIdx) (bits_start : WireIdx) (n : nat) : list CExpr :=
  (map bit_check (map (fun i => bits_start + i) (seq O n))) ++
  [reconstruct value bits_start n].
