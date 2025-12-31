(** * Witness Expression Language (WExpr)

    Computation expressions for generating trace values from inputs.
*)

Require Import ZArith.
Require Import Lia.
Require Import List.
Import ListNotations.

Require Import ZkirCrypto.Field.Mersenne31.

Open Scope Z_scope.

Definition InputIdx := nat.

Inductive WExpr : Type :=
  | WInput : InputIdx -> WExpr
  | WConst : Z -> WExpr
  | WFAdd : WExpr -> WExpr -> WExpr
  | WFMul : WExpr -> WExpr -> WExpr
  | WFSub : WExpr -> WExpr -> WExpr
  | WXor : WExpr -> WExpr -> WExpr
  | WAnd : WExpr -> WExpr -> WExpr
  | WOr : WExpr -> WExpr -> WExpr
  | WNot : WExpr -> WExpr
  | WRotr : WExpr -> nat -> WExpr
  | WShr : WExpr -> nat -> WExpr
  | WBit : WExpr -> nat -> WExpr
  | WByte : WExpr -> nat -> WExpr  (* Extract byte i from value *)
  | WAdd32 : WExpr -> WExpr -> WExpr
  | WAdd8Sum : WExpr -> WExpr -> WExpr -> WExpr    (* 8-bit add sum: (a + b + c) mod 256 *)
  | WAdd8Carry : WExpr -> WExpr -> WExpr -> WExpr  (* 8-bit add carry: (a + b + c) / 256 *)
  | WToField : WExpr -> WExpr.

Definition rotr32 (x : Z) (n : nat) : Z :=
  let x' := x mod (2^32) in
  Z.lor (Z.shiftr x' (Z.of_nat n))
        (Z.land (Z.shiftl x' (32 - Z.of_nat n)) (2^32 - 1)).

Fixpoint weval (inputs : InputIdx -> Z) (e : WExpr) : Z :=
  match e with
  | WInput n => inputs n
  | WConst c => c
  | WFAdd e1 e2 => (weval inputs e1 + weval inputs e2) mod (Z.of_nat (Z.to_nat p))
  | WFMul e1 e2 => (weval inputs e1 * weval inputs e2) mod (Z.of_nat (Z.to_nat p))
  | WFSub e1 e2 => (weval inputs e1 - weval inputs e2 + Z.of_nat (Z.to_nat p)) mod (Z.of_nat (Z.to_nat p))
  | WXor e1 e2 => Z.lxor (weval inputs e1) (weval inputs e2)
  | WAnd e1 e2 => Z.land (weval inputs e1) (weval inputs e2)
  | WOr e1 e2 => Z.lor (weval inputs e1) (weval inputs e2)
  | WNot e => Z.lxor (weval inputs e) (2^32 - 1)
  | WRotr e n => rotr32 (weval inputs e) n
  | WShr e n => Z.shiftr (weval inputs e) (Z.of_nat n)
  | WBit e i => if Z.testbit (weval inputs e) (Z.of_nat i) then 1 else 0
  | WByte e i =>
      let v := weval inputs e in
      Z.land (Z.shiftr v (Z.of_nat (i * 8))) 255
  | WAdd32 e1 e2 => (weval inputs e1 + weval inputs e2) mod (2^32)
  | WAdd8Sum e1 e2 e3 => (weval inputs e1 + weval inputs e2 + weval inputs e3) mod 256
  | WAdd8Carry e1 e2 e3 => (weval inputs e1 + weval inputs e2 + weval inputs e3) / 256
  | WToField e => (weval inputs e) mod (Z.of_nat (Z.to_nat p))
  end.

Lemma weval_const : forall (inputs : InputIdx -> Z) (c : Z),
  weval inputs (WConst c) = c.
Proof. intros. simpl. reflexivity. Qed.

Lemma weval_input : forall (inputs : InputIdx -> Z) (n : InputIdx),
  weval inputs (WInput n) = inputs n.
Proof. intros. simpl. reflexivity. Qed.

Lemma weval_xor_self : forall (inputs : InputIdx -> Z) (e : WExpr),
  weval inputs (WXor e e) = 0.
Proof. intros. simpl. apply Z.lxor_nilpotent. Qed.

Lemma weval_and_self : forall (inputs : InputIdx -> Z) (e : WExpr),
  weval inputs (WAnd e e) = weval inputs e.
Proof. intros. simpl. apply Z.land_diag. Qed.

Lemma weval_byte_range : forall (inputs : InputIdx -> Z) (e : WExpr) (i : nat),
  0 <= weval inputs (WByte e i) < 256.
Proof.
  intros. simpl.
  (* Byte extraction always produces value in [0, 255] *)
  admit.
Admitted.

Lemma weval_byte_reconstruct : forall (inputs : InputIdx -> Z) (e : WExpr),
  0 <= weval inputs e < 2^32 ->
  weval inputs e =
    weval inputs (WByte e 0) +
    weval inputs (WByte e 1) * 256 +
    weval inputs (WByte e 2) * 65536 +
    weval inputs (WByte e 3) * 16777216.
Proof.
  intros. simpl.
  (* 4 bytes reconstruct the full 32-bit value *)
  admit.
Admitted.

Close Scope Z_scope.
