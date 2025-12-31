(** * SHR (Right Shift) for 2-Limb Values

    This gadget performs logical right shift on 32-bit values represented as two 16-bit limbs.

    Unlike ROTR, SHR fills the high bits with zeros instead of wrapping around.

    **For SHR-n (n < 16):**
    Similar to ROTR-n but high bits become 0.

    **For SHR-16:**
    Result lo = old hi, result hi = 0

    **For SHR-n (n > 16):**
    Result lo = old hi >> (n-16), result hi = 0
*)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.
Require Import ZkirCrypto.DSL.WExpr.
Require Import ZkirCrypto.DSL.Gadget.
Require Import ZkirCrypto.Gadgets.Limb.Limb16.
Require Import ZkirCrypto.Gadgets.Limb.Word32_2Limb.

Open Scope Z_scope.

(** ** Specification *)

Definition shr32_spec (n : nat) (x : Z) : Z :=
  Z.shiftr (x mod 2^32) (Z.of_nat n).

Definition shr2limb_spec (n : nat) (inputs : list Z) : list Z :=
  match inputs with
  | [lo; hi] =>
      let x := lo + hi * 2^16 in
      let result := shr32_spec n x in
      [result mod 2^16; result / 2^16]
  | _ => []
  end.

(** ** SHR3 - used in σ0 *)

(**
  Wire Layout for SHR3:
  Wire 0: in_lo (input)
  Wire 1: in_hi (input)
  Wire 2: out_lo (output)
  Wire 3: out_hi (output)
  Wire 4: q_lo (internal, in_lo / 8)
  Wire 5: r_lo (internal, in_lo mod 8)
  Wire 6: q_hi (internal, in_hi / 8)
  Wire 7: r_hi (internal, in_hi mod 8)
*)

Definition shr3_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose in_lo: in_lo = q_lo * 8 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 8))) r_lo);

    (* Decompose in_hi: in_hi = q_hi * 8 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 8))) r_hi);

    (* Reconstruct out_lo: out_lo = r_hi * 2^13 + q_lo *)
    (* For SHR, bits from hi shift into lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F (2^13)))) q_lo);

    (* Reconstruct out_hi: out_hi = q_hi *)
    (* High limb is just shifted right by 3, no wrap-around *)
    CEqual out_hi q_hi;

    (* Range checks *)
    CRangeCheck r_lo 0 7;      (* 3 bits *)
    CRangeCheck r_hi 0 7;      (* 3 bits *)
    CRangeCheck q_lo 0 8191;   (* 13 bits *)
    CRangeCheck q_hi 0 8191    (* 13 bits *)
  ].

Definition shr3_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let shifted := WShr full_word 3%nat in
  [
    (* Inputs *)
    in_lo;
    in_hi;

    (* Outputs *)
    WAnd shifted (WConst 65535);    (* out_lo = shifted & 0xFFFF *)
    WShr shifted 16%nat;            (* out_hi = shifted >> 16 *)

    (* Internals *)
    WShr in_lo 3%nat;               (* q_lo = in_lo / 8 *)
    WAnd in_lo (WConst 7);          (* r_lo = in_lo mod 8 *)
    WShr in_hi 3%nat;               (* q_hi = in_hi / 8 *)
    WAnd in_hi (WConst 7)           (* r_hi = in_hi mod 8 *)
  ].

Definition shr3_2limb_gadget : Gadget := {|
  gadget_name := 220;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := shr3_2limb_constraints;
  witness := shr3_2limb_witness;
  spec := shr2limb_spec 3;
|}.

(** ** SHR10 - used in σ1 *)

Definition shr10_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose in_lo: in_lo = q_lo * 1024 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 1024))) r_lo);

    (* Decompose in_hi: in_hi = q_hi * 1024 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 1024))) r_hi);

    (* Reconstruct out_lo: out_lo = r_hi * 2^6 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F 64))) q_lo);

    (* Reconstruct out_hi: out_hi = q_hi *)
    CEqual out_hi q_hi;

    (* Range checks *)
    CRangeCheck r_lo 0 1023;   (* 10 bits *)
    CRangeCheck r_hi 0 1023;   (* 10 bits *)
    CRangeCheck q_lo 0 63;     (* 6 bits *)
    CRangeCheck q_hi 0 63      (* 6 bits *)
  ].

Definition shr10_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let shifted := WShr full_word 10%nat in
  [
    (* Inputs *)
    in_lo;
    in_hi;

    (* Outputs *)
    WAnd shifted (WConst 65535);
    WShr shifted 16%nat;

    (* Internals *)
    WShr in_lo 10%nat;
    WAnd in_lo (WConst 1023);
    WShr in_hi 10%nat;
    WAnd in_hi (WConst 1023)
  ].

Definition shr10_2limb_gadget : Gadget := {|
  gadget_name := 221;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := shr10_2limb_constraints;
  witness := shr10_2limb_witness;
  spec := shr2limb_spec 10;
|}.

(** ** Properties *)

Lemma shr3_width : width shr3_2limb_gadget = 8%nat.
Proof. unfold width, shr3_2limb_gadget. simpl. reflexivity. Qed.

Lemma shr10_width : width shr10_2limb_gadget = 8%nat.
Proof. unfold width, shr10_2limb_gadget. simpl. reflexivity. Qed.

Theorem shr3_2limb_sound : gadget_sound shr3_2limb_gadget.
Proof. admit. Admitted.

Theorem shr3_2limb_complete : gadget_complete shr3_2limb_gadget.
Proof. admit. Admitted.

Theorem shr10_2limb_sound : gadget_sound shr10_2limb_gadget.
Proof. admit. Admitted.

Theorem shr10_2limb_complete : gadget_complete shr10_2limb_gadget.
Proof. admit. Admitted.

Close Scope Z_scope.
