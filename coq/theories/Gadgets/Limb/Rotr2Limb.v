(** * ROTR for 2-Limb (32-bit) Values

    This gadget performs right rotation on 32-bit values represented as two 16-bit limbs.

    **Strategy:**
    - ROTR16 is free (just swap limbs)
    - ROTR-n for n<16: decompose each limb, recombine with rotation
    - ROTR-n for n>16: use ROTR16 then ROTR-(n-16)

    **For ROTR-n (n < 16):**
    ```
    Input: {lo: 16-bit, hi: 16-bit}

    Decompose:
      lo = q_lo * 2^n + r_lo    (r_lo = low n bits)
      hi = q_hi * 2^n + r_hi    (r_hi = low n bits)

    Recombine (rotate right by n):
      lo' = r_hi * 2^(16-n) + q_lo
      hi' = r_lo * 2^(16-n) + q_hi
    ```

    **Cost (n < 16):**
    - 2 decomposition constraints
    - 4 range checks (may need sub-byte decomposition)
    - 2 reconstruction constraints
    Total: ~6-8 constraints + 4-8 lookups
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

(** Rotate 32-bit value right by n bits *)
Definition rotr32_spec (n : nat) (x : Z) : Z :=
  let x' := x mod 2^32 in
  Z.lor (Z.shiftr x' (Z.of_nat n))
        (Z.land (Z.shiftl x' (32 - Z.of_nat n)) (2^32 - 1)).

Definition rotr2limb_spec (n : nat) (inputs : list Z) : list Z :=
  match inputs with
  | [lo; hi] =>
      let x := lo + hi * 2^16 in
      let result := rotr32_spec n x in
      [result mod 2^16; result / 2^16]
  | _ => []
  end.

(** ** Special Case: ROTR16 (Free Swap) *)

(** ROTR16 just swaps the limbs - no computation needed *)
Definition rotr16_2limb_spec (inputs : list Z) : list Z :=
  match inputs with
  | [lo; hi] => [hi; lo]  (* Swap! *)
  | _ => []
  end.

Definition rotr16_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  [
    CEqual out_lo in_hi;
    CEqual out_hi in_lo
  ].

Definition rotr16_2limb_witness : list WExpr :=
  [
    WInput 0%nat;  (* in_lo *)
    WInput 1%nat;  (* in_hi *)
    WInput 1%nat;  (* out_lo = in_hi *)
    WInput 0%nat   (* out_hi = in_lo *)
  ].

Definition rotr16_2limb_gadget : Gadget := {|
  gadget_name := 210;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 0;
  constraints := rotr16_2limb_constraints;
  witness := rotr16_2limb_witness;
  spec := rotr16_2limb_spec;
|}.

Lemma rotr16_width : width rotr16_2limb_gadget = 4%nat.
Proof. unfold width, rotr16_2limb_gadget. simpl. reflexivity. Qed.

Lemma rotr16_constraints_count : length rotr16_2limb_constraints = 2%nat.
Proof. unfold rotr16_2limb_constraints. simpl. reflexivity. Qed.

(** ** General Case: ROTR-n for small n *)

(** For demonstration, implement ROTR1 as a concrete example *)

(**
  Wire Layout for ROTR1:
  Wire 0: in_lo (input)
  Wire 1: in_hi (input)
  Wire 2: out_lo (output)
  Wire 3: out_hi (output)
  Wire 4: q_lo (internal, in_lo / 2)
  Wire 5: r_lo (internal, in_lo mod 2)
  Wire 6: q_hi (internal, in_hi / 2)
  Wire 7: r_hi (internal, in_hi mod 2)
*)

Definition rotr1_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose in_lo: in_lo = q_lo * 2 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 2))) r_lo);

    (* Decompose in_hi: in_hi = q_hi * 2 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 2))) r_hi);

    (* Reconstruct out_lo: out_lo = r_hi * 2^15 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F (2^15)))) q_lo);

    (* Reconstruct out_hi: out_hi = r_lo * 2^15 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F (2^15)))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 1;     (* 1 bit *)
    CRangeCheck r_hi 0 1;     (* 1 bit *)
    CRangeCheck q_lo 0 32767; (* 15 bits *)
    CRangeCheck q_hi 0 32767  (* 15 bits *)
  ].

Definition rotr1_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 1%nat in
  [
    (* Inputs *)
    in_lo;
    in_hi;

    (* Outputs - extract from rotated 32-bit value *)
    WAnd rotated (WConst 65535);           (* out_lo = rotated & 0xFFFF *)
    WShr rotated 16%nat;                   (* out_hi = rotated >> 16 *)

    (* Internals: decomposition *)
    WShr in_lo 1%nat;                      (* q_lo = in_lo / 2 *)
    WAnd in_lo (WConst 1);                 (* r_lo = in_lo mod 2 *)
    WShr in_hi 1%nat;                      (* q_hi = in_hi / 2 *)
    WAnd in_hi (WConst 1)                  (* r_hi = in_hi mod 2 *)
  ].

Definition rotr1_2limb_gadget : Gadget := {|
  gadget_name := 211;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr1_2limb_constraints;
  witness := rotr1_2limb_witness;
  spec := rotr2limb_spec 1;
|}.

(** ** Additional Rotation Gadgets for SHA-256 *)

(** ROTR3 - used in ROTR19 composition (ROTR19 = ROTR16 + ROTR3) *)

Definition rotr3_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose: lo = q_lo * 8 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 8))) r_lo);

    (* Decompose: hi = q_hi * 8 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 8))) r_hi);

    (* Recombine: out_lo = r_hi * 2^13 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F 8192))) q_lo);

    (* Recombine: out_hi = r_lo * 2^13 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F 8192))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 7;      (* 3 bits *)
    CRangeCheck r_hi 0 7;      (* 3 bits *)
    CRangeCheck q_lo 0 8191;   (* 13 bits *)
    CRangeCheck q_hi 0 8191    (* 13 bits *)
  ].

Definition rotr3_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 3%nat in
  [
    in_lo; in_hi;
    WAnd rotated (WConst 65535);
    WShr rotated 16%nat;
    WShr in_lo 3%nat;
    WAnd in_lo (WConst 7);
    WShr in_hi 3%nat;
    WAnd in_hi (WConst 7)
  ].

Definition rotr3_2limb_gadget : Gadget := {|
  gadget_name := 218;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr3_2limb_constraints;
  witness := rotr3_2limb_witness;
  spec := rotr2limb_spec 3;
|}.

(** ROTR2 - used in Σ0 *)

(**
  Wire Layout for ROTR2:
  Wire 0-1: in_lo, in_hi (inputs)
  Wire 2-3: out_lo, out_hi (outputs)
  Wire 4-7: q_lo, r_lo, q_hi, r_hi (internals)
*)

Definition rotr2_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose: lo = q_lo * 4 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 4))) r_lo);

    (* Decompose: hi = q_hi * 4 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 4))) r_hi);

    (* Recombine: out_lo = r_hi * 2^14 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F (2^14)))) q_lo);

    (* Recombine: out_hi = r_lo * 2^14 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F (2^14)))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 3;      (* 2 bits *)
    CRangeCheck r_hi 0 3;      (* 2 bits *)
    CRangeCheck q_lo 0 16383;  (* 14 bits *)
    CRangeCheck q_hi 0 16383   (* 14 bits *)
  ].

Definition rotr2_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 2%nat in
  [
    (* Inputs *)
    in_lo; in_hi;

    (* Outputs *)
    WAnd rotated (WConst 65535);  (* out_lo *)
    WShr rotated 16%nat;          (* out_hi *)

    (* Internals *)
    WShr in_lo 2%nat;             (* q_lo *)
    WAnd in_lo (WConst 3);        (* r_lo *)
    WShr in_hi 2%nat;             (* q_hi *)
    WAnd in_hi (WConst 3)         (* r_hi *)
  ].

Definition rotr2_2limb_gadget : Gadget := {|
  gadget_name := 212;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr2_2limb_constraints;
  witness := rotr2_2limb_witness;
  spec := rotr2limb_spec 2;
|}.

(** ROTR6 - used in Σ1 *)

Definition rotr6_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose: lo = q_lo * 64 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 64))) r_lo);

    (* Decompose: hi = q_hi * 64 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 64))) r_hi);

    (* Recombine: out_lo = r_hi * 2^10 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F 1024))) q_lo);

    (* Recombine: out_hi = r_lo * 2^10 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F 1024))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 63;     (* 6 bits *)
    CRangeCheck r_hi 0 63;     (* 6 bits *)
    CRangeCheck q_lo 0 1023;   (* 10 bits *)
    CRangeCheck q_hi 0 1023    (* 10 bits *)
  ].

Definition rotr6_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 6%nat in
  [
    in_lo; in_hi;
    WAnd rotated (WConst 65535);
    WShr rotated 16%nat;
    WShr in_lo 6%nat;
    WAnd in_lo (WConst 63);
    WShr in_hi 6%nat;
    WAnd in_hi (WConst 63)
  ].

Definition rotr6_2limb_gadget : Gadget := {|
  gadget_name := 213;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr6_2limb_constraints;
  witness := rotr6_2limb_witness;
  spec := rotr2limb_spec 6;
|}.

(** ROTR7 - used in σ0 *)

Definition rotr7_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose: lo = q_lo * 128 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 128))) r_lo);

    (* Decompose: hi = q_hi * 128 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 128))) r_hi);

    (* Recombine: out_lo = r_hi * 2^9 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F 512))) q_lo);

    (* Recombine: out_hi = r_lo * 2^9 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F 512))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 127;    (* 7 bits *)
    CRangeCheck r_hi 0 127;    (* 7 bits *)
    CRangeCheck q_lo 0 511;    (* 9 bits *)
    CRangeCheck q_hi 0 511     (* 9 bits *)
  ].

Definition rotr7_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 7%nat in
  [
    in_lo; in_hi;
    WAnd rotated (WConst 65535);
    WShr rotated 16%nat;
    WShr in_lo 7%nat;
    WAnd in_lo (WConst 127);
    WShr in_hi 7%nat;
    WAnd in_hi (WConst 127)
  ].

Definition rotr7_2limb_gadget : Gadget := {|
  gadget_name := 214;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr7_2limb_constraints;
  witness := rotr7_2limb_witness;
  spec := rotr2limb_spec 7;
|}.

(** ROTR9 - used in Σ1 (via ROTR25 = ROTR16 + ROTR9) *)

Definition rotr9_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose: lo = q_lo * 512 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 512))) r_lo);

    (* Decompose: hi = q_hi * 512 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 512))) r_hi);

    (* Recombine: out_lo = r_hi * 2^7 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F 128))) q_lo);

    (* Recombine: out_hi = r_lo * 2^7 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F 128))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 511;    (* 9 bits *)
    CRangeCheck r_hi 0 511;    (* 9 bits *)
    CRangeCheck q_lo 0 127;    (* 7 bits *)
    CRangeCheck q_hi 0 127     (* 7 bits *)
  ].

Definition rotr9_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 9%nat in
  [
    in_lo; in_hi;
    WAnd rotated (WConst 65535);
    WShr rotated 16%nat;
    WShr in_lo 9%nat;
    WAnd in_lo (WConst 511);
    WShr in_hi 9%nat;
    WAnd in_hi (WConst 511)
  ].

Definition rotr9_2limb_gadget : Gadget := {|
  gadget_name := 215;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr9_2limb_constraints;
  witness := rotr9_2limb_witness;
  spec := rotr2limb_spec 9;
|}.

(** ROTR11 - used in Σ1 *)

Definition rotr11_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose: lo = q_lo * 2048 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 2048))) r_lo);

    (* Decompose: hi = q_hi * 2048 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 2048))) r_hi);

    (* Recombine: out_lo = r_hi * 2^5 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F 32))) q_lo);

    (* Recombine: out_hi = r_lo * 2^5 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F 32))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 2047;   (* 11 bits *)
    CRangeCheck r_hi 0 2047;   (* 11 bits *)
    CRangeCheck q_lo 0 31;     (* 5 bits *)
    CRangeCheck q_hi 0 31      (* 5 bits *)
  ].

Definition rotr11_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 11%nat in
  [
    in_lo; in_hi;
    WAnd rotated (WConst 65535);
    WShr rotated 16%nat;
    WShr in_lo 11%nat;
    WAnd in_lo (WConst 2047);
    WShr in_hi 11%nat;
    WAnd in_hi (WConst 2047)
  ].

Definition rotr11_2limb_gadget : Gadget := {|
  gadget_name := 216;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr11_2limb_constraints;
  witness := rotr11_2limb_witness;
  spec := rotr2limb_spec 11;
|}.

(** ROTR13 - used in Σ0 *)

Definition rotr13_2limb_constraints : list CExpr :=
  let in_lo := CWire 0%nat in
  let in_hi := CWire 1%nat in
  let out_lo := CWire 2%nat in
  let out_hi := CWire 3%nat in
  let q_lo := CWire 4%nat in
  let r_lo := CWire 5%nat in
  let q_hi := CWire 6%nat in
  let r_hi := CWire 7%nat in
  [
    (* Decompose: lo = q_lo * 8192 + r_lo *)
    CEqual in_lo (CAdd (CMul q_lo (CConst (Z_to_F 8192))) r_lo);

    (* Decompose: hi = q_hi * 8192 + r_hi *)
    CEqual in_hi (CAdd (CMul q_hi (CConst (Z_to_F 8192))) r_hi);

    (* Recombine: out_lo = r_hi * 2^3 + q_lo *)
    CEqual out_lo (CAdd (CMul r_hi (CConst (Z_to_F 8))) q_lo);

    (* Recombine: out_hi = r_lo * 2^3 + q_hi *)
    CEqual out_hi (CAdd (CMul r_lo (CConst (Z_to_F 8))) q_hi);

    (* Range checks *)
    CRangeCheck r_lo 0 8191;   (* 13 bits *)
    CRangeCheck r_hi 0 8191;   (* 13 bits *)
    CRangeCheck q_lo 0 7;      (* 3 bits *)
    CRangeCheck q_hi 0 7       (* 3 bits *)
  ].

Definition rotr13_2limb_witness : list WExpr :=
  let in_lo := WInput 0%nat in
  let in_hi := WInput 1%nat in
  let full_word := WAdd32 in_lo (WFMul in_hi (WConst (2^16))) in
  let rotated := WRotr full_word 13%nat in
  [
    in_lo; in_hi;
    WAnd rotated (WConst 65535);
    WShr rotated 16%nat;
    WShr in_lo 13%nat;
    WAnd in_lo (WConst 8191);
    WShr in_hi 13%nat;
    WAnd in_hi (WConst 8191)
  ].

Definition rotr13_2limb_gadget : Gadget := {|
  gadget_name := 217;
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 4;
  constraints := rotr13_2limb_constraints;
  witness := rotr13_2limb_witness;
  spec := rotr2limb_spec 13;
|}.

(** ** Correctness *)

Theorem rotr16_2limb_sound : gadget_sound rotr16_2limb_gadget.
Proof. admit. Admitted.

Theorem rotr16_2limb_complete : gadget_complete rotr16_2limb_gadget.
Proof. admit. Admitted.

Theorem rotr1_2limb_sound : gadget_sound rotr1_2limb_gadget.
Proof. admit. Admitted.

Theorem rotr1_2limb_complete : gadget_complete rotr1_2limb_gadget.
Proof. admit. Admitted.

Close Scope Z_scope.
