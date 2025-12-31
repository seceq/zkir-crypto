(** * Normalization Gadget for 2-Limb Representation

    This gadget performs carry extraction and normalization for accumulated
    sums in the 2-limb representation.

    **Purpose:**
    After accumulating N additions in the lo/hi limbs (which may exceed 16 bits),
    extract the carry and normalize back to 16-bit limbs.

    **Input:**
    - sum_lo: accumulated low limb (may be > 16 bits)
    - sum_hi: accumulated high limb (may be > 16 bits)
    - max_adds: maximum number of additions (for carry range check)

    **Output:**
    - result_lo: normalized low limb (16 bits)
    - result_hi: normalized high limb (16 bits)

    **Algorithm:**
    1. Extract carry from sum_lo: sum_lo = result_lo + carry * 2^16
    2. Add carry to sum_hi: sum_hi_with_carry = sum_hi + carry
    3. Extract overflow from sum_hi: sum_hi_with_carry = result_hi + overflow * 2^16
    4. Range check all values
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

(** Normalize a pair of accumulated limbs with given max additions *)
Definition normalize_2limb_spec (max_adds : nat) (inputs : list Z) : list Z :=
  match inputs with
  | [sum_lo; sum_hi] =>
      let carry := sum_lo / 2^16 in
      let result_lo := sum_lo mod 2^16 in
      let sum_hi_with_carry := sum_hi + carry in
      let overflow := sum_hi_with_carry / 2^16 in
      let result_hi := sum_hi_with_carry mod 2^16 in
      [result_lo; result_hi]
  | _ => []
  end.

(** ** Wire Layout *)

(**
  Wire 0: sum_lo (input)
  Wire 1: sum_hi (input)
  Wire 2: result_lo (output)
  Wire 3: result_hi (output)
  Wire 4: carry (internal)
  Wire 5: sum_hi_with_carry (internal)
  Wire 6: overflow (internal)
  Wire 7: result_lo_byte0 (internal, for range check)
  Wire 8: result_lo_byte1 (internal, for range check)
  Wire 9: result_hi_byte0 (internal, for range check)
  Wire 10: result_hi_byte1 (internal, for range check)
*)

(** ** Constraints *)

Definition normalize_2limb_constraints (max_adds : nat) : list CExpr :=
  let sum_lo := CWire 0%nat in
  let sum_hi := CWire 1%nat in
  let result_lo := CWire 2%nat in
  let result_hi := CWire 3%nat in
  let carry := CWire 4%nat in
  let sum_hi_with_carry := CWire 5%nat in
  let overflow := CWire 6%nat in
  let result_lo_byte0 := CWire 7%nat in
  let result_lo_byte1 := CWire 8%nat in
  let result_hi_byte0 := CWire 9%nat in
  let result_hi_byte1 := CWire 10%nat in
  [
    (* Extract carry from sum_lo: sum_lo = result_lo + carry * 2^16 *)
    CEqual sum_lo (CAdd result_lo (CMul carry (CConst (Z_to_F (2^16)))));

    (* Add carry to sum_hi *)
    CEqual sum_hi_with_carry (CAdd sum_hi carry);

    (* Extract overflow from sum_hi_with_carry: sum_hi_with_carry = result_hi + overflow * 2^16 *)
    CEqual sum_hi_with_carry (CAdd result_hi (CMul overflow (CConst (Z_to_F (2^16)))));

    (* Decompose result_lo into bytes for range check *)
    CEqual result_lo (CAdd result_lo_byte0 (CMul result_lo_byte1 (CConst (Z_to_F 256))));

    (* Decompose result_hi into bytes for range check *)
    CEqual result_hi (CAdd result_hi_byte0 (CMul result_hi_byte1 (CConst (Z_to_F 256))));

    (* Range checks on bytes *)
    CRangeCheck result_lo_byte0 0 255;
    CRangeCheck result_lo_byte1 0 255;
    CRangeCheck result_hi_byte0 0 255;
    CRangeCheck result_hi_byte1 0 255;

    (* Range check on carry (0 to max_adds-1) *)
    CRangeCheck carry 0 (Z.of_nat max_adds - 1)
  ].

(** ** Witness Computation *)

(** For now, witness computation is simplified - will need custom WExpr constructors *)
Definition normalize_2limb_witness : list WExpr :=
  [
    (* Wire 0-1: inputs *)
    WInput 0%nat;
    WInput 1%nat;

    (* Wire 2: result_lo = sum_lo & 0xFFFF *)
    WAnd (WInput 0%nat) (WConst 65535);

    (* Wire 3: result_hi - computed via byte operations *)
    WAnd (WFAdd (WInput 1%nat) (WShr (WInput 0%nat) 16%nat)) (WConst 65535);

    (* Wire 4: carry = sum_lo >> 16 *)
    WShr (WInput 0%nat) 16%nat;

    (* Wire 5: sum_hi_with_carry *)
    WFAdd (WInput 1%nat) (WShr (WInput 0%nat) 16%nat);

    (* Wire 6: overflow = sum_hi_with_carry >> 16 *)
    WShr (WFAdd (WInput 1%nat) (WShr (WInput 0%nat) 16%nat)) 16%nat;

    (* Wire 7-10: byte decompositions *)
    WByte (WAnd (WInput 0%nat) (WConst 65535)) 0%nat;
    WByte (WAnd (WInput 0%nat) (WConst 65535)) 1%nat;
    WByte (WAnd (WFAdd (WInput 1%nat) (WShr (WInput 0%nat) 16%nat)) (WConst 65535)) 0%nat;
    WByte (WAnd (WFAdd (WInput 1%nat) (WShr (WInput 0%nat) 16%nat)) (WConst 65535)) 1%nat
  ].

(** ** Gadget Definition *)

Definition normalize_2limb_gadget (max_adds : nat) : Gadget := {|
  gadget_name := 200;  (* Unique ID for normalization *)
  num_inputs := 2;
  num_outputs := 2;
  num_internals := 7;
  constraints := normalize_2limb_constraints max_adds;
  witness := normalize_2limb_witness;
  spec := normalize_2limb_spec max_adds;
|}.

(** ** Properties *)

Lemma normalize_2limb_width : forall max_adds,
  width (normalize_2limb_gadget max_adds) = 11%nat.
Proof.
  intros. unfold width, normalize_2limb_gadget. simpl. reflexivity.
Qed.

Lemma normalize_2limb_constraints_count : forall max_adds,
  length (normalize_2limb_constraints max_adds) = 10%nat.
Proof.
  intros. unfold normalize_2limb_constraints. simpl. reflexivity.
Qed.

(** ** Correctness (admitted for now) *)

Theorem normalize_2limb_sound : forall (max_adds : nat),
  (max_adds > 0)%nat ->
  gadget_sound (normalize_2limb_gadget max_adds).
Proof.
  admit.
Admitted.

Theorem normalize_2limb_complete : forall (max_adds : nat),
  (max_adds > 0)%nat ->
  gadget_complete (normalize_2limb_gadget max_adds).
Proof.
  admit.
Admitted.

Theorem normalize_2limb_correct : forall (max_adds : nat),
  (max_adds > 0)%nat ->
  gadget_correct (normalize_2limb_gadget max_adds).
Proof.
  intros.
  unfold gadget_correct.
  split.
  - apply normalize_2limb_complete. auto.
  - apply normalize_2limb_sound. auto.
Qed.

(** ** Common Instantiations *)

(** Normalize after 5 additions (T1 computation in SHA-256) *)
Definition normalize_5adds := normalize_2limb_gadget 5.

(** Normalize after 2 additions (T2 computation in SHA-256) *)
Definition normalize_2adds := normalize_2limb_gadget 2.

(** Normalize after 7 additions (maximum in SHA-256 round) *)
Definition normalize_7adds := normalize_2limb_gadget 7.

Close Scope Z_scope.
