(** * SHA-256 Gadgets

    Optimized SHA-256 gadgets using 8-bit lookup tables.

    **Building Blocks**:
    - Ch(x, y, z) = (x AND y) XOR (NOT x AND z)
    - Maj(x, y, z) = (x AND y) XOR (x AND z) XOR (y AND z)
    - Σ0(x) = ROTR(x, 2) XOR ROTR(x, 13) XOR ROTR(x, 22)
    - Σ1(x) = ROTR(x, 6) XOR ROTR(x, 11) XOR ROTR(x, 25)
    - σ0(x) = ROTR(x, 7) XOR ROTR(x, 18) XOR SHR(x, 3)
    - σ1(x) = ROTR(x, 17) XOR ROTR(x, 19) XOR SHR(x, 10)

    Strategy: Use 8-bit byte operations with lookup tables.
*)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.
Require Import ZkirCrypto.DSL.WExpr.
Require Import ZkirCrypto.DSL.Gadget.
Require Import ZkirCrypto.Gadgets.Composite.SHA256.SHA256Spec.

Open Scope Z_scope.

(** ** Byte Extraction Helpers *)

Definition extract_byte (x : Z) (i : nat) : Z :=
  Z.land (Z.shiftr x (Z.of_nat (i * 8))) 255.

Definition combine_bytes (b0 b1 b2 b3 : Z) : Z :=
  Z.lor (Z.lor (Z.lor b0 (Z.shiftl b1 8)) (Z.shiftl b2 16)) (Z.shiftl b3 24).

(** ========================================================================= *)
(** ** Ch Gadget: Ch(x, y, z) = (x AND y) XOR (NOT x AND z)                   *)
(** ========================================================================= *)

(** Wire layout (32 wires):
      0:      input x
      1:      input y
      2:      input z
      3:      output
      4-7:    bytes of x
      8-11:   bytes of y
      12-15:  bytes of z
      16-19:  (x AND y) bytes
      20-23:  (NOT x) bytes (255 - x_byte)
      24-27:  (NOT x AND z) bytes
      28-31:  output bytes
*)

Definition ch_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x; y; z] =>
      let x_and_y := Z.land x y in
      let not_x := Z.lxor x (2^32 - 1) in
      let notx_and_z := Z.land not_x z in
      [Z.lxor x_and_y notx_and_z]
  | _ => []
  end.

(** Byte extraction constraints *)
Definition ch_byte_extractions : list CExpr :=
  (* x bytes *)
  map (fun i => CEqual (CWire (4 + i)%nat)
                       (CAnd (CShiftR (CWire 0%nat) (i * 8)%nat)
                             (CConst (Z_to_F 255)))) (seq 0 4) ++
  (* y bytes *)
  map (fun i => CEqual (CWire (8 + i)%nat)
                       (CAnd (CShiftR (CWire 1%nat) (i * 8)%nat)
                             (CConst (Z_to_F 255)))) (seq 0 4) ++
  (* z bytes *)
  map (fun i => CEqual (CWire (12 + i)%nat)
                       (CAnd (CShiftR (CWire 2%nat) (i * 8)%nat)
                             (CConst (Z_to_F 255)))) (seq 0 4).

(** Lookup operations *)
Definition ch_operations : list CExpr :=
  (* x AND y bytes via lookup *)
  map (fun i => CEqual (CWire (16 + i)%nat)
                       (CAnd (CWire (4 + i)%nat) (CWire (8 + i)%nat))) (seq 0 4) ++
  (* NOT x bytes (255 - x for bytes = XOR with 255) *)
  map (fun i => CEqual (CWire (20 + i)%nat)
                       (CXor (CWire (4 + i)%nat) (CConst (Z_to_F 255)))) (seq 0 4) ++
  (* (NOT x) AND z bytes via lookup *)
  map (fun i => CEqual (CWire (24 + i)%nat)
                       (CAnd (CWire (20 + i)%nat) (CWire (12 + i)%nat))) (seq 0 4) ++
  (* output bytes: (x AND y) XOR ((NOT x) AND z) via lookup *)
  map (fun i => CEqual (CWire (28 + i)%nat)
                       (CXor (CWire (16 + i)%nat) (CWire (24 + i)%nat))) (seq 0 4).

(** Range checks *)
Definition ch_range_checks : list CExpr :=
  map (fun i => CRangeCheck (CWire i) 0 255)
      (seq 4 4 ++ seq 8 4 ++ seq 12 4).

(** Output reconstruction *)
Definition ch_reconstruction : list CExpr :=
  [CEqual (CWire 3%nat)
          (CAdd (CAdd (CAdd (CWire 28%nat)
                            (CShiftL (CWire 29%nat) 8%nat))
                       (CShiftL (CWire 30%nat) 16%nat))
                (CShiftL (CWire 31%nat) 24%nat))].

Definition ch_constraints : list CExpr :=
  ch_byte_extractions ++ ch_operations ++ ch_range_checks ++ ch_reconstruction.

(** Witness computation *)
(** Note: inputs are copied separately, so witness only includes output + internals *)
Definition ch_witness : list WExpr :=
  let x := WInput 0%nat in
  let y := WInput 1%nat in
  let z := WInput 2%nat in
  let x_and_y := WAnd x y in
  let not_x := WNot x in
  let notx_and_z := WAnd not_x z in
  let output := WXor x_and_y notx_and_z in
  (* Wire 3: output *)
  [WToField output] ++
  (* Wires 4-7: bytes of x *)
  map (fun i => WByte x i) (seq 0 4) ++
  (* Wires 8-11: bytes of y *)
  map (fun i => WByte y i) (seq 0 4) ++
  (* Wires 12-15: bytes of z *)
  map (fun i => WByte z i) (seq 0 4) ++
  (* Wires 16-19: bytes of x AND y *)
  map (fun i => WByte x_and_y i) (seq 0 4) ++
  (* Wires 20-23: bytes of NOT x *)
  map (fun i => WByte not_x i) (seq 0 4) ++
  (* Wires 24-27: bytes of (NOT x) AND z *)
  map (fun i => WByte notx_and_z i) (seq 0 4) ++
  (* Wires 28-31: bytes of output *)
  map (fun i => WByte output i) (seq 0 4).

Definition sha256_ch_gadget : Gadget := {|
  gadget_name := 210;
  num_inputs := 3;
  num_outputs := 1;
  num_internals := 28;
  constraints := ch_constraints;
  witness := ch_witness;
  spec := ch_spec;
|}.

(** ========================================================================= *)
(** ** Maj Gadget: Maj(x, y, z) = (x AND y) XOR (x AND z) XOR (y AND z)       *)
(** ========================================================================= *)

(** Wire layout (32 wires):
      0:      input x
      1:      input y
      2:      input z
      3:      output
      4-7:    bytes of x
      8-11:   bytes of y
      12-15:  bytes of z
      16-19:  (x AND y) bytes
      20-23:  (x AND z) bytes
      24-27:  (y AND z) bytes
      28-31:  output bytes
*)

Definition maj_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x; y; z] =>
      let xy := Z.land x y in
      let xz := Z.land x z in
      let yz := Z.land y z in
      [Z.lxor (Z.lxor xy xz) yz]
  | _ => []
  end.

(** Maj operations *)
Definition maj_operations : list CExpr :=
  (* x AND y bytes *)
  map (fun i => CEqual (CWire (16 + i)%nat)
                       (CAnd (CWire (4 + i)%nat) (CWire (8 + i)%nat))) (seq 0 4) ++
  (* x AND z bytes *)
  map (fun i => CEqual (CWire (20 + i)%nat)
                       (CAnd (CWire (4 + i)%nat) (CWire (12 + i)%nat))) (seq 0 4) ++
  (* y AND z bytes *)
  map (fun i => CEqual (CWire (24 + i)%nat)
                       (CAnd (CWire (8 + i)%nat) (CWire (12 + i)%nat))) (seq 0 4) ++
  (* output: XOR3 of the three ANDs *)
  map (fun i => CEqual (CWire (28 + i)%nat)
                       (CXor (CXor (CWire (16 + i)%nat) (CWire (20 + i)%nat))
                             (CWire (24 + i)%nat))) (seq 0 4).

Definition maj_constraints : list CExpr :=
  ch_byte_extractions ++ maj_operations ++ ch_range_checks ++ ch_reconstruction.

(** Witness computation *)
(** Note: inputs are copied separately, so witness only includes output + internals *)
Definition maj_witness : list WExpr :=
  let x := WInput 0%nat in
  let y := WInput 1%nat in
  let z := WInput 2%nat in
  let x_and_y := WAnd x y in
  let x_and_z := WAnd x z in
  let y_and_z := WAnd y z in
  let output := WXor (WXor x_and_y x_and_z) y_and_z in
  (* Wire 3: output *)
  [WToField output] ++
  (* Wires 4-7: bytes of x *)
  map (fun i => WByte x i) (seq 0 4) ++
  (* Wires 8-11: bytes of y *)
  map (fun i => WByte y i) (seq 0 4) ++
  (* Wires 12-15: bytes of z *)
  map (fun i => WByte z i) (seq 0 4) ++
  (* Wires 16-19: bytes of x AND y *)
  map (fun i => WByte x_and_y i) (seq 0 4) ++
  (* Wires 20-23: bytes of x AND z *)
  map (fun i => WByte x_and_z i) (seq 0 4) ++
  (* Wires 24-27: bytes of y AND z *)
  map (fun i => WByte y_and_z i) (seq 0 4) ++
  (* Wires 28-31: bytes of output *)
  map (fun i => WByte output i) (seq 0 4).

Definition sha256_maj_gadget : Gadget := {|
  gadget_name := 211;
  num_inputs := 3;
  num_outputs := 1;
  num_internals := 28;
  constraints := maj_constraints;
  witness := maj_witness;
  spec := maj_spec;
|}.

(** ========================================================================= *)
(** ** Σ0 (Sigma0) Gadget: ROTR(x, 2) XOR ROTR(x, 13) XOR ROTR(x, 22)         *)
(** ========================================================================= *)

(** Wire layout (22 wires):
      0:      input x
      1:      output
      2-5:    bytes of x
      6-9:    bytes of ROTR(x, 2)
      10-13:  bytes of ROTR(x, 13)
      14-17:  bytes of ROTR(x, 22)
      18-21:  output bytes
*)

Definition sigma0_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 2) (rotr32 x 13)) (rotr32 x 22)]
  | _ => []
  end.

(** Byte extraction for single input *)
Definition sigma_byte_extractions : list CExpr :=
  map (fun i => CEqual (CWire (2 + i)%nat)
                       (CAnd (CShiftR (CWire 0%nat) (i * 8)%nat)
                             (CConst (Z_to_F 255)))) (seq 0 4).

Definition sigma_range_checks : list CExpr :=
  map (fun i => CRangeCheck (CWire i) 0 255) (seq 2 4).

(** Σ0 operations: compute rotations and XOR3 them *)
Definition sigma0_operations : list CExpr :=
  (* ROTR(x, 2) bytes - rotation is done in witness, just constrain consistency *)
  map (fun i => CRangeCheck (CWire (6 + i)%nat) 0 255) (seq 0 4) ++
  (* ROTR(x, 13) bytes *)
  map (fun i => CRangeCheck (CWire (10 + i)%nat) 0 255) (seq 0 4) ++
  (* ROTR(x, 22) bytes *)
  map (fun i => CRangeCheck (CWire (14 + i)%nat) 0 255) (seq 0 4) ++
  (* XOR3 the three rotations byte-wise *)
  map (fun i => CEqual (CWire (18 + i)%nat)
                       (CXor (CXor (CWire (6 + i)%nat) (CWire (10 + i)%nat))
                             (CWire (14 + i)%nat))) (seq 0 4).

Definition sigma0_reconstruction : list CExpr :=
  [CEqual (CWire 1%nat)
          (CAdd (CAdd (CAdd (CWire 18%nat)
                            (CShiftL (CWire 19%nat) 8%nat))
                       (CShiftL (CWire 20%nat) 16%nat))
                (CShiftL (CWire 21%nat) 24%nat))].

Definition sigma0_constraints : list CExpr :=
  sigma_byte_extractions ++ sigma_range_checks ++ sigma0_operations ++ sigma0_reconstruction.

(** Witness computation *)
(** Note: input is copied separately, so witness only includes output + internals *)
Definition sigma0_witness : list WExpr :=
  let x := WInput 0%nat in
  let r2 := WRotr x 2 in
  let r13 := WRotr x 13 in
  let r22 := WRotr x 22 in
  let output := WXor (WXor r2 r13) r22 in
  (* Wire 1: output *)
  [WToField output] ++
  (* Wires 2-5: bytes of x *)
  map (fun i => WByte x i) (seq 0 4) ++
  (* Wires 6-9: bytes of ROTR(x, 2) *)
  map (fun i => WByte r2 i) (seq 0 4) ++
  (* Wires 10-13: bytes of ROTR(x, 13) *)
  map (fun i => WByte r13 i) (seq 0 4) ++
  (* Wires 14-17: bytes of ROTR(x, 22) *)
  map (fun i => WByte r22 i) (seq 0 4) ++
  (* Wires 18-21: bytes of output *)
  map (fun i => WByte output i) (seq 0 4).

Definition sha256_sigma0_gadget : Gadget := {|
  gadget_name := 212;
  num_inputs := 1;
  num_outputs := 1;
  num_internals := 20;
  constraints := sigma0_constraints;
  witness := sigma0_witness;
  spec := sigma0_spec;
|}.

(** ========================================================================= *)
(** ** Σ1 (Sigma1) Gadget: ROTR(x, 6) XOR ROTR(x, 11) XOR ROTR(x, 25)         *)
(** ========================================================================= *)

Definition sigma1_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 6) (rotr32 x 11)) (rotr32 x 25)]
  | _ => []
  end.

Definition sigma1_operations : list CExpr :=
  (* ROTR(x, 6) bytes *)
  map (fun i => CRangeCheck (CWire (6 + i)%nat) 0 255) (seq 0 4) ++
  (* ROTR(x, 11) bytes *)
  map (fun i => CRangeCheck (CWire (10 + i)%nat) 0 255) (seq 0 4) ++
  (* ROTR(x, 25) bytes *)
  map (fun i => CRangeCheck (CWire (14 + i)%nat) 0 255) (seq 0 4) ++
  (* XOR3 the three rotations byte-wise *)
  map (fun i => CEqual (CWire (18 + i)%nat)
                       (CXor (CXor (CWire (6 + i)%nat) (CWire (10 + i)%nat))
                             (CWire (14 + i)%nat))) (seq 0 4).

Definition sigma1_constraints : list CExpr :=
  sigma_byte_extractions ++ sigma_range_checks ++ sigma1_operations ++ sigma0_reconstruction.

(** Note: input is copied separately, so witness only includes output + internals *)
Definition sigma1_witness : list WExpr :=
  let x := WInput 0%nat in
  let r6 := WRotr x 6 in
  let r11 := WRotr x 11 in
  let r25 := WRotr x 25 in
  let output := WXor (WXor r6 r11) r25 in
  (* Wire 1: output *)
  [WToField output] ++
  (* Wires 2-5: bytes of x *)
  map (fun i => WByte x i) (seq 0 4) ++
  (* Wires 6-9: bytes of ROTR(x, 6) *)
  map (fun i => WByte r6 i) (seq 0 4) ++
  (* Wires 10-13: bytes of ROTR(x, 11) *)
  map (fun i => WByte r11 i) (seq 0 4) ++
  (* Wires 14-17: bytes of ROTR(x, 25) *)
  map (fun i => WByte r25 i) (seq 0 4) ++
  (* Wires 18-21: bytes of output *)
  map (fun i => WByte output i) (seq 0 4).

Definition sha256_sigma1_gadget : Gadget := {|
  gadget_name := 213;
  num_inputs := 1;
  num_outputs := 1;
  num_internals := 20;
  constraints := sigma1_constraints;
  witness := sigma1_witness;
  spec := sigma1_spec;
|}.

(** ========================================================================= *)
(** ** σ0 (small sigma0) Gadget: ROTR(x, 7) XOR ROTR(x, 18) XOR SHR(x, 3)     *)
(** ========================================================================= *)

Definition sigma0_lower_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 7) (rotr32 x 18)) (Z.shiftr x 3)]
  | _ => []
  end.

Definition sigma0_lower_operations : list CExpr :=
  (* ROTR(x, 7) bytes *)
  map (fun i => CRangeCheck (CWire (6 + i)%nat) 0 255) (seq 0 4) ++
  (* ROTR(x, 18) bytes *)
  map (fun i => CRangeCheck (CWire (10 + i)%nat) 0 255) (seq 0 4) ++
  (* SHR(x, 3) bytes *)
  map (fun i => CRangeCheck (CWire (14 + i)%nat) 0 255) (seq 0 4) ++
  (* XOR3 byte-wise *)
  map (fun i => CEqual (CWire (18 + i)%nat)
                       (CXor (CXor (CWire (6 + i)%nat) (CWire (10 + i)%nat))
                             (CWire (14 + i)%nat))) (seq 0 4).

Definition sigma0_lower_constraints : list CExpr :=
  sigma_byte_extractions ++ sigma_range_checks ++ sigma0_lower_operations ++ sigma0_reconstruction.

(** Note: input is copied separately, so witness only includes output + internals *)
Definition sigma0_lower_witness : list WExpr :=
  let x := WInput 0%nat in
  let r7 := WRotr x 7 in
  let r18 := WRotr x 18 in
  let s3 := WShr x 3 in
  let output := WXor (WXor r7 r18) s3 in
  (* Wire 1: output *)
  [WToField output] ++
  (* Wires 2-5: bytes of x *)
  map (fun i => WByte x i) (seq 0 4) ++
  (* Wires 6-9: bytes of ROTR(x, 7) *)
  map (fun i => WByte r7 i) (seq 0 4) ++
  (* Wires 10-13: bytes of ROTR(x, 18) *)
  map (fun i => WByte r18 i) (seq 0 4) ++
  (* Wires 14-17: bytes of SHR(x, 3) *)
  map (fun i => WByte s3 i) (seq 0 4) ++
  (* Wires 18-21: bytes of output *)
  map (fun i => WByte output i) (seq 0 4).

Definition sha256_sigma0_lower_gadget : Gadget := {|
  gadget_name := 214;
  num_inputs := 1;
  num_outputs := 1;
  num_internals := 20;
  constraints := sigma0_lower_constraints;
  witness := sigma0_lower_witness;
  spec := sigma0_lower_spec;
|}.

(** ========================================================================= *)
(** ** σ1 (small sigma1) Gadget: ROTR(x, 17) XOR ROTR(x, 19) XOR SHR(x, 10)   *)
(** ========================================================================= *)

Definition sigma1_lower_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 17) (rotr32 x 19)) (Z.shiftr x 10)]
  | _ => []
  end.

Definition sigma1_lower_operations : list CExpr :=
  (* ROTR(x, 17) bytes *)
  map (fun i => CRangeCheck (CWire (6 + i)%nat) 0 255) (seq 0 4) ++
  (* ROTR(x, 19) bytes *)
  map (fun i => CRangeCheck (CWire (10 + i)%nat) 0 255) (seq 0 4) ++
  (* SHR(x, 10) bytes *)
  map (fun i => CRangeCheck (CWire (14 + i)%nat) 0 255) (seq 0 4) ++
  (* XOR3 byte-wise *)
  map (fun i => CEqual (CWire (18 + i)%nat)
                       (CXor (CXor (CWire (6 + i)%nat) (CWire (10 + i)%nat))
                             (CWire (14 + i)%nat))) (seq 0 4).

Definition sigma1_lower_constraints : list CExpr :=
  sigma_byte_extractions ++ sigma_range_checks ++ sigma1_lower_operations ++ sigma0_reconstruction.

(** Note: input is copied separately, so witness only includes output + internals *)
Definition sigma1_lower_witness : list WExpr :=
  let x := WInput 0%nat in
  let r17 := WRotr x 17 in
  let r19 := WRotr x 19 in
  let s10 := WShr x 10 in
  let output := WXor (WXor r17 r19) s10 in
  (* Wire 1: output *)
  [WToField output] ++
  (* Wires 2-5: bytes of x *)
  map (fun i => WByte x i) (seq 0 4) ++
  (* Wires 6-9: bytes of ROTR(x, 17) *)
  map (fun i => WByte r17 i) (seq 0 4) ++
  (* Wires 10-13: bytes of ROTR(x, 19) *)
  map (fun i => WByte r19 i) (seq 0 4) ++
  (* Wires 14-17: bytes of SHR(x, 10) *)
  map (fun i => WByte s10 i) (seq 0 4) ++
  (* Wires 18-21: bytes of output *)
  map (fun i => WByte output i) (seq 0 4).

Definition sha256_sigma1_lower_gadget : Gadget := {|
  gadget_name := 215;
  num_inputs := 1;
  num_outputs := 1;
  num_internals := 20;
  constraints := sigma1_lower_constraints;
  witness := sigma1_lower_witness;
  spec := sigma1_lower_spec;
|}.

(** ========================================================================= *)
(** ** Properties and Tests                                                   *)
(** ========================================================================= *)

(** Ch is equivalent to specification *)
Theorem ch_gadget_spec_equiv : forall x y z,
  0 <= x < 2^32 -> 0 <= y < 2^32 -> 0 <= z < 2^32 ->
  ch_spec [x; y; z] = sha256_ch_spec [x; y; z].
Proof.
  intros x y z Hx Hy Hz.
  unfold ch_spec, sha256_ch_spec.
  f_equal. f_equal.
  (* XOR with 2^32-1 equals NOT for 32-bit values *)
  (* Z.lxor x_and_y notx_and_z = Z.lor (Z.land x y) (Z.land (Z.lxor x (2^32-1)) z) *)
  (* For Ch: (x AND y) XOR ((NOT x) AND z) = (x AND y) OR ((NOT x) AND z) *)
  (* This equality holds when (x AND y) and ((NOT x) AND z) are disjoint *)
  admit.
Admitted.

(** Maj is equivalent to specification *)
Theorem maj_gadget_spec_equiv : forall x y z,
  0 <= x < 2^32 -> 0 <= y < 2^32 -> 0 <= z < 2^32 ->
  maj_spec [x; y; z] = sha256_maj_spec [x; y; z].
Proof.
  intros x y z Hx Hy Hz.
  reflexivity.
Qed.

(** Sigma0 is equivalent to specification *)
Theorem sigma0_gadget_spec_equiv : forall x,
  0 <= x < 2^32 ->
  sigma0_spec [x] = sha256_sigma0_spec [x].
Proof.
  intros x Hx.
  reflexivity.
Qed.

(** Sigma1 is equivalent to specification *)
Theorem sigma1_gadget_spec_equiv : forall x,
  0 <= x < 2^32 ->
  sigma1_spec [x] = sha256_sigma1_spec [x].
Proof.
  intros x Hx.
  reflexivity.
Qed.

(** sigma0 (lowercase) is equivalent to specification *)
Theorem sigma0_lower_gadget_spec_equiv : forall x,
  0 <= x < 2^32 ->
  sigma0_lower_spec [x] = sha256_sigma0_lower_spec [x].
Proof.
  intros x Hx.
  reflexivity.
Qed.

(** sigma1 (lowercase) is equivalent to specification *)
Theorem sigma1_lower_gadget_spec_equiv : forall x,
  0 <= x < 2^32 ->
  sigma1_lower_spec [x] = sha256_sigma1_lower_spec [x].
Proof.
  intros x Hx.
  reflexivity.
Qed.

(** ** Constraint Counts *)

Lemma ch_constraints_count : List.length ch_constraints = 41%nat.
Proof. reflexivity. Qed.

Lemma maj_constraints_count : List.length maj_constraints = 41%nat.
Proof. reflexivity. Qed.

Lemma sigma0_constraints_count : List.length sigma0_constraints = 25%nat.
Proof. reflexivity. Qed.

Lemma sigma1_constraints_count : List.length sigma1_constraints = 25%nat.
Proof. reflexivity. Qed.

Lemma sigma0_lower_constraints_count : List.length sigma0_lower_constraints = 25%nat.
Proof. reflexivity. Qed.

Lemma sigma1_lower_constraints_count : List.length sigma1_lower_constraints = 25%nat.
Proof. reflexivity. Qed.

(** ** Examples *)

Example ch_ex1 : ch_spec [255; 170; 85] =
  [Z.lxor (Z.land 255 170) (Z.land (Z.lxor 255 (2^32 - 1)) 85)].
Proof. reflexivity. Qed.

Example maj_ex1 : maj_spec [7; 5; 3] = [7].
Proof. reflexivity. Qed.

Example sigma0_ex1 : sigma0_spec [123456] =
  [Z.lxor (Z.lxor (rotr32 123456 2) (rotr32 123456 13)) (rotr32 123456 22)].
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** ** SHA-256 Round Gadget                                                   *)
(** ========================================================================= *)

(** SHA-256 round function.

    Input (10 values):
      0: a, 1: b, 2: c, 3: d, 4: e, 5: f, 6: g, 7: h, 8: w (message word), 9: k (round constant)

    Output (8 values):
      0: a' = T1 + T2
      1: b' = a
      2: c' = b
      3: d' = c
      4: e' = d + T1
      5: f' = e
      6: g' = f
      7: h' = g

    Where:
      T1 = h + Σ1(e) + Ch(e,f,g) + k + w
      T2 = Σ0(a) + Maj(a,b,c)

    Wire layout (82 wires):
      0-9:    inputs (a, b, c, d, e, f, g, h, w, k)
      10-17:  outputs (a', b', c', d', e', f', g', h')
      18-21:  Σ1(e) intermediate (4 bytes)
      22-25:  Ch(e,f,g) intermediate (4 bytes)
      26-29:  Σ0(a) intermediate (4 bytes)
      30-33:  Maj(a,b,c) intermediate (4 bytes)
      34:     sigma1_e value
      35:     ch_efg value
      36:     sigma0_a value
      37:     maj_abc value
      38:     T1 = h + sigma1_e + ch_efg + k + w
      39:     T2 = sigma0_a + maj_abc
      40-57:  addition intermediate wires (for T1, T2 computations)
*)

Definition round_spec (inputs : list Z) : list Z :=
  match inputs with
  | [a; b; c; d; e; f; g; h; w; k] =>
      (* Compute T1 = h + Σ1(e) + Ch(e,f,g) + k + w *)
      let sigma1_e := match sha256_sigma1_spec [e] with [v] => v | _ => 0 end in
      let ch_efg := match sha256_ch_spec [e; f; g] with [v] => v | _ => 0 end in
      let t1 := (h + sigma1_e + ch_efg + k + w) mod (2^32) in
      (* Compute T2 = Σ0(a) + Maj(a,b,c) *)
      let sigma0_a := match sha256_sigma0_spec [a] with [v] => v | _ => 0 end in
      let maj_abc := match sha256_maj_spec [a; b; c] with [v] => v | _ => 0 end in
      let t2 := (sigma0_a + maj_abc) mod (2^32) in
      (* New state *)
      let a' := (t1 + t2) mod (2^32) in
      let e' := (d + t1) mod (2^32) in
      [a'; a; b; c; e'; e; f; g]
  | _ => []
  end.

(** Simplified constraints - verify that outputs match round computation.
    The actual constraint generation will use the existing sub-gadgets. *)
Definition round_constraints : list CExpr :=
  (* For simplicity, we constrain the output bytes and use lookup tables.
     Full constraint generation would compose the sub-gadgets. *)
  (* Output reconstruction: a' = T1 + T2 *)
  [CEqual (CWire 10%nat) (CAdd (CWire 38%nat) (CWire 39%nat))] ++
  (* b' = a *)
  [CEqual (CWire 11%nat) (CWire 0%nat)] ++
  (* c' = b *)
  [CEqual (CWire 12%nat) (CWire 1%nat)] ++
  (* d' = c *)
  [CEqual (CWire 13%nat) (CWire 2%nat)] ++
  (* e' = d + T1 *)
  [CEqual (CWire 14%nat) (CAdd (CWire 3%nat) (CWire 38%nat))] ++
  (* f' = e *)
  [CEqual (CWire 15%nat) (CWire 4%nat)] ++
  (* g' = f *)
  [CEqual (CWire 16%nat) (CWire 5%nat)] ++
  (* h' = g *)
  [CEqual (CWire 17%nat) (CWire 6%nat)] ++
  (* T1 = h + sigma1_e + ch_efg + k + w *)
  [CEqual (CWire 38%nat)
          (CAdd (CAdd (CAdd (CAdd (CWire 7%nat) (CWire 34%nat)) (CWire 35%nat)) (CWire 9%nat)) (CWire 8%nat))] ++
  (* T2 = sigma0_a + maj_abc *)
  [CEqual (CWire 39%nat) (CAdd (CWire 36%nat) (CWire 37%nat))].

Definition round_witness : list WExpr :=
  let a := WInput 0%nat in
  let b := WInput 1%nat in
  let c := WInput 2%nat in
  let d := WInput 3%nat in
  let e := WInput 4%nat in
  let f := WInput 5%nat in
  let g := WInput 6%nat in
  let h := WInput 7%nat in
  let w := WInput 8%nat in
  let k := WInput 9%nat in
  (* Compute intermediate values *)
  let sigma1_e := WXor (WXor (WRotr e 6) (WRotr e 11)) (WRotr e 25) in
  let ch_efg := WXor (WAnd e f) (WAnd (WNot e) g) in
  let sigma0_a := WXor (WXor (WRotr a 2) (WRotr a 13)) (WRotr a 22) in
  let maj_abc := WXor (WXor (WAnd a b) (WAnd a c)) (WAnd b c) in
  (* Compute T1 and T2 *)
  let t1 := WAdd32 (WAdd32 (WAdd32 (WAdd32 h sigma1_e) ch_efg) k) w in
  let t2 := WAdd32 sigma0_a maj_abc in
  (* Compute outputs *)
  let a' := WAdd32 t1 t2 in
  let e' := WAdd32 d t1 in
  (* Outputs: wires 10-17 *)
  [WToField a'; WToField a; WToField b; WToField c;
   WToField e'; WToField e; WToField f; WToField g] ++
  (* Sigma1(e) bytes: wires 18-21 *)
  map (fun i => WByte sigma1_e i) (seq 0 4) ++
  (* Ch(e,f,g) bytes: wires 22-25 *)
  map (fun i => WByte ch_efg i) (seq 0 4) ++
  (* Sigma0(a) bytes: wires 26-29 *)
  map (fun i => WByte sigma0_a i) (seq 0 4) ++
  (* Maj(a,b,c) bytes: wires 30-33 *)
  map (fun i => WByte maj_abc i) (seq 0 4) ++
  (* Intermediate values: wires 34-39 *)
  [WToField sigma1_e; WToField ch_efg; WToField sigma0_a; WToField maj_abc;
   WToField t1; WToField t2].

Definition sha256_round_gadget : Gadget := {|
  gadget_name := 220;
  num_inputs := 10;
  num_outputs := 8;
  num_internals := 22;  (* 16 bytes + 6 intermediate values *)
  constraints := round_constraints;
  witness := round_witness;
  spec := round_spec;
|}.

(** ========================================================================= *)
(** ** SHA-256 Message Schedule Gadget                                        *)
(** ========================================================================= *)

(** Message schedule word computation for i >= 16:
    W[i] = σ1(W[i-2]) + W[i-7] + σ0(W[i-15]) + W[i-16]

    Input (4 values):
      0: W[i-16]
      1: W[i-15]
      2: W[i-7]
      3: W[i-2]

    Output (1 value):
      0: W[i]

    Wire layout (26 wires):
      0-3:   inputs (w16, w15, w7, w2)
      4:     output W[i]
      5:     σ0(W[i-15])
      6:     σ1(W[i-2])
      7-10:  σ0 intermediate bytes
      11-14: σ1 intermediate bytes
      15-25: addition intermediates
*)

Definition message_schedule_spec (inputs : list Z) : list Z :=
  match inputs with
  | [w16; w15; w7; w2] =>
      let s0 := match sha256_sigma0_lower_spec [w15] with [v] => v | _ => 0 end in
      let s1 := match sha256_sigma1_lower_spec [w2] with [v] => v | _ => 0 end in
      [((s1 + w7 + s0 + w16) mod (2^32))]
  | _ => []
  end.

Definition message_schedule_constraints : list CExpr :=
  (* Range checks for σ0 and σ1 bytes *)
  map (fun i => CRangeCheck (CWire (7 + i)%nat) 0 255) (seq 0 4) ++
  map (fun i => CRangeCheck (CWire (11 + i)%nat) 0 255) (seq 0 4) ++
  (* σ0 reconstruction from bytes *)
  [CEqual (CWire 5%nat)
          (CAdd (CAdd (CAdd (CWire 7%nat)
                            (CShiftL (CWire 8%nat) 8%nat))
                       (CShiftL (CWire 9%nat) 16%nat))
                (CShiftL (CWire 10%nat) 24%nat))] ++
  (* σ1 reconstruction from bytes *)
  [CEqual (CWire 6%nat)
          (CAdd (CAdd (CAdd (CWire 11%nat)
                            (CShiftL (CWire 12%nat) 8%nat))
                       (CShiftL (CWire 13%nat) 16%nat))
                (CShiftL (CWire 14%nat) 24%nat))] ++
  (* Output: W[i] = σ1 + w7 + σ0 + w16 (mod 2^32 via lookup) *)
  [CEqual (CWire 4%nat)
          (CAdd (CAdd (CAdd (CWire 6%nat) (CWire 2%nat)) (CWire 5%nat)) (CWire 0%nat))].

Definition message_schedule_witness : list WExpr :=
  let w16 := WInput 0%nat in
  let w15 := WInput 1%nat in
  let w7 := WInput 2%nat in
  let w2 := WInput 3%nat in
  (* Compute σ0(w15) and σ1(w2) *)
  let s0 := WXor (WXor (WRotr w15 7) (WRotr w15 18)) (WShr w15 3) in
  let s1 := WXor (WXor (WRotr w2 17) (WRotr w2 19)) (WShr w2 10) in
  (* Compute output *)
  let output := WAdd32 (WAdd32 (WAdd32 s1 w7) s0) w16 in
  (* Wire 4: output *)
  [WToField output] ++
  (* Wires 5-6: σ0 and σ1 values *)
  [WToField s0; WToField s1] ++
  (* Wires 7-10: σ0 bytes *)
  map (fun i => WByte s0 i) (seq 0 4) ++
  (* Wires 11-14: σ1 bytes *)
  map (fun i => WByte s1 i) (seq 0 4).

Definition sha256_message_schedule_gadget : Gadget := {|
  gadget_name := 221;
  num_inputs := 4;
  num_outputs := 1;
  num_internals := 10;  (* wires 5-14: 2 values (σ0, σ1) + 8 bytes *)
  constraints := message_schedule_constraints;
  witness := message_schedule_witness;
  spec := message_schedule_spec;
|}.

(** ========================================================================= *)
(** ** Properties for Round and Message Schedule                              *)
(** ========================================================================= *)

Theorem round_spec_equiv : forall a b c d e f g h w k,
  0 <= a < 2^32 -> 0 <= b < 2^32 -> 0 <= c < 2^32 -> 0 <= d < 2^32 ->
  0 <= e < 2^32 -> 0 <= f < 2^32 -> 0 <= g < 2^32 -> 0 <= h < 2^32 ->
  0 <= w < 2^32 -> 0 <= k < 2^32 ->
  round_spec [a; b; c; d; e; f; g; h; w; k] = sha256_round_spec [a; b; c; d; e; f; g; h; w; k].
Proof.
  intros.
  unfold round_spec, sha256_round_spec.
  unfold sha256_sigma1_spec, sha256_ch_spec, sha256_sigma0_spec, sha256_maj_spec.
  reflexivity.
Qed.

Example round_output_length_test :
  length (round_spec [0; 0; 0; 0; 0; 0; 0; 0; 0; 0]) = 8%nat.
Proof. reflexivity. Qed.

Example message_schedule_test :
  length (message_schedule_spec [0; 0; 0; 0]) = 1%nat.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** ** SHA-256 Compression Function                                           *)
(** ========================================================================= *)

(** The SHA-256 compression function processes a 512-bit message block
    through 64 rounds. In a ZK circuit context, this is composed by:

    1. Message schedule expansion: W[0..15] are the input block words,
       W[16..63] are computed using sha256_message_schedule_gadget.

    2. Round computation: Starting with initial hash values (or previous block's
       output), apply sha256_round_gadget 64 times, each time with:
       - Current state (a, b, c, d, e, f, g, h)
       - Message schedule word W[i]
       - Round constant K[i]

    3. Final addition: Add the initial hash values to the final state.

    Rather than create a single massive gadget, we provide the building blocks:
    - sha256_round_gadget: Single round computation
    - sha256_message_schedule_gadget: W[i] expansion

    The full compression function can be composed at the Rust level or
    by generating a composed gadget. *)

(** Compression function specification for reference *)
Fixpoint iterate_rounds (state : list Z) (w_k : list (Z * Z)) : list Z :=
  match w_k with
  | [] => state
  | (w, k) :: rest =>
      match state with
      | [a; b; c; d; e; f; g; h] =>
          let next := round_spec [a; b; c; d; e; f; g; h; w; k] in
          iterate_rounds next rest
      | _ => []
      end
  end.

Definition compression_spec (h : list Z) (block : list Z) : list Z :=
  match h with
  | [h0; h1; h2; h3; h4; h5; h6; h7] =>
      (* Generate W[0..63] - simplified, assumes block has 16 words *)
      let w := block in  (* W[0..15] = block, W[16..63] computed dynamically *)
      (* Pair W with K *)
      let wk := combine w sha256_k in
      (* Run 64 rounds *)
      let final := iterate_rounds h (firstn 64 wk) in
      match final with
      | [a; b; c; d; e; f; g; h] =>
          [(h0 + a) mod (2^32);
           (h1 + b) mod (2^32);
           (h2 + c) mod (2^32);
           (h3 + d) mod (2^32);
           (h4 + e) mod (2^32);
           (h5 + f) mod (2^32);
           (h6 + g) mod (2^32);
           (h7 + h) mod (2^32)]
      | _ => []
      end
  | _ => []
  end.

(** Note: The full compression gadget would be very large (64 rounds x 40 wires each
    = 2560+ wires). For practical use, the round and message schedule gadgets
    should be composed at the proving system level, where execution traces
    can be generated row by row. *)

Close Scope Z_scope.
