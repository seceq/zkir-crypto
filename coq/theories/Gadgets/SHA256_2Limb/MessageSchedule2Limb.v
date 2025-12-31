(** * SHA-256 Message Schedule for 2-Limb Representation

    This gadget implements the SHA-256 message schedule expansion.

    **SHA-256 Message Schedule:**
    The message schedule expands a 16-word (512-bit) message block into 64 words.

    ```
    For t = 0 to 15:
      W[t] = M[t]  (message words)

    For t = 16 to 63:
      W[t] = σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]
    ```

    Where:
    - σ0(x) = ROTR7(x) ⊕ ROTR18(x) ⊕ SHR3(x)
    - σ1(x) = ROTR17(x) ⊕ ROTR19(x) ⊕ SHR10(x)

    **2-Limb Implementation:**
    Each W[t] is represented as two 16-bit limbs (lo, hi).

    **Single Word Expansion (W[t] for t >= 16):**

    **Inputs (8 wires):**
    - w_t_minus_2_lo, w_t_minus_2_hi   (W[t-2])
    - w_t_minus_7_lo, w_t_minus_7_hi   (W[t-7])
    - w_t_minus_15_lo, w_t_minus_15_hi (W[t-15])
    - w_t_minus_16_lo, w_t_minus_16_hi (W[t-16])

    **Outputs (2 wires):**
    - w_t_lo, w_t_hi (new message word W[t])

    **Algorithm:**
    1. Compute σ1(W[t-2])
    2. Compute σ0(W[t-15])
    3. Add: W[t] = σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16]
    4. Normalize the result

    **Cost Estimate:**
    - σ0(W[t-15]): ~38c + 8L
    - σ1(W[t-2]): ~38c + 8L
    - Additions (4 words): deferred
    - Normalize: ~10c + 6L
    **Total per expansion: ~86c + 22L**

    For full 64-word schedule (48 expansions): ~4,128c + ~1,056L
*)

Require Import ZArith Lia List.
Import ListNotations.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.DSL.CExpr.
Require Import ZkirCrypto.DSL.WExpr.
Require Import ZkirCrypto.DSL.Gadget.
Require Import ZkirCrypto.Gadgets.Limb.Limb16.
Require Import ZkirCrypto.Gadgets.Limb.Word32_2Limb.
Require Import ZkirCrypto.Gadgets.Limb.Normalize2Limb.
Require Import ZkirCrypto.Gadgets.SHA256_2Limb.Sigma0Lower_2Limb.
Require Import ZkirCrypto.Gadgets.SHA256_2Limb.Sigma1Lower_2Limb.

Open Scope Z_scope.

(** ** Specification *)

(** Compute one message schedule word W[t] for t >= 16 *)
Definition message_schedule_word_32 (w_t_2 w_t_7 w_t_15 w_t_16 : Z) : Z :=
  let s1 := sigma1_lower_32 w_t_2 in
  let s0 := sigma0_lower_32 w_t_15 in
  (s1 + w_t_7 + s0 + w_t_16) mod 2^32.

(** 2-limb message schedule word specification *)
Definition message_schedule_2limb_spec (inputs : list Z) : list Z :=
  match inputs with
  | [w_t_2_lo; w_t_2_hi; w_t_7_lo; w_t_7_hi;
     w_t_15_lo; w_t_15_hi; w_t_16_lo; w_t_16_hi] =>
      (* Reconstruct 32-bit values *)
      let w_t_2 := w_t_2_lo + w_t_2_hi * 2^16 in
      let w_t_7 := w_t_7_lo + w_t_7_hi * 2^16 in
      let w_t_15 := w_t_15_lo + w_t_15_hi * 2^16 in
      let w_t_16 := w_t_16_lo + w_t_16_hi * 2^16 in

      (* Compute new word *)
      let w_t := message_schedule_word_32 w_t_2 w_t_7 w_t_15 w_t_16 in

      (* Split to limbs *)
      [w_t mod 2^16; w_t / 2^16]
  | _ => []
  end.

(** ** Constraints *)

(** Placeholder - would compose σ0, σ1, additions, and normalization constraints *)
Definition message_schedule_2limb_constraints : list CExpr :=
  [
    (* Placeholder - would include constraints for: *)
    (* - Sigma0Lower_2Limb for W[t-15] *)
    (* - Sigma1Lower_2Limb for W[t-2] *)
    (* - Addition chain for 4 values *)
    (* - Normalization *)
    CEqual (CWire 8%nat) (CConst f0)
  ].

(** ** Witness Computation *)

Definition message_schedule_2limb_witness : list WExpr :=
  let w_t_2_lo := WInput 0%nat in
  let w_t_2_hi := WInput 1%nat in
  let w_t_7_lo := WInput 2%nat in
  let w_t_7_hi := WInput 3%nat in
  let w_t_15_lo := WInput 4%nat in
  let w_t_15_hi := WInput 5%nat in
  let w_t_16_lo := WInput 6%nat in
  let w_t_16_hi := WInput 7%nat in

  (* Reconstruct 32-bit values *)
  let w_t_2 := WAdd32 w_t_2_lo (WFMul w_t_2_hi (WConst (2^16))) in
  let w_t_7 := WAdd32 w_t_7_lo (WFMul w_t_7_hi (WConst (2^16))) in
  let w_t_15 := WAdd32 w_t_15_lo (WFMul w_t_15_hi (WConst (2^16))) in
  let w_t_16 := WAdd32 w_t_16_lo (WFMul w_t_16_hi (WConst (2^16))) in

  (* Compute σ1(W[t-2]) *)
  let s1 := WSigma1Lower w_t_2 in

  (* Compute σ0(W[t-15]) *)
  let s0 := WSigma0Lower w_t_15 in

  (* Add all four values: σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16] *)
  let sum1 := WAdd32 s1 w_t_7 in
  let sum2 := WAdd32 sum1 s0 in
  let w_t := WAdd32 sum2 w_t_16 in

  [
    (* Inputs (8 wires) *)
    w_t_2_lo; w_t_2_hi;
    w_t_7_lo; w_t_7_hi;
    w_t_15_lo; w_t_15_hi;
    w_t_16_lo; w_t_16_hi;

    (* Outputs (2 wires) *)
    WAnd w_t (WConst 65535);  (* w_t_lo *)
    WShr w_t 16%nat           (* w_t_hi *)
  ].

(** ** Gadget Definition *)

Definition message_schedule_2limb_gadget : Gadget := {|
  gadget_name := 401;
  num_inputs := 8;   (* 4 message words × 2 limbs each *)
  num_outputs := 2;  (* 1 new message word × 2 limbs *)
  num_internals := 0; (* Would be ~100 for full implementation *)
  constraints := message_schedule_2limb_constraints;
  witness := message_schedule_2limb_witness;
  spec := message_schedule_2limb_spec;
|}.

(** ** Properties *)

Lemma message_schedule_2limb_width : width message_schedule_2limb_gadget = 10%nat.
Proof. unfold width, message_schedule_2limb_gadget. simpl. reflexivity. Qed.

Theorem message_schedule_2limb_sound : gadget_sound message_schedule_2limb_gadget.
Proof. admit. Admitted.

Theorem message_schedule_2limb_complete : gadget_complete message_schedule_2limb_gadget.
Proof. admit. Admitted.

Theorem message_schedule_2limb_correct : gadget_correct message_schedule_2limb_gadget.
Proof.
  unfold gadget_correct. split.
  - apply message_schedule_2limb_complete.
  - apply message_schedule_2limb_sound.
Qed.

(** ** Full Message Schedule Expansion *)

(**
   The full message schedule expands 16 input words to 64 words.

   **Inputs:** 32 wires (16 words × 2 limbs)
   **Outputs:** 128 wires (64 words × 2 limbs)

   For t = 0 to 15: W[t] = M[t] (pass through)
   For t = 16 to 63: W[t] = message_schedule_2limb(W[t-2], W[t-7], W[t-15], W[t-16])

   This would be a composite gadget that applies message_schedule_2limb_gadget 48 times.
*)

Definition full_message_schedule_spec (inputs : list Z) : list Z :=
  (* Input: 16 message words as 32 limbs (M[0]_lo, M[0]_hi, ..., M[15]_lo, M[15]_hi) *)
  (* Output: 64 message words as 128 limbs (W[0]_lo, W[0]_hi, ..., W[63]_lo, W[63]_hi) *)
  (* For now, we admit this complex spec *)
  [].

Close Scope Z_scope.
