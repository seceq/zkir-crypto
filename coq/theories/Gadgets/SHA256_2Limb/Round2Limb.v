(** * SHA-256 Round Function for 2-Limb Representation

    This gadget implements one complete SHA-256 compression round.

    **SHA-256 Round Algorithm:**
    ```
    Input: working variables {a,b,c,d,e,f,g,h}, message word W[t], round constant K[t]

    T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t]
    T2 = Σ0(a) + Maj(a,b,c)

    Output:
    h' = g
    g' = f
    f' = e
    e' = d + T1
    d' = c
    c' = b
    b' = a
    a' = T1 + T2
    ```

    **2-Limb Implementation:**
    Each 32-bit value is split into lo/hi 16-bit limbs.
    We compute T1 and T2 with deferred carries, then normalize.

    **Inputs (18 wires):**
    - a_lo, a_hi (wires 0-1)
    - b_lo, b_hi (wires 2-3)
    - c_lo, c_hi (wires 4-5)
    - d_lo, d_hi (wires 6-7)
    - e_lo, e_hi (wires 8-9)
    - f_lo, f_hi (wires 10-11)
    - g_lo, g_hi (wires 12-13)
    - h_lo, h_hi (wires 14-15)
    - w_lo, w_hi (wires 16-17) - message word

    **Note:** Round constant K[t] is handled separately (could be added as input or hardcoded)

    **Outputs (16 wires):**
    - a'_lo, a'_hi (new a)
    - b'_lo, b'_hi (new b = old a)
    - c'_lo, c'_hi (new c = old b)
    - d'_lo, d'_hi (new d = old c)
    - e'_lo, e'_hi (new e = old d + T1)
    - f'_lo, f'_hi (new f = old e)
    - g'_lo, g'_hi (new g = old f)
    - h'_lo, h'_hi (new h = old g)

    **Cost Estimate:**
    - Σ0(a): ~36c + 8L
    - Σ1(e): ~36c + 8L
    - Ch(e,f,g): ~56c + 24L
    - Maj(a,b,c): ~90c + 40L
    - Additions (5 values for T1, 2 for T2): deferred to normalize
    - Normalize T1: ~10c + 6L
    - Normalize T2: ~10c + 6L
    - Normalize e' (d+T1): ~10c + 6L
    - Normalize a' (T1+T2): ~10c + 6L

    **Total per round: ~258c + ~104L**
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
Require Import ZkirCrypto.Gadgets.SHA256_2Limb.Ch2Limb.
Require Import ZkirCrypto.Gadgets.SHA256_2Limb.Maj2Limb.
Require Import ZkirCrypto.Gadgets.SHA256_2Limb.Sigma0_2Limb.
Require Import ZkirCrypto.Gadgets.SHA256_2Limb.Sigma1_2Limb.

Open Scope Z_scope.

(** ** Specification *)

(** SHA-256 round constants (first 8 for example) *)
Definition K_constants : list Z := [
  0x428a2f98; 0x71374491; 0xb5c0fbcf; 0xe9b5dba5;
  0x3956c25b; 0x59f111f1; 0x923f82a4; 0xab1c5ed5
  (* ... 56 more constants ... *)
].

(** Compute one SHA-256 round in 32-bit arithmetic *)
Definition sha256_round_32 (state : list Z) (w : Z) (k : Z) : list Z :=
  match state with
  | [a; b; c; d; e; f; g; h] =>
      let s1 := sigma1_32 e in
      let ch := ch32 e f g in
      let t1 := (h + s1 + ch + k + w) mod 2^32 in

      let s0 := sigma0_32 a in
      let maj := maj32 a b c in
      let t2 := (s0 + maj) mod 2^32 in

      let a' := (t1 + t2) mod 2^32 in
      let e' := (d + t1) mod 2^32 in

      [a'; a; b; c; e'; e; f; g]
  | _ => []
  end.

(** 2-limb round specification *)
Definition round_2limb_spec (k_t : Z) (inputs : list Z) : list Z :=
  match inputs with
  | [a_lo; a_hi; b_lo; b_hi; c_lo; c_hi; d_lo; d_hi;
     e_lo; e_hi; f_lo; f_hi; g_lo; g_hi; h_lo; h_hi;
     w_lo; w_hi] =>
      (* Reconstruct 32-bit values *)
      let a := a_lo + a_hi * 2^16 in
      let b := b_lo + b_hi * 2^16 in
      let c := c_lo + c_hi * 2^16 in
      let d := d_lo + d_hi * 2^16 in
      let e := e_lo + e_hi * 2^16 in
      let f := f_lo + f_hi * 2^16 in
      let g := g_lo + g_hi * 2^16 in
      let h := h_lo + h_hi * 2^16 in
      let w := w_lo + w_hi * 2^16 in

      (* Compute round *)
      let result := sha256_round_32 [a;b;c;d;e;f;g;h] w k_t in

      (* Split results back to limbs *)
      match result with
      | [a'; b'; c'; d'; e'; f'; g'; h'] =>
          [a' mod 2^16; a' / 2^16;
           b' mod 2^16; b' / 2^16;
           c' mod 2^16; c' / 2^16;
           d' mod 2^16; d' / 2^16;
           e' mod 2^16; e' / 2^16;
           f' mod 2^16; f' / 2^16;
           g' mod 2^16; g' / 2^16;
           h' mod 2^16; h' / 2^16]
      | _ => []
      end
  | _ => []
  end.

(** ** Constraints *)

(** For now, placeholder - would compose all sub-gadget constraints *)
Definition round_2limb_constraints (k_t : Z) : list CExpr :=
  [
    (* Placeholder - would include constraints for: *)
    (* - Sigma0_2Limb for input a *)
    (* - Sigma1_2Limb for input e *)
    (* - Ch2Limb for inputs e,f,g *)
    (* - Maj2Limb for inputs a,b,c *)
    (* - Addition chains for T1, T2 *)
    (* - Normalizations *)
    (* - Wire assignments for rotated values *)
    CEqual (CWire 18%nat) (CConst f0)
  ].

(** ** Witness Computation *)

Definition round_2limb_witness (k_t : Z) : list WExpr :=
  let a_lo := WInput 0%nat in
  let a_hi := WInput 1%nat in
  let b_lo := WInput 2%nat in
  let b_hi := WInput 3%nat in
  let c_lo := WInput 4%nat in
  let c_hi := WInput 5%nat in
  let d_lo := WInput 6%nat in
  let d_hi := WInput 7%nat in
  let e_lo := WInput 8%nat in
  let e_hi := WInput 9%nat in
  let f_lo := WInput 10%nat in
  let f_hi := WInput 11%nat in
  let g_lo := WInput 12%nat in
  let g_hi := WInput 13%nat in
  let h_lo := WInput 14%nat in
  let h_hi := WInput 15%nat in
  let w_lo := WInput 16%nat in
  let w_hi := WInput 17%nat in

  (* Reconstruct 32-bit values *)
  let a := WAdd32 a_lo (WFMul a_hi (WConst (2^16))) in
  let b := WAdd32 b_lo (WFMul b_hi (WConst (2^16))) in
  let c := WAdd32 c_lo (WFMul c_hi (WConst (2^16))) in
  let d := WAdd32 d_lo (WFMul d_hi (WConst (2^16))) in
  let e := WAdd32 e_lo (WFMul e_hi (WConst (2^16))) in
  let f := WAdd32 f_lo (WFMul f_hi (WConst (2^16))) in
  let g := WAdd32 g_lo (WFMul g_hi (WConst (2^16))) in
  let h := WAdd32 h_lo (WFMul h_hi (WConst (2^16))) in
  let w := WAdd32 w_lo (WFMul w_hi (WConst (2^16))) in

  (* Compute Σ1(e) *)
  let s1 := WSigma1 e in

  (* Compute Ch(e,f,g) *)
  let ch := WCh e f g in

  (* Compute T1 = h + Σ1(e) + Ch(e,f,g) + K[t] + W[t] *)
  let t1_temp1 := WAdd32 h s1 in
  let t1_temp2 := WAdd32 t1_temp1 ch in
  let t1_temp3 := WAdd32 t1_temp2 (WConst k_t) in
  let t1 := WAdd32 t1_temp3 w in

  (* Compute Σ0(a) *)
  let s0 := WSigma0 a in

  (* Compute Maj(a,b,c) *)
  let maj := WMaj a b c in

  (* Compute T2 = Σ0(a) + Maj(a,b,c) *)
  let t2 := WAdd32 s0 maj in

  (* Compute new values *)
  let a_new := WAdd32 t1 t2 in
  let e_new := WAdd32 d t1 in

  [
    (* Inputs (18 wires) *)
    a_lo; a_hi; b_lo; b_hi; c_lo; c_hi; d_lo; d_hi;
    e_lo; e_hi; f_lo; f_hi; g_lo; g_hi; h_lo; h_hi;
    w_lo; w_hi;

    (* Outputs (16 wires) *)
    (* a' = T1 + T2 *)
    WAnd a_new (WConst 65535); WShr a_new 16%nat;
    (* b' = old a *)
    a_lo; a_hi;
    (* c' = old b *)
    b_lo; b_hi;
    (* d' = old c *)
    c_lo; c_hi;
    (* e' = d + T1 *)
    WAnd e_new (WConst 65535); WShr e_new 16%nat;
    (* f' = old e *)
    e_lo; e_hi;
    (* g' = old f *)
    f_lo; f_hi;
    (* h' = old g *)
    g_lo; g_hi
  ].

(** ** Gadget Definition *)

(** Parameterized by round constant K[t] *)
Definition round_2limb_gadget (k_t : Z) : Gadget := {|
  gadget_name := 400;
  num_inputs := 18;   (* 8 state words × 2 limbs + 1 message word × 2 limbs *)
  num_outputs := 16;  (* 8 state words × 2 limbs *)
  num_internals := 0; (* Would be ~200 for full implementation *)
  constraints := round_2limb_constraints k_t;
  witness := round_2limb_witness k_t;
  spec := round_2limb_spec k_t;
|}.

(** ** Properties *)

Lemma round_2limb_width : forall k_t, width (round_2limb_gadget k_t) = 34%nat.
Proof. intros. unfold width, round_2limb_gadget. simpl. reflexivity. Qed.

Theorem round_2limb_sound : forall k_t, gadget_sound (round_2limb_gadget k_t).
Proof. admit. Admitted.

Theorem round_2limb_complete : forall k_t, gadget_complete (round_2limb_gadget k_t).
Proof. admit. Admitted.

Theorem round_2limb_correct : forall k_t, gadget_correct (round_2limb_gadget k_t).
Proof.
  intros.
  unfold gadget_correct. split.
  - apply round_2limb_complete.
  - apply round_2limb_sound.
Qed.

(** ** Convenience Definitions *)

(** Round 0 gadget (using K[0]) *)
Definition round0_2limb_gadget := round_2limb_gadget 0x428a2f98.

(** Round 1 gadget (using K[1]) *)
Definition round1_2limb_gadget := round_2limb_gadget 0x71374491.

Close Scope Z_scope.
