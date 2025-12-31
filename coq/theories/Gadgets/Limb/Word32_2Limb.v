(** * 32-bit Word as Two 16-bit Limbs

    This module defines the 2-limb representation of 32-bit words
    over the Mersenne31 field.

    **Representation:**
    x = lo + hi * 2^16
    where lo, hi are each 16-bit limbs
*)

Require Import ZArith Lia.
Require Import ZkirCrypto.Field.Mersenne31.
Require Import ZkirCrypto.Gadgets.Limb.Limb16.

Open Scope Z_scope.

(** ** 32-bit Word Type (2-Limb Representation) *)

(** A 32-bit word is represented as two 16-bit limbs *)
Record Word32_2Limb : Type := {
  w32_lo : Limb16;  (* bits 0-15 *)
  w32_hi : Limb16;  (* bits 16-31 *)
}.

(** ** Validity Predicate *)

(** A valid Word32_2Limb has both limbs in valid range *)
Definition valid_word32_2limb (w : Word32_2Limb) : Prop :=
  valid_limb16 (w32_lo w) /\ valid_limb16 (w32_hi w).

(** ** Conversion Functions *)

(** Convert 2-limb representation to 32-bit Z value *)
Definition word32_2limb_to_Z (w : Word32_2Limb) : Z :=
  (w32_lo w) + (w32_hi w) * 2^16.

(** Convert 32-bit Z value to 2-limb representation *)
Definition Z_to_word32_2limb (x : Z) : Word32_2Limb := {|
  w32_lo := to_limb16 x;
  w32_hi := to_limb16 (x / 2^16);
|}.

(** ** Constants *)

(** Maximum value for 32-bit word *)
Definition WORD32_MAX : Z := 2^32 - 1.

(** Modulus for 32-bit arithmetic *)
Definition WORD32_MOD : Z := 2^32.

(** ** Properties *)

Lemma Z_to_word32_2limb_valid : forall x,
  0 <= x < WORD32_MOD ->
  valid_word32_2limb (Z_to_word32_2limb x).
Proof.
  intros x H.
  unfold valid_word32_2limb, Z_to_word32_2limb.
  simpl. split; apply to_limb16_valid.
Qed.

Lemma word32_2limb_to_Z_bounded : forall w,
  valid_word32_2limb w ->
  0 <= word32_2limb_to_Z w < WORD32_MOD.
Proof.
  intros w [Hlo Hhi].
  unfold word32_2limb_to_Z, valid_limb16, WORD32_MOD in *.
  split.
  - assert (0 <= w32_lo w) by lia.
    assert (0 <= w32_hi w * 2^16) by nia.
    lia.
  - assert (w32_lo w < 2^16) by lia.
    assert (w32_hi w < 2^16) by lia.
    assert (w32_hi w * 2^16 < 2^16 * 2^16) by nia.
    assert (2^16 * 2^16 = 2^32) by (compute; reflexivity).
    lia.
Qed.

Lemma word32_roundtrip : forall x,
  0 <= x < WORD32_MOD ->
  word32_2limb_to_Z (Z_to_word32_2limb x) = x.
Proof.
  intros x H.
  admit. (* Arithmetic proof *)
Admitted.

Lemma word32_2limb_roundtrip : forall w,
  valid_word32_2limb w ->
  Z_to_word32_2limb (word32_2limb_to_Z w) = w.
Proof.
  intros w [Hlo Hhi].
  admit. (* Arithmetic proof *)
Admitted.

(** ** Field Conversion *)

(** Convert word to pair of M31 field elements *)
Definition word32_2limb_to_fields (w : Word32_2Limb) : F * F :=
  (limb16_to_field (w32_lo w), limb16_to_field (w32_hi w)).

(** Convert pair of M31 field elements to word *)
Definition fields_to_word32_2limb (lo hi : F) : Word32_2Limb := {|
  w32_lo := field_to_limb16 lo;
  w32_hi := field_to_limb16 hi;
|}.

(** ** Arithmetic Operations *)

(** Add two words (component-wise, no normalization) *)
Definition word32_add_raw (a b : Word32_2Limb) : Z * Z :=
  (limb16_add (w32_lo a) (w32_lo b),
   limb16_add (w32_hi a) (w32_hi b)).

(** Create word from raw (possibly unnormalized) limbs *)
Definition word32_from_raw (lo hi : Z) : Word32_2Limb := {|
  w32_lo := lo;
  w32_hi := hi;
|}.

(** ** Byte Decomposition *)

(** Decompose word into 4 bytes (for 8-bit lookup tables) *)
Definition word32_bytes (w : Word32_2Limb) : Z * Z * Z * Z :=
  (limb16_lo_byte (w32_lo w),
   limb16_hi_byte (w32_lo w),
   limb16_lo_byte (w32_hi w),
   limb16_hi_byte (w32_hi w)).

Lemma word32_byte_reconstruction : forall w,
  valid_word32_2limb w ->
  let '(b0, b1, b2, b3) := word32_bytes w in
  word32_2limb_to_Z w = b0 + b1 * 256 + b2 * 2^16 + b3 * 2^24.
Proof.
  intros w [Hlo Hhi].
  admit. (* Uses limb16_byte_decomposition *)
Admitted.

(** ** Constants as Words *)

(** Zero word *)
Definition word32_zero : Word32_2Limb := {|
  w32_lo := 0;
  w32_hi := 0;
|}.

(** Maximum word value (0xFFFFFFFF) *)
Definition word32_max : Word32_2Limb := {|
  w32_lo := LIMB16_MAX;
  w32_hi := LIMB16_MAX;
|}.

Lemma word32_zero_valid : valid_word32_2limb word32_zero.
Proof.
  unfold valid_word32_2limb, word32_zero, valid_limb16.
  simpl. split; lia.
Qed.

Lemma word32_max_valid : valid_word32_2limb word32_max.
Proof.
  unfold valid_word32_2limb, word32_max, valid_limb16, LIMB16_MAX.
  simpl. split; lia.
Qed.

Close Scope Z_scope.
