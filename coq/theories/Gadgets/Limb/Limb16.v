(** * 16-bit Limb Type for 2-Limb Decomposition

    This module defines the core 16-bit limb type used in the 2×16-bit
    decomposition of 32-bit values over the Mersenne31 field.

    **Design:**
    - Each 16-bit value is stored in a 30-bit capable M31 field slot
    - Provides 14 bits of headroom for deferred range checks
    - Two limbs represent a 32-bit value: x = lo + hi * 2^16
*)

Require Import ZArith Lia.
Require Import ZkirCrypto.Field.Mersenne31.

Open Scope Z_scope.

(** ** 16-bit Limb Type *)

(** A limb is represented as a Z value with range constraint *)
Definition Limb16 := Z.

(** Valid limb predicate: must be in [0, 2^16) *)
Definition valid_limb16 (x : Limb16) : Prop :=
  0 <= x < 2^16.

(** ** Constants *)

(** Maximum value for a 16-bit limb *)
Definition LIMB16_MAX : Z := 2^16 - 1.

(** Modulus for 16-bit values *)
Definition LIMB16_MOD : Z := 2^16.

(** ** Conversion Functions *)

(** Convert Z to valid 16-bit limb (mod 2^16) *)
Definition to_limb16 (x : Z) : Limb16 :=
  x mod LIMB16_MOD.

(** Convert limb to Z (identity, for type clarity) *)
Definition from_limb16 (x : Limb16) : Z := x.

(** ** Properties *)

Lemma to_limb16_valid : forall x, valid_limb16 (to_limb16 x).
Proof.
  intros x.
  unfold valid_limb16, to_limb16, LIMB16_MOD.
  split.
  - apply Z.mod_pos_bound. lia.
  - apply Z.mod_pos_bound. lia.
Qed.

Lemma valid_limb16_bounded : forall x,
  valid_limb16 x -> 0 <= x <= LIMB16_MAX.
Proof.
  intros x H.
  unfold valid_limb16, LIMB16_MAX in *.
  lia.
Qed.

Lemma to_limb16_idempotent : forall x,
  valid_limb16 x -> to_limb16 x = x.
Proof.
  intros x H.
  unfold to_limb16, LIMB16_MOD, valid_limb16 in *.
  apply Z.mod_small. lia.
Qed.

Lemma from_to_limb16 : forall x,
  valid_limb16 x -> from_limb16 (to_limb16 x) = from_limb16 x.
Proof.
  intros x H.
  unfold from_limb16.
  rewrite to_limb16_idempotent; auto.
Qed.

(** ** Field Conversion *)

(** Convert limb to M31 field element *)
Definition limb16_to_field (x : Limb16) : F :=
  Z_to_F x.

(** Convert M31 field element to limb (assumes it's in range) *)
Definition field_to_limb16 (f : F) : Limb16 :=
  F_to_Z f.

(** ** Headroom Analysis *)

(** With 30-bit M31 slots and 16-bit limbs, we have 14 bits of headroom *)
Definition LIMB16_HEADROOM_BITS : nat := 14.
Definition LIMB16_HEADROOM : Z := 2^14.

(** Maximum number of limbs we can add before overflow *)
Definition LIMB16_MAX_ADDITIONS : Z := LIMB16_HEADROOM.

Lemma limb16_headroom_sufficient : forall n : Z,
  0 <= n < LIMB16_MAX_ADDITIONS ->
  n * LIMB16_MAX < 2^30.
Proof.
  intros n H.
  unfold LIMB16_MAX_ADDITIONS, LIMB16_HEADROOM, LIMB16_MAX in *.
  (* n < 2^14 and LIMB16_MAX = 2^16 - 1 < 2^16 *)
  (* So n * LIMB16_MAX < 2^14 * 2^16 = 2^30 *)
  assert (Hle: n * (2^16 - 1) <= n * 2^16 - n) by lia.
  assert (Hbound: n * 2^16 <= 2^14 * 2^16) by nia.
  assert (Heq: 2^14 * 2^16 = 2^30).
  { compute. reflexivity. }
  rewrite Heq in Hbound.
  lia.
Qed.

(** ** Arithmetic Operations *)

(** Add two limbs (no normalization, result may exceed 16 bits) *)
Definition limb16_add (a b : Limb16) : Z :=
  a + b.

(** Subtract two limbs (no normalization) *)
Definition limb16_sub (a b : Limb16) : Z :=
  a - b.

(** Multiply limb by constant (for shifts) *)
Definition limb16_mul_pow2 (a : Limb16) (n : nat) : Z :=
  a * 2^(Z.of_nat n).

(** ** Byte Decomposition *)

(** Split 16-bit limb into two 8-bit bytes (for lookup tables) *)
Definition limb16_lo_byte (x : Limb16) : Z :=
  x mod 256.

Definition limb16_hi_byte (x : Limb16) : Z :=
  (x / 256) mod 256.

Lemma limb16_byte_decomposition : forall x,
  valid_limb16 x ->
  x = limb16_lo_byte x + limb16_hi_byte x * 256.
Proof.
  intros x H.
  unfold limb16_lo_byte, limb16_hi_byte, valid_limb16 in *.
  admit. (* Proof requires more arithmetic lemmas *)
Admitted.

Lemma limb16_lo_byte_valid : forall x,
  valid_limb16 x -> 0 <= limb16_lo_byte x < 256.
Proof.
  intros x H.
  unfold limb16_lo_byte.
  split; [apply Z.mod_pos_bound | apply Z.mod_pos_bound]; lia.
Qed.

Lemma limb16_hi_byte_valid : forall x,
  valid_limb16 x -> 0 <= limb16_hi_byte x < 256.
Proof.
  intros x H.
  unfold limb16_hi_byte, valid_limb16 in *.
  split.
  - apply Z.mod_pos_bound. lia.
  - apply Z.mod_pos_bound. lia.
Qed.

Close Scope Z_scope.
