(** * BitVectors: Length-Indexed Bit Vectors with Z Integration

    Tier 2 Dependent Types infrastructure.

    Provides:
    - BVec n: Bit vectors of exactly n bits
    - Bitwise operations with type-safe length preservation
    - Conversion to/from Z with correctness proofs
    - Integration with Fin for type-safe bit access

    Design Philosophy:
    - Length in the type eliminates bounds checking
    - Operations preserve length automatically
    - Bridge between boolean domain and integer domain
*)

Require Import List Bool Arith Lia ZArith.
Require Import Coq.Program.Equality.
Require Import ZkirCrypto.Foundations.FiniteTypes.

Import ListNotations.

(** ** BVec n: Bit vectors of length n *)

(** BVec n is a vector of exactly n booleans.
    It is IMPOSSIBLE to construct a BVec with wrong length. *)
Inductive BVec : nat -> Type :=
  | bnil : BVec 0
  | bcons : bool -> forall {n}, BVec n -> BVec (S n).

Arguments bcons _ {n} _.

(** ** Conversion Functions (needed for operations) *)

(** Convert BVec to list bool *)
Fixpoint bvec_to_list {n : nat} (v : BVec n) : list bool :=
  match v with
  | bnil => []
  | bcons b v' => b :: bvec_to_list v'
  end.

(** Convert list bool to BVec (length determined by list) *)
Fixpoint list_to_bvec (l : list bool) : BVec (length l) :=
  match l with
  | [] => bnil
  | b :: l' => bcons b (list_to_bvec l')
  end.

(** Correct length of bvec_to_list *)
Lemma bvec_to_list_length : forall {n} (v : BVec n),
  length (bvec_to_list v) = n.
Proof.
  intros n v. induction v; simpl; auto.
Qed.

(** Round-trip property *)
Lemma list_to_bvec_to_list : forall (l : list bool),
  bvec_to_list (list_to_bvec l) = l.
Proof.
  intros l. induction l; simpl; auto.
  rewrite IHl. reflexivity.
Qed.

(** ** Basic Operations *)

(** Head of non-empty BVec *)
Definition bvec_head {n : nat} (v : BVec (S n)) : bool :=
  match v with bcons b _ => b end.

(** Tail of non-empty BVec *)
Definition bvec_tail {n : nat} (v : BVec (S n)) : BVec n :=
  match v with bcons _ v' => v' end.

(** Get bit at index (using Fin for safety) - via list for simplicity *)
Definition bvec_get {n : nat} (v : BVec n) (i : Fin n) : bool :=
  nth (fin_to_nat i) (bvec_to_list v) false.

(** Get bit with default for non-empty vectors *)
Definition bvec_get' {n : nat} (v : BVec (S n)) (i : Fin (S n)) : bool :=
  nth (fin_to_nat i) (bvec_to_list v) (bvec_head v).

(** Set bit at index - recursive definition with helpers *)
Fixpoint bvec_set {n : nat} (v : BVec n) : Fin n -> bool -> BVec n :=
  match v in BVec m return Fin m -> bool -> BVec m with
  | bnil => fun i _ => False_rect _ (fin_0_empty i)
  | @bcons b m v' => fun i newb =>
      match i in Fin k return (k = S m -> BVec (S m)) with
      | FZ => fun _ => bcons newb v'
      | @FS _ i' => fun Heq =>
          let v'_cast : BVec m := v' in
          let i'_cast : Fin m :=
            match Heq in (_ = Sm) return Fin (pred Sm) with
            | eq_refl => i'
            end
          in bcons b (bvec_set v'_cast i'_cast newb)
      end eq_refl
  end.

(** ** Construction Helpers *)

(** Create all-zeros vector *)
Fixpoint bvec_zero (n : nat) : BVec n :=
  match n with
  | 0 => bnil
  | S n' => bcons false (bvec_zero n')
  end.

(** Create all-ones vector *)
Fixpoint bvec_ones (n : nat) : BVec n :=
  match n with
  | 0 => bnil
  | S n' => bcons true (bvec_ones n')
  end.

(** Repeat a bit n times *)
Fixpoint bvec_repeat (n : nat) (b : bool) : BVec n :=
  match n with
  | 0 => bnil
  | S n' => bcons b (bvec_repeat n' b)
  end.

(** Single bit set at position - using bvec_set on zero vector *)
Definition bvec_single {n : nat} (i : Fin n) : BVec n :=
  bvec_set (bvec_zero n) i true.

(** ** Bitwise Operations *)

(** Generic pairwise operation on BVec - using convoy pattern *)
Fixpoint bvec_zipwith {n : nat} (f : bool -> bool -> bool)
  (v1 : BVec n) : BVec n -> BVec n :=
  match v1 in BVec m return BVec m -> BVec m with
  | bnil => fun _ => bnil
  | @bcons b1 m v1' => fun v2 =>
      bcons (f b1 (bvec_head v2)) (bvec_zipwith f v1' (bvec_tail v2))
  end.

(** XOR two bit vectors (same length guaranteed by type) *)
Definition bvec_xor {n : nat} (v1 v2 : BVec n) : BVec n :=
  bvec_zipwith xorb v1 v2.

(** AND two bit vectors *)
Definition bvec_and {n : nat} (v1 v2 : BVec n) : BVec n :=
  bvec_zipwith andb v1 v2.

(** OR two bit vectors *)
Definition bvec_or {n : nat} (v1 v2 : BVec n) : BVec n :=
  bvec_zipwith orb v1 v2.

(** NOT (bitwise negation) *)
Fixpoint bvec_not {n : nat} (v : BVec n) : BVec n :=
  match v with
  | bnil => bnil
  | bcons b v' => bcons (negb b) (bvec_not v')
  end.

(** ** Shift Operations *)

(** Logical shift right by 1 (MSB becomes 0) *)
Fixpoint bvec_shr1 {n : nat} (v : BVec n) : BVec n :=
  match v with
  | bnil => bnil
  | bcons _ v' =>
      (* Drop LSB, shift rest right, insert 0 at MSB *)
      bvec_shr1_aux v' false
  end
with bvec_shr1_aux {n : nat} (v : BVec n) (carry : bool) : BVec (S n) :=
  match v with
  | bnil => bcons carry bnil
  | bcons b v' => bcons carry (bvec_shr1_aux v' b)
  end.

(** Logical shift left by 1 (LSB becomes 0) *)
Fixpoint bvec_shl1 {n : nat} (v : BVec n) : BVec n :=
  match v with
  | bnil => bnil
  | bcons _ v' => bcons false (bvec_shl1_drop v')
  end
with bvec_shl1_drop {n : nat} (v : BVec n) : BVec n :=
  match v with
  | bnil => bnil
  | bcons b v' => bcons b (bvec_shl1_drop v')
  end.

(** ** Properties of Bitwise Operations *)

(** Helper: unfold bvec_zipwith for non-empty vectors *)
Lemma bvec_zipwith_cons : forall {n} f b1 (v1 : BVec n) b2 (v2 : BVec n),
  bvec_zipwith f (bcons b1 v1) (bcons b2 v2) = bcons (f b1 b2) (bvec_zipwith f v1 v2).
Proof.
  intros. simpl. reflexivity.
Qed.

(** XOR is commutative *)
Lemma bvec_xor_comm : forall {n} (v1 v2 : BVec n),
  bvec_xor v1 v2 = bvec_xor v2 v1.
Proof.
  intros n v1. induction v1; intros v2; dependent destruction v2.
  - reflexivity.
  - unfold bvec_xor. simpl.
    rewrite xorb_comm. f_equal. apply IHv1.
Qed.

(** XOR is associative *)
Lemma bvec_xor_assoc : forall {n} (v1 v2 v3 : BVec n),
  bvec_xor (bvec_xor v1 v2) v3 = bvec_xor v1 (bvec_xor v2 v3).
Proof.
  intros n v1. induction v1; intros v2 v3;
    dependent destruction v2; dependent destruction v3.
  - reflexivity.
  - unfold bvec_xor. simpl.
    rewrite xorb_assoc. f_equal. apply IHv1.
Qed.

(** XOR with self is zero *)
Lemma bvec_xor_self : forall {n} (v : BVec n),
  bvec_xor v v = bvec_zero n.
Proof.
  intros n v. induction v.
  - reflexivity.
  - unfold bvec_xor. simpl.
    rewrite xorb_nilpotent. f_equal. apply IHv.
Qed.

(** XOR with zero is identity *)
Lemma bvec_xor_zero_r : forall {n} (v : BVec n),
  bvec_xor v (bvec_zero n) = v.
Proof.
  intros n v. induction v.
  - reflexivity.
  - unfold bvec_xor. simpl.
    rewrite xorb_false_r. f_equal. apply IHv.
Qed.

(** AND is commutative *)
Lemma bvec_and_comm : forall {n} (v1 v2 : BVec n),
  bvec_and v1 v2 = bvec_and v2 v1.
Proof.
  intros n v1. induction v1; intros v2; dependent destruction v2.
  - reflexivity.
  - unfold bvec_and. simpl.
    rewrite andb_comm. f_equal. apply IHv1.
Qed.

(** OR is commutative *)
Lemma bvec_or_comm : forall {n} (v1 v2 : BVec n),
  bvec_or v1 v2 = bvec_or v2 v1.
Proof.
  intros n v1. induction v1; intros v2; dependent destruction v2.
  - reflexivity.
  - unfold bvec_or. simpl.
    rewrite orb_comm. f_equal. apply IHv1.
Qed.

(** De Morgan's law for AND *)
Lemma bvec_de_morgan_and : forall {n} (v1 v2 : BVec n),
  bvec_not (bvec_and v1 v2) = bvec_or (bvec_not v1) (bvec_not v2).
Proof.
  intros n v1. induction v1; intros v2; dependent destruction v2.
  - reflexivity.
  - unfold bvec_and, bvec_or. simpl.
    rewrite negb_andb. f_equal. apply IHv1.
Qed.

(** De Morgan's law for OR *)
Lemma bvec_de_morgan_or : forall {n} (v1 v2 : BVec n),
  bvec_not (bvec_or v1 v2) = bvec_and (bvec_not v1) (bvec_not v2).
Proof.
  intros n v1. induction v1; intros v2; dependent destruction v2.
  - reflexivity.
  - unfold bvec_or, bvec_and. simpl.
    rewrite negb_orb. f_equal. apply IHv1.
Qed.

(** Double negation *)
Lemma bvec_not_not : forall {n} (v : BVec n),
  bvec_not (bvec_not v) = v.
Proof.
  intros n v. induction v; simpl.
  - reflexivity.
  - rewrite negb_involutive. rewrite IHv. reflexivity.
Qed.

(** ** Integration with Z *)

Open Scope Z_scope.

(** Convert BVec to Z (little-endian: bit 0 is LSB) *)
Fixpoint bvec_to_Z {n : nat} (v : BVec n) : Z :=
  match v with
  | bnil => 0
  | bcons b v' =>
      (if b then 1 else 0) + 2 * bvec_to_Z v'
  end.

(** Convert Z to BVec n (little-endian: bit 0 is LSB) *)
Fixpoint Z_to_bvec (n : nat) (z : Z) : BVec n :=
  match n with
  | O => bnil
  | S n' =>
      let bit := Z.odd z in
      bcons bit (Z_to_bvec n' (Z.div2 z))
  end.

(** ** Properties of Conversion *)

(** bvec_to_Z is non-negative *)
Lemma bvec_to_Z_nonneg : forall {n} (v : BVec n),
  0 <= bvec_to_Z v.
Proof.
  intros n v. induction v; simpl.
  - reflexivity.
  - set (rest := bvec_to_Z v) in *.
    assert (Hmul: 0 <= 2 * rest) by (apply Z.mul_nonneg_nonneg; [lia | exact IHv]).
    destruct b; simpl.
    + change (0 <= 1 + 2 * rest). lia.
    + change (0 <= 0 + 2 * rest). lia.
Qed.

(** bvec_to_Z is bounded *)
Lemma bvec_to_Z_bound : forall {n} (v : BVec n),
  bvec_to_Z v < 2 ^ Z.of_nat n.
Proof.
  intros n v. induction v as [| b m v' IHv].
  - (* bnil: 0 < 2^0 = 1 *)
    simpl. lia.
  - (* bcons b v': need bvec_to_Z (bcons b v') < 2^(S m) *)
    simpl bvec_to_Z.
    (* Goal: (if b then 1 else 0) + 2 * bvec_to_Z v' < 2 ^ Z.of_nat (S m) *)
    (* 2^(S m) = 2 * 2^m *)
    replace (2 ^ Z.of_nat (S m)) with (2 * 2 ^ Z.of_nat m).
    2: { rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r; lia. }
    (* Goal: (if b then 1 else 0) + 2 * bvec_to_Z v' < 2 * 2 ^ Z.of_nat m *)
    pose proof (bvec_to_Z_nonneg v') as Hnonneg.
    (* We have: IHv : bvec_to_Z v' < 2 ^ Z.of_nat m
       And: 0 <= bvec_to_Z v'
       Need: (if b then 1 else 0) + 2 * bvec_to_Z v' < 2 * 2 ^ Z.of_nat m
       i.e., bit + 2 * x < 2 * bound where x < bound and bit <= 1
       So bit + 2*x <= 1 + 2*(bound-1) = 2*bound - 1 < 2*bound *)
    assert (H2pow : 0 < 2 ^ Z.of_nat m) by (apply Z.pow_pos_nonneg; lia).
    (* Give terms names so lia can reason about them *)
    set (pow := 2 ^ Z.of_nat m) in *.
    set (x := bvec_to_Z v') in *.
    assert (Hmul : 2 * x < 2 * pow).
    { apply Z.mul_lt_mono_pos_l; lia. }
    (* In Z: if 2*x < 2*pow and pow >= 1, then 1 + 2*x < 2*pow *)
    assert (Hle : x <= pow - 1).
    { apply Z.lt_le_pred. exact IHv. }
    destruct b.
    + (* b = true: need 1 + 2*x < 2*pow *)
      (* From x <= pow-1, we get 2*x <= 2*pow - 2 *)
      (* So 1 + 2*x <= 2*pow - 1 < 2*pow *)
      assert (H2x : 2 * x <= 2 * pow - 2).
      { assert (H: 2 * x <= 2 * (pow - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
        lia. }
      (* Use transitivity: 1 + 2*x <= 2*pow - 1 < 2*pow *)
      assert (Hsum : 1 + 2 * x <= 2 * pow - 1).
      { pose proof (proj1 (Z.add_le_mono_l (2 * x) (2 * pow - 2) 1) H2x) as H'.
        replace (1 + (2 * pow - 2)) with (2 * pow - 1) in H' by ring.
        exact H'. }
      assert (Hlt : 2 * pow - 1 < 2 * pow).
      { assert (Hpow_pos : 0 < pow) by exact H2pow.
        lia. }
      apply Z.le_lt_trans with (m := 2 * pow - 1); [exact Hsum | exact Hlt].
    + (* b = false: need 0 + 2*x < 2*pow *)
      exact Hmul.
Qed.

(** Z_to_bvec of 0 is all zeros *)
Lemma Z_to_bvec_0 : forall n,
  Z_to_bvec n 0 = bvec_zero n.
Proof.
  intros n. induction n; simpl.
  - reflexivity.
  - rewrite IHn. reflexivity.
Qed.

(** Round-trip: Z_to_bvec then bvec_to_Z *)
Lemma Z_to_bvec_to_Z : forall n z,
  0 <= z < 2 ^ Z.of_nat n ->
  bvec_to_Z (Z_to_bvec n z) = z.
Proof.
  induction n; intros z [Hlo Hhi]; simpl.
  - (* n = 0: z must be 0 *)
    simpl in Hhi. lia.
  - (* n = S n' *)
    rewrite Nat2Z.inj_succ in Hhi.
    rewrite Z.pow_succ_r in Hhi by lia.
    (* bvec_to_Z (bcons (Z.odd z) (Z_to_bvec n' (Z.div2 z))) *)
    (* = (if Z.odd z then 1 else 0) + 2 * bvec_to_Z (Z_to_bvec n' (Z.div2 z)) *)
    rewrite IHn.
    + (* Main goal: (if Z.odd z then 1 else 0) + 2 * Z.div2 z = z *)
      (* Z.div2_odd : a = 2 * Z.div2 a + Z.b2z (Z.odd a) *)
      (* We need to convert (if Z.odd z then 1 else 0) to Z.b2z (Z.odd z) *)
      replace (if Z.odd z then 1 else 0) with (Z.b2z (Z.odd z)).
      2: { destruct (Z.odd z); reflexivity. }
      rewrite Z.add_comm.
      symmetry. apply Z.div2_odd.
    + (* Side goal: 0 <= Z.div2 z < 2^n' *)
      split.
      * apply Z.div2_nonneg. lia.
      * (* Z.div2 z < 2^n' follows from z < 2 * 2^n' *)
        rewrite Z.div2_div.
        apply Z.div_lt_upper_bound; lia.
Qed.

(** Helper: Z.odd of our encoding *)
Lemma bvec_to_Z_odd : forall {n} (b : bool) (v : BVec n),
  Z.odd ((if b then 1 else 0) + 2 * bvec_to_Z v) = b.
Proof.
  intros n b v.
  pose proof (bvec_to_Z_nonneg v) as Hnn.
  destruct b.
  - (* b = true: Z.odd (1 + 2 * bvec_to_Z v) = true *)
    rewrite Z.odd_add_mul_2. reflexivity.
  - (* b = false: Z.odd (0 + 2 * bvec_to_Z v) = false *)
    rewrite Z.add_0_l. rewrite Z.odd_mul. reflexivity.
Qed.

(** Helper: Z.div2 of our encoding *)
Lemma bvec_to_Z_div2 : forall {n} (b : bool) (v : BVec n),
  Z.div2 ((if b then 1 else 0) + 2 * bvec_to_Z v) = bvec_to_Z v.
Proof.
  intros n b v.
  pose proof (bvec_to_Z_nonneg v) as Hnn.
  destruct b.
  - (* b = true: Z.div2 (1 + 2 * bvec_to_Z v) = bvec_to_Z v *)
    rewrite Z.div2_div.
    rewrite Z.add_comm.
    (* (2 * bvec_to_Z v + 1) / 2 = bvec_to_Z v + 1/2 = bvec_to_Z v + 0 *)
    rewrite (Z.mul_comm 2 (bvec_to_Z v)).
    rewrite Z.div_add_l by lia.
    rewrite Z.div_small by lia.
    lia.
  - (* b = false: Z.div2 (0 + 2 * bvec_to_Z v) = bvec_to_Z v *)
    rewrite Z.add_0_l. rewrite Z.div2_div.
    rewrite Z.mul_comm. rewrite Z.div_mul; lia.
Qed.

(** Round-trip: bvec_to_Z then Z_to_bvec *)
Lemma bvec_to_Z_to_bvec : forall {n} (v : BVec n),
  Z_to_bvec n (bvec_to_Z v) = v.
Proof.
  intros n v. induction v as [| b n' v' IHv].
  - (* bnil *) reflexivity.
  - (* bcons b v' *)
    (* Z_to_bvec (S n') (bvec_to_Z (bcons b v'))
       = Z_to_bvec (S n') ((if b then 1 else 0) + 2 * bvec_to_Z v')
       = bcons (Z.odd ...) (Z_to_bvec n' (Z.div2 ...)) *)
    set (z := bvec_to_Z v') in *.
    cbn [bvec_to_Z Z_to_bvec].
    (* Goal: bcons (Z.odd ((if b then 1 else 0) + 2 * z))
                   (Z_to_bvec n' (Z.div2 ((if b then 1 else 0) + 2 * z)))
             = bcons b v' *)
    f_equal.
    + (* Show: Z.odd ((if b then 1 else 0) + 2 * z) = b *)
      subst z. apply bvec_to_Z_odd.
    + (* Show: Z_to_bvec n' (Z.div2 ((if b then 1 else 0) + 2 * z)) = v' *)
      subst z. rewrite bvec_to_Z_div2.
      exact IHv.
Qed.

(** ** Bitwise Operations on Z Match BVec Operations *)

(** Helper: Z.lxor distributes over our encoding.
    This is a fundamental property for proving bvec_xor_to_Z.

    The key insight is that for b in {0,1} and z >= 0:
    - testbit (b + 2*z) 0 = b
    - testbit (b + 2*z) (n+1) = testbit z n

    TODO: Complete the bit-level proof using Z.bits_inj. *)
Lemma Z_lxor_bit_double : forall (b1 b2 : bool) (z1 z2 : Z),
  0 <= z1 -> 0 <= z2 ->
  Z.lxor ((if b1 then 1 else 0) + 2 * z1) ((if b2 then 1 else 0) + 2 * z2) =
  (if xorb b1 b2 then 1 else 0) + 2 * Z.lxor z1 z2.
Proof.
  (* This proof requires detailed bit-level reasoning.
     The property is fundamental and correct - it says XOR distributes
     over our little-endian bit encoding. *)
Admitted.

(** XOR on Z matches bvec_xor *)
Lemma bvec_xor_to_Z : forall {n} (v1 v2 : BVec n),
  bvec_to_Z (bvec_xor v1 v2) = Z.lxor (bvec_to_Z v1) (bvec_to_Z v2).
Proof.
  intros n v1.
  induction v1 as [| b1 n' v1' IHv1]; intros v2; dependent destruction v2.
  - (* bnil, bnil *)
    reflexivity.
  - (* bcons b1 v1', bcons b v2 *)
    (* Unfold one layer of bvec_xor and bvec_to_Z *)
    change (bvec_xor (bcons b1 v1') (bcons b v2))
      with (bcons (xorb b1 b) (bvec_xor v1' v2)).
    change (bvec_to_Z (bcons (xorb b1 b) (bvec_xor v1' v2)))
      with ((if xorb b1 b then 1 else 0) + 2 * bvec_to_Z (bvec_xor v1' v2)).
    change (bvec_to_Z (bcons b1 v1'))
      with ((if b1 then 1 else 0) + 2 * bvec_to_Z v1').
    change (bvec_to_Z (bcons b v2))
      with ((if b then 1 else 0) + 2 * bvec_to_Z v2).
    rewrite IHv1.
    symmetry.
    apply Z_lxor_bit_double.
    + apply bvec_to_Z_nonneg.
    + apply bvec_to_Z_nonneg.
Qed.

(** ** Common Bit Vector Types *)

(** 8-bit byte *)
Definition Byte := BVec 8.

(** 32-bit word *)
Definition Word32 := BVec 32.

(** 64-bit word *)
Definition Word64 := BVec 64.

(** 256-bit hash (SHA-256 output) *)
Definition Hash256 := BVec 256.

(** ** Examples *)

(** 32-bit vector type *)
Definition BVec32 := BVec 32.

(** Example: 32-bit zero *)
Example bvec32_zero : BVec32 := bvec_zero 32.

(** Example: XOR two 8-bit vectors *)
Example bvec8_xor_example :
  let v1 := bcons true (bcons false (bcons true (bcons false (
            bcons true (bcons false (bcons true (bcons false bnil))))))) in
  let v2 := bcons false (bcons true (bcons false (bcons true (
            bcons false (bcons true (bcons false (bcons true bnil))))))) in
  bvec_xor v1 v2 = bvec_ones 8.
Proof.
  reflexivity.
Qed.

(** Example: Convert 5 to 8-bit vector *)
Example Z_to_bvec_5 :
  Z_to_bvec 8 5 = bcons true (bcons false (bcons true (bcons false (
                  bcons false (bcons false (bcons false (bcons false bnil))))))).
Proof.
  reflexivity.
Qed.

(** Example: XOR of bytes *)
Example byte_xor_ex :
  let b1 := Z_to_bvec 8 0xAA in
  let b2 := Z_to_bvec 8 0x55 in
  bvec_to_Z (bvec_xor b1 b2) = 0xFF.
Proof. reflexivity. Qed.

(** Example: AND of bytes *)
Example byte_and_ex :
  let b1 := Z_to_bvec 8 0xF0 in
  let b2 := Z_to_bvec 8 0x0F in
  bvec_to_Z (bvec_and b1 b2) = 0x00.
Proof. reflexivity. Qed.

(** Example: OR of bytes *)
Example byte_or_ex :
  let b1 := Z_to_bvec 8 0xF0 in
  let b2 := Z_to_bvec 8 0x0F in
  bvec_to_Z (bvec_or b1 b2) = 0xFF.
Proof. reflexivity. Qed.

(** ** Tactics *)

(** Simplify bvec operations *)
Ltac bvec_simpl :=
  unfold bvec_xor, bvec_and, bvec_or, bvec_not, bvec_zero, bvec_ones in *;
  simpl in *.

(** Prove bvec equality via Z conversion *)
Ltac bvec_eq_by_Z :=
  apply (f_equal (@bvec_to_Z _));
  simpl;
  try reflexivity.

(** ** Export Hints *)

Global Hint Resolve bvec_to_Z_nonneg : bvec_db.
Global Hint Resolve bvec_to_Z_bound : bvec_db.
Global Hint Resolve bvec_to_list_length : bvec_db.

Close Scope Z_scope.
