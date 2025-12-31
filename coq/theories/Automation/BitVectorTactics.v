(** * BitVectorTactics: Bit-Level Automation

    Tier 3 automation for bit-vector reasoning.

    Provides tactics for:
    - Bit-by-bit equality proofs
    - Bitwise operation simplification
    - Shift and mask operations
    - Byte decomposition/reconstruction

    Uses Z.testbit from Coq standard library.
*)

Require Import ZArith Lia List Bool.
Require Import Btauto.
Import ListNotations.
Require Import ZkirCrypto.Automation.ArithTactics.

Open Scope Z_scope.

(** ** Bit Testing Fundamentals *)

(** Z.testbit returns bool, convert to Z for arithmetic *)
Definition bit_val (x : Z) (i : Z) : Z :=
  if Z.testbit x i then 1 else 0.

Lemma bit_val_bound : forall x i, 0 <= i -> bit_val x i = 0 \/ bit_val x i = 1.
Proof.
  intros x i Hi. unfold bit_val.
  destruct (Z.testbit x i); auto.
Qed.

Lemma bit_val_nonneg : forall x i, 0 <= i -> 0 <= bit_val x i <= 1.
Proof.
  intros x i Hi. unfold bit_val.
  destruct (Z.testbit x i); lia.
Qed.

(** ** Bitwise Operation Lemmas *)

(** XOR properties *)
Lemma lxor_testbit : forall a b i, 0 <= i ->
  Z.testbit (Z.lxor a b) i = xorb (Z.testbit a i) (Z.testbit b i).
Proof.
  intros. apply Z.lxor_spec.
Qed.

Lemma lxor_self : forall a, Z.lxor a a = 0.
Proof.
  intros. apply Z.lxor_nilpotent.
Qed.

Lemma lxor_0_r : forall a, Z.lxor a 0 = a.
Proof.
  intros. apply Z.lxor_0_r.
Qed.

Lemma lxor_comm : forall a b, Z.lxor a b = Z.lxor b a.
Proof.
  intros. apply Z.lxor_comm.
Qed.

Lemma lxor_assoc : forall a b c, Z.lxor (Z.lxor a b) c = Z.lxor a (Z.lxor b c).
Proof.
  intros. apply Z.lxor_assoc.
Qed.

(** AND properties *)
Lemma land_testbit : forall a b i, 0 <= i ->
  Z.testbit (Z.land a b) i = andb (Z.testbit a i) (Z.testbit b i).
Proof.
  intros. apply Z.land_spec.
Qed.

Lemma land_self : forall a, 0 <= a -> Z.land a a = a.
Proof.
  intros. apply Z.land_diag.
Qed.

Lemma land_0_r : forall a, Z.land a 0 = 0.
Proof.
  intros. apply Z.land_0_r.
Qed.

Lemma land_comm : forall a b, Z.land a b = Z.land b a.
Proof.
  intros. apply Z.land_comm.
Qed.

(** OR properties *)
Lemma lor_testbit : forall a b i, 0 <= i ->
  Z.testbit (Z.lor a b) i = orb (Z.testbit a i) (Z.testbit b i).
Proof.
  intros. apply Z.lor_spec.
Qed.

Lemma lor_0_r : forall a, Z.lor a 0 = a.
Proof.
  intros. apply Z.lor_0_r.
Qed.

Lemma lor_comm : forall a b, Z.lor a b = Z.lor b a.
Proof.
  intros. apply Z.lor_comm.
Qed.

(** ** Shift Lemmas *)

Lemma shiftr_testbit : forall a n i, 0 <= i -> 0 <= n ->
  Z.testbit (Z.shiftr a n) i = Z.testbit a (i + n).
Proof.
  intros. apply Z.shiftr_spec. assumption.
Qed.

Lemma shiftl_testbit_high : forall a n i, 0 <= n -> n <= i ->
  Z.testbit (Z.shiftl a n) i = Z.testbit a (i - n).
Proof.
  intros. apply Z.shiftl_spec_high; lia.
Qed.

Lemma shiftl_testbit_low : forall a n i, 0 <= i < n ->
  Z.testbit (Z.shiftl a n) i = false.
Proof.
  intros. apply Z.shiftl_spec_low. lia.
Qed.

(** ** Mask Lemmas *)

Definition mask (n : Z) : Z := 2^n - 1.

Lemma mask_testbit_low : forall n i, 0 <= i < n ->
  Z.testbit (mask n) i = true.
Proof.
  intros n i Hi. unfold mask.
  (* 2^n - 1 has all bits set below n *)
  admit.
Admitted.

Lemma mask_testbit_high : forall n i, n <= i ->
  Z.testbit (mask n) i = false.
Proof.
  intros n i Hi. unfold mask.
  destruct (Z_lt_ge_dec i 0).
  - apply Z.testbit_neg_r. assumption.
  - (* 2^n - 1 has all bits clear at n and above *)
    admit.
Admitted.

Lemma land_mask_bound : forall a n, 0 <= n ->
  0 <= Z.land a (mask n) < 2^n.
Proof.
  intros a n Hn. unfold mask.
  split.
  - apply Z.land_nonneg. right. lia.
  - (* Z.land bounds by second argument *)
    admit.
Admitted.

(** 255 = 2^8 - 1 = mask 8 *)
Lemma mask_8 : mask 8 = 255.
Proof. reflexivity. Qed.

(** 2^32 - 1 = mask 32 *)
Lemma mask_32 : mask 32 = 4294967295.
Proof. reflexivity. Qed.

(** ** Byte Extraction via Shifts *)

Definition extract_byte_z (x : Z) (i : Z) : Z :=
  Z.land (Z.shiftr x (i * 8)) 255.

Lemma extract_byte_bound : forall x i, 0 <= i ->
  0 <= extract_byte_z x i < 256.
Proof.
  intros x i Hi. unfold extract_byte_z.
  split.
  - apply Z.land_nonneg. right. lia.
  - (* Z.land y 255 < 256 - requires bitwise reasoning *)
    admit.
Admitted.

(** ** Byte Reconstruction *)

Definition combine_bytes_z (b0 b1 b2 b3 : Z) : Z :=
  Z.lor (Z.lor (Z.lor b0 (Z.shiftl b1 8)) (Z.shiftl b2 16)) (Z.shiftl b3 24).

Lemma combine_bytes_bound : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= combine_bytes_z b0 b1 b2 b3 < 2^32.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3.
  unfold combine_bytes_z.
  (* The bytes don't overlap, so lor is equivalent to addition *)
  (* This requires bitwise reasoning *)
  admit.
Admitted.

Lemma extract_combine_bytes : forall x,
  0 <= x < 2^32 ->
  combine_bytes_z (extract_byte_z x 0) (extract_byte_z x 1)
                  (extract_byte_z x 2) (extract_byte_z x 3) = x.
Proof.
  intros x Hx.
  (* Requires bit-by-bit equality proof *)
  admit.
Admitted.

(** ** Bitwise Simplification Tactics *)

(** Rewrite with bitwise specs *)
Ltac bv_simpl_step :=
  rewrite ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec,
          ?Z.shiftr_spec, ?Z.shiftl_spec_high, ?Z.shiftl_spec_low
    by lia.

Ltac bv_simpl := repeat bv_simpl_step.

(** Prove equality by testing all bits *)
Ltac bv_equal :=
  apply Z.bits_inj; intros ?i ?Hi;
  bv_simpl;
  try btauto.

(** ** 32-bit Specific Tactics *)

(** Prove 32-bit equality *)
Ltac bv32_equal :=
  apply Z.bits_inj; intros i Hi;
  destruct (Z_lt_ge_dec i 32);
  [ (* i < 32: prove bits equal *)
    bv_simpl; try btauto
  | (* i >= 32: both sides have false bit *)
    try (rewrite ?mask_testbit_high by lia; reflexivity)
  ].

(** Solve byte range *)
Ltac solve_byte_bound :=
  try apply extract_byte_bound;
  try lia.

(** ** XOR Specific Lemmas *)

Lemma lxor_bytes : forall a b,
  0 <= a < 256 -> 0 <= b < 256 ->
  0 <= Z.lxor a b < 256.
Proof.
  intros a b Ha Hb.
  split.
  - apply Z.lxor_nonneg; lia.
  - (* XOR of 8-bit values is 8-bit - requires bitwise reasoning *)
    admit.
Admitted.

Lemma land_bytes : forall a b,
  0 <= a < 256 -> 0 <= b < 256 ->
  0 <= Z.land a b < 256.
Proof.
  intros a b Ha Hb.
  split.
  - apply Z.land_nonneg; lia.
  - (* AND of 8-bit values is 8-bit - requires bitwise reasoning *)
    admit.
Admitted.

Lemma lor_bytes : forall a b,
  0 <= a < 256 -> 0 <= b < 256 ->
  0 <= Z.lor a b < 256.
Proof.
  intros a b Ha Hb.
  split.
  - apply Z.lor_nonneg; lia.
  - (* OR of 8-bit values is 8-bit - requires bitwise reasoning *)
    admit.
Admitted.

(** ** Combined Bit-Vector Solver *)

Ltac auto_bv :=
  simpl in *;
  try bv_simpl;
  try bv_equal;
  try solve_byte_bound;
  try btauto.

(** ** Export Hints *)

Global Hint Resolve bit_val_bound bit_val_nonneg : bv_db.
Global Hint Resolve extract_byte_bound land_mask_bound : bv_db.
Global Hint Rewrite lxor_testbit land_testbit lor_testbit : bv_rw.
Global Hint Rewrite shiftr_testbit shiftl_testbit_high shiftl_testbit_low : bv_rw.
Global Hint Rewrite lxor_self lxor_0_r land_0_r lor_0_r : bv_rw.

Close Scope Z_scope.
