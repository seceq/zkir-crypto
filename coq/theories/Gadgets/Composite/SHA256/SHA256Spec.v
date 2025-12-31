(** * SHA-256 Specifications and Constants

    Pure specifications for SHA-256 without gadget implementations.
    This module defines:
    - Auxiliary function specifications (Ch, Maj, Σ0, Σ1, σ0, σ1)
    - Round constants K[0..63]
    - Initial hash values H₀[0..7]
    - Message schedule specification
    - Round function specification
    - Compression function specification
    - Full hash specification
*)

Require Import ZArith Lia List.
Import ListNotations.

Open Scope Z_scope.

(** ** Basic Helpers *)

(** 32-bit rotate right *)
Definition rotr32 (x : Z) (n : nat) : Z :=
  let x' := x mod (2^32) in
  Z.lor (Z.shiftr x' (Z.of_nat n))
        (Z.land (Z.shiftl x' (32 - Z.of_nat n)) (2^32 - 1)).

(** ** SHA-256 Auxiliary Function Specifications *)

(** Ch (Choose): For each bit, choose y if x=1, else choose z *)
Definition sha256_ch_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x; y; z] => [Z.lor (Z.land x y) (Z.land (Z.lxor x (2^32 - 1)) z)]
  | _ => []
  end.

(** Maj (Majority): For each bit, output the majority of x, y, z *)
Definition sha256_maj_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x; y; z] => [Z.lxor (Z.lxor (Z.land x y) (Z.land x z)) (Z.land y z)]
  | _ => []
  end.

(** Σ0 (Sigma0): ROTR(x, 2) XOR ROTR(x, 13) XOR ROTR(x, 22) *)
Definition sha256_sigma0_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 2) (rotr32 x 13)) (rotr32 x 22)]
  | _ => []
  end.

(** Σ1 (Sigma1): ROTR(x, 6) XOR ROTR(x, 11) XOR ROTR(x, 25) *)
Definition sha256_sigma1_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 6) (rotr32 x 11)) (rotr32 x 25)]
  | _ => []
  end.

(** σ0 (sigma0): ROTR(x, 7) XOR ROTR(x, 18) XOR SHR(x, 3) *)
Definition sha256_sigma0_lower_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 7) (rotr32 x 18)) (Z.shiftr x 3)]
  | _ => []
  end.

(** σ1 (sigma1): ROTR(x, 17) XOR ROTR(x, 19) XOR SHR(x, 10) *)
Definition sha256_sigma1_lower_spec (inputs : list Z) : list Z :=
  match inputs with
  | [x] => [Z.lxor (Z.lxor (rotr32 x 17) (rotr32 x 19)) (Z.shiftr x 10)]
  | _ => []
  end.

(** ** SHA-256 Round Constants *)

(** The 64 round constants K[0..63] for SHA-256.
    These are the first 32 bits of the fractional parts of the cube roots
    of the first 64 prime numbers. *)
Definition sha256_k : list Z := [
  0x428a2f98; 0x71374491; 0xb5c0fbcf; 0xe9b5dba5;
  0x3956c25b; 0x59f111f1; 0x923f82a4; 0xab1c5ed5;
  0xd807aa98; 0x12835b01; 0x243185be; 0x550c7dc3;
  0x72be5d74; 0x80deb1fe; 0x9bdc06a7; 0xc19bf174;
  0xe49b69c1; 0xefbe4786; 0x0fc19dc6; 0x240ca1cc;
  0x2de92c6f; 0x4a7484aa; 0x5cb0a9dc; 0x76f988da;
  0x983e5152; 0xa831c66d; 0xb00327c8; 0xbf597fc7;
  0xc6e00bf3; 0xd5a79147; 0x06ca6351; 0x14292967;
  0x27b70a85; 0x2e1b2138; 0x4d2c6dfc; 0x53380d13;
  0x650a7354; 0x766a0abb; 0x81c2c92e; 0x92722c85;
  0xa2bfe8a1; 0xa81a664b; 0xc24b8b70; 0xc76c51a3;
  0xd192e819; 0xd6990624; 0xf40e3585; 0x106aa070;
  0x19a4c116; 0x1e376c08; 0x2748774c; 0x34b0bcb5;
  0x391c0cb3; 0x4ed8aa4a; 0x5b9cca4f; 0x682e6ff3;
  0x748f82ee; 0x78a5636f; 0x84c87814; 0x8cc70208;
  0x90befffa; 0xa4506ceb; 0xbef9a3f7; 0xc67178f2
].

(** ** SHA-256 Initial Hash Values *)

(** Initial hash values H₀[0..7] for SHA-256.
    These are the first 32 bits of the fractional parts of the square roots
    of the first 8 prime numbers. *)
Definition sha256_h0 : list Z := [
  0x6a09e667;  (* sqrt(2) *)
  0xbb67ae85;  (* sqrt(3) *)
  0x3c6ef372;  (* sqrt(5) *)
  0xa54ff53a;  (* sqrt(7) *)
  0x510e527f;  (* sqrt(11) *)
  0x9b05688c;  (* sqrt(13) *)
  0x1f83d9ab;  (* sqrt(17) *)
  0x5be0cd19   (* sqrt(19) *)
].

(** ** Message Schedule *)

(** Message schedule specification: W[i] for i in 16..63
    W[i] = σ1(W[i-2]) + W[i-7] + σ0(W[i-15]) + W[i-16]

    For i < 16, W[i] is the i-th word of the input message block.
*)
Definition message_schedule_word_spec (w_prev : list Z) (i : nat) : Z :=
  match w_prev with
  | w2 :: w7 :: w15 :: w16 :: _ =>
      let s1 := sha256_sigma1_lower_spec [w2] in
      let s0 := sha256_sigma0_lower_spec [w15] in
      match s1, s0 with
      | [sigma1_w2], [sigma0_w15] =>
          (sigma1_w2 + w7 + sigma0_w15 + w16) mod (2^32)
      | _, _ => 0
      end
  | _ => 0
  end.

(** ** SHA-256 Round Function *)

(** SHA-256 round function specification.

    Input state: [a; b; c; d; e; f; g; h; w; k]
      where a-h are the 8 working variables,
            w is the message schedule word W[i],
            k is the round constant K[i]

    Output state: [a'; b'; c'; d'; e'; f'; g'; h']

    Round computation:
      T1 = h + Σ1(e) + Ch(e,f,g) + k + w
      T2 = Σ0(a) + Maj(a,b,c)

      h' = g
      g' = f
      f' = e
      e' = d + T1
      d' = c
      c' = b
      b' = a
      a' = T1 + T2
*)
Definition sha256_round_spec (state : list Z) : list Z :=
  match state with
  | [a; b; c; d; e; f; g; h; w; k] =>
      (* Compute T1 = h + Σ1(e) + Ch(e,f,g) + k + w *)
      let sigma1_e := sha256_sigma1_spec [e] in
      let ch_efg := sha256_ch_spec [e; f; g] in
      match sigma1_e, ch_efg with
      | [s1], [ch] =>
          let t1 := (h + s1 + ch + k + w) mod (2^32) in
          (* Compute T2 = Σ0(a) + Maj(a,b,c) *)
          let sigma0_a := sha256_sigma0_spec [a] in
          let maj_abc := sha256_maj_spec [a; b; c] in
          match sigma0_a, maj_abc with
          | [s0], [maj] =>
              let t2 := (s0 + maj) mod (2^32) in
              (* New state *)
              let a' := (t1 + t2) mod (2^32) in
              let b' := a in
              let c' := b in
              let d' := c in
              let e' := (d + t1) mod (2^32) in
              let f' := e in
              let g' := f in
              let h' := g in
              [a'; b'; c'; d'; e'; f'; g'; h']
          | _, _ => []
          end
      | _, _ => []
      end
  | _ => []
  end.

(** ** SHA-256 Compression Function *)

(** Process one 512-bit block through 64 rounds.

    Input:
    - state: current hash values [h0; h1; h2; h3; h4; h5; h6; h7]
    - block: 16 words of message (512 bits)

    Output: new hash values after 64 rounds
*)
Definition sha256_compress_block (state : list Z) (block : list Z) : list Z :=
  match state with
  | [h0; h1; h2; h3; h4; h5; h6; h7] =>
      (* Initialize working variables *)
      let init_state := [h0; h1; h2; h3; h4; h5; h6; h7] in

      (* Generate message schedule W[0..63] *)
      (* W[0..15] = block *)
      (* W[16..63] computed using message_schedule_word_spec *)
      let w := block in  (* Simplified - need full W generation *)

      (* Run 64 rounds *)
      (* For i = 0 to 63:
           state = sha256_round_spec(state ++ [W[i]; K[i]])
      *)
      let final_state := init_state in  (* Simplified - need iteration *)

      (* Add compressed chunk to current hash value *)
      match final_state with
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

(** ** Message Padding *)

(** SHA-256 padding specification.

    Input: message as list of bytes (8-bit values)
    Output: padded message as list of 32-bit words

    Padding rules:
    1. Append bit '1' (byte 0x80)
    2. Append zeros until length ≡ 448 (mod 512) bits
    3. Append original message length as 64-bit big-endian integer

    Result is multiple of 512 bits (16 words).
*)
Definition sha256_pad (msg : list Z) : list (list Z) :=
  (* Placeholder - full implementation needs:
     - Convert bytes to words
     - Add padding bits
     - Append length
     - Split into 512-bit blocks (16 words each)
  *)
  [].

(** ** Complete SHA-256 Hash *)

(** SHA-256 hash function specification.

    Input: message as list of bytes
    Output: 256-bit hash as list of 8 32-bit words

    Process:
    1. Pad message to multiple of 512 bits
    2. Initialize hash values to H₀
    3. For each 512-bit block:
       - Run compression function
       - Update hash values
    4. Output final hash values
*)
Definition sha256_hash (msg : list Z) : list Z :=
  (* Pad message *)
  let blocks := sha256_pad msg in

  (* Initialize hash *)
  let h := sha256_h0 in

  (* Process each block *)
  (* For each block in blocks:
       h = sha256_compress_block h block
  *)
  h.  (* Simplified - need fold over blocks *)

(** ** Properties of Constants *)

Lemma sha256_k_length : length sha256_k = 64%nat.
Proof. reflexivity. Qed.

Lemma sha256_h0_length : length sha256_h0 = 8%nat.
Proof. reflexivity. Qed.

Example first_k : nth 0 sha256_k 0 = 0x428a2f98.
Proof. reflexivity. Qed.

Example last_k : nth 63 sha256_k 0 = 0xc67178f2.
Proof. reflexivity. Qed.

Example h0_first : nth 0 sha256_h0 0 = 0x6a09e667.
Proof. reflexivity. Qed.

Example h0_last : nth 7 sha256_h0 0 = 0x5be0cd19.
Proof. reflexivity. Qed.

(** ** Specification Examples *)

Example sigma0_ex : sha256_sigma0_spec [123456] =
  [Z.lxor (Z.lxor (rotr32 123456 2) (rotr32 123456 13)) (rotr32 123456 22)].
Proof. reflexivity. Qed.

Example ch_ex : sha256_ch_spec [255; 170; 85] =
  [Z.lor (Z.land 255 170) (Z.land (Z.lxor 255 (2^32 - 1)) 85)].
Proof. reflexivity. Qed.

Example maj_ex : sha256_maj_spec [7; 5; 3] = [7].
Proof. reflexivity. Qed.

Example round_output_length :
  length (sha256_round_spec [0; 0; 0; 0; 0; 0; 0; 0; 0; 0]) = 8%nat.
Proof. reflexivity. Qed.

Example hash_output_length : length (sha256_hash []) = 8%nat.
Proof. reflexivity. Qed.

Close Scope Z_scope.
