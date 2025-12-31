#!/bin/bash
# Generate Rust code from Rocq/Coq proofs
#
# This script extracts generated Rust code from the Coq PrettyPrint module
# and writes it to the appropriate files in rust/src/generated/

set -e

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(dirname "$SCRIPT_DIR")"
COQ_DIR="$PROJECT_ROOT/coq"
RUST_GEN_DIR="$PROJECT_ROOT/rust/src/generated/gadgets"

echo "==> Generating Rust code from Rocq proofs..."

# Ensure output directories exist
mkdir -p "$RUST_GEN_DIR"

# Create a temporary Coq file that extracts each gadget
EXTRACT_FILE="$COQ_DIR/theories/Synthesis/_Extract.v"

cat > "$EXTRACT_FILE" << 'EOF'
(** Extraction helper - prints gadget code *)
Require Import String.
From ZkirCrypto.Synthesis Require Import PrettyPrint ExtractAll.
Open Scope string_scope.

(* Print each gadget's code *)
Eval vm_compute in xor_code.
EOF

cd "$COQ_DIR"

# Function to extract a single gadget's code
extract_gadget() {
    local gadget_name="$1"
    local output_file="$2"
    local var_name="$3"

    # Create extraction file
    cat > "$EXTRACT_FILE" << EOFCOQ
Require Import String.
From ZkirCrypto.Synthesis Require Import PrettyPrint ExtractAll.
Open Scope string_scope.
Eval vm_compute in ${var_name}.
EOFCOQ

    echo "Extracting $gadget_name..."

    # Run coqc and capture the output
    output=$(coqc -R theories ZkirCrypto "$EXTRACT_FILE" 2>&1 | \
        sed -n '/^     = "/,/^     : string$/p' | \
        sed '1s/^     = "//; $s/"$//' | \
        sed 's/^     //g' | \
        tr -d '\n' | \
        sed 's/\\n/\n/g')

    if [ -n "$output" ]; then
        echo "$output" > "$output_file"
        echo "  -> $output_file"
    else
        echo "  Warning: No output for $gadget_name"
    fi
}

# Extract all gadgets
extract_gadget "XOR" "$RUST_GEN_DIR/xor.rs" "xor_code"
extract_gadget "AND" "$RUST_GEN_DIR/and_gate.rs" "and_code"
extract_gadget "OR" "$RUST_GEN_DIR/or_gate.rs" "or_code"
extract_gadget "NOT" "$RUST_GEN_DIR/not_gate.rs" "not_code"
extract_gadget "XOR3" "$RUST_GEN_DIR/xor3.rs" "xor3_code"
extract_gadget "ADD32" "$RUST_GEN_DIR/add32.rs" "add32_code"

# Rotation gadgets
extract_gadget "ROTR2" "$RUST_GEN_DIR/rotr2.rs" "rotr2_code"
extract_gadget "ROTR6" "$RUST_GEN_DIR/rotr6.rs" "rotr6_code"
extract_gadget "ROTR7" "$RUST_GEN_DIR/rotr7.rs" "rotr7_code"
extract_gadget "ROTR11" "$RUST_GEN_DIR/rotr11.rs" "rotr11_code"
extract_gadget "ROTR13" "$RUST_GEN_DIR/rotr13.rs" "rotr13_code"
extract_gadget "ROTR17" "$RUST_GEN_DIR/rotr17.rs" "rotr17_code"
extract_gadget "ROTR18" "$RUST_GEN_DIR/rotr18.rs" "rotr18_code"
extract_gadget "ROTR19" "$RUST_GEN_DIR/rotr19.rs" "rotr19_code"
extract_gadget "ROTR22" "$RUST_GEN_DIR/rotr22.rs" "rotr22_code"
extract_gadget "ROTR25" "$RUST_GEN_DIR/rotr25.rs" "rotr25_code"

# Shift gadgets
extract_gadget "SHR3" "$RUST_GEN_DIR/shr3.rs" "shr3_code"
extract_gadget "SHR10" "$RUST_GEN_DIR/shr10.rs" "shr10_code"

# Generate mod.rs
extract_gadget "mod.rs" "$RUST_GEN_DIR/mod.rs" "gen_mod_rs"

# Cleanup
rm -f "$EXTRACT_FILE" "${EXTRACT_FILE}o" "${EXTRACT_FILE%.v}.glob"

echo "==> Done! Generated files in $RUST_GEN_DIR"
