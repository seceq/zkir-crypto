#!/usr/bin/env python3
"""
Generate all Rust code from Coq gadgets.

Usage:
    python generate_all.py
"""

import os
import sys
import subprocess

# Add scripts directory to path
script_dir = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, script_dir)

from extract_gadget import extract_gadget

# Gadgets to extract
GADGETS = [
    # Basic bitwise
    ("xor_code", "rust/src/generated/gadgets/xor.rs"),
    ("and_code", "rust/src/generated/gadgets/and_gate.rs"),
    ("or_code", "rust/src/generated/gadgets/or_gate.rs"),
    ("not_code", "rust/src/generated/gadgets/not_gate.rs"),
    ("xor3_code", "rust/src/generated/gadgets/xor3.rs"),

    # Arithmetic
    ("add32_code", "rust/src/generated/gadgets/add32.rs"),

    # Rotations
    ("rotr2_code", "rust/src/generated/gadgets/rotr2.rs"),
    ("rotr6_code", "rust/src/generated/gadgets/rotr6.rs"),
    ("rotr7_code", "rust/src/generated/gadgets/rotr7.rs"),
    ("rotr11_code", "rust/src/generated/gadgets/rotr11.rs"),
    ("rotr13_code", "rust/src/generated/gadgets/rotr13.rs"),
    ("rotr17_code", "rust/src/generated/gadgets/rotr17.rs"),
    ("rotr18_code", "rust/src/generated/gadgets/rotr18.rs"),
    ("rotr19_code", "rust/src/generated/gadgets/rotr19.rs"),
    ("rotr22_code", "rust/src/generated/gadgets/rotr22.rs"),
    ("rotr25_code", "rust/src/generated/gadgets/rotr25.rs"),

    # Shifts
    ("shr3_code", "rust/src/generated/gadgets/shr3.rs"),
    ("shr10_code", "rust/src/generated/gadgets/shr10.rs"),

    # SHA-256 gadgets
    ("sha256_ch_code", "rust/src/generated/gadgets/sha256_ch.rs"),
    ("sha256_maj_code", "rust/src/generated/gadgets/sha256_maj.rs"),
    ("sha256_sigma0_code", "rust/src/generated/gadgets/sha256_sigma0.rs"),
    ("sha256_sigma1_code", "rust/src/generated/gadgets/sha256_sigma1.rs"),
    ("sha256_sigma0_lower_code", "rust/src/generated/gadgets/sha256_sigma0_lower.rs"),
    ("sha256_sigma1_lower_code", "rust/src/generated/gadgets/sha256_sigma1_lower.rs"),
    ("sha256_round_code", "rust/src/generated/gadgets/sha256_round.rs"),
    ("sha256_message_schedule_code", "rust/src/generated/gadgets/sha256_message_schedule.rs"),

    # mod.rs
    ("gen_mod_rs", "rust/src/generated/gadgets/mod.rs"),
]


def main():
    project_root = os.path.dirname(script_dir)

    print("==> Generating Rust code from Rocq proofs...")

    success_count = 0
    fail_count = 0

    for var_name, rel_path in GADGETS:
        output_file = os.path.join(project_root, rel_path)

        try:
            if extract_gadget(var_name, output_file):
                success_count += 1
            else:
                fail_count += 1
        except Exception as e:
            print(f"Error extracting {var_name}: {e}")
            fail_count += 1

    print()
    print(f"==> Done! Extracted {success_count} gadgets, {fail_count} failures")

    return 0 if fail_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
