#!/usr/bin/env python3
"""
Extract Rust code from Coq pretty-printed output.

Usage:
    python extract_gadget.py <gadget_var_name> <output_file>

Example:
    python extract_gadget.py xor_code ../rust/src/generated/gadgets/xor.rs
"""

import sys
import subprocess
import os
import re

def extract_gadget(var_name: str, output_file: str):
    """Extract a single gadget's code and write to file."""

    script_dir = os.path.dirname(os.path.abspath(__file__))
    project_root = os.path.dirname(script_dir)
    coq_dir = os.path.join(project_root, "coq")

    # Create temporary extraction file
    extract_file = os.path.join(coq_dir, "theories/Synthesis/_Extract.v")

    with open(extract_file, 'w') as f:
        f.write(f"""Require Import String.
From ZkirCrypto.Synthesis Require Import PrettyPrint ExtractAll.
Open Scope string_scope.
Eval vm_compute in {var_name}.
""")

    try:
        # Run coqc and capture output
        result = subprocess.run(
            ["coqc", "-R", "theories", "ZkirCrypto", extract_file],
            capture_output=True,
            text=True,
            cwd=coq_dir
        )

        output = result.stdout + result.stderr

        # Parse the string from Coq output
        # Format: = "..." : string
        match = re.search(r'=\s*"(.*?)"\s*:\s*string', output, re.DOTALL)

        if match:
            code = match.group(1)
            # Unescape the string
            code = code.replace('\\n', '\n')
            code = code.replace('\\"', '"')

            # Ensure output directory exists
            os.makedirs(os.path.dirname(output_file), exist_ok=True)

            with open(output_file, 'w') as f:
                f.write(code)

            print(f"Extracted {var_name} -> {output_file}")
            return True
        else:
            print(f"Failed to extract {var_name}")
            print("Coq output:")
            print(output[:2000])
            return False

    finally:
        # Cleanup
        for ext in ['', 'o', '.glob']:
            try:
                os.remove(extract_file.replace('.v', ext) if ext else extract_file)
            except FileNotFoundError:
                pass


def main():
    if len(sys.argv) < 3:
        print("Usage: extract_gadget.py <var_name> <output_file>")
        print("Example: extract_gadget.py xor_code ../rust/src/generated/gadgets/xor.rs")
        sys.exit(1)

    var_name = sys.argv[1]
    output_file = sys.argv[2]

    # Make output path absolute if relative
    if not os.path.isabs(output_file):
        script_dir = os.path.dirname(os.path.abspath(__file__))
        project_root = os.path.dirname(script_dir)
        output_file = os.path.join(project_root, output_file)

    success = extract_gadget(var_name, output_file)
    sys.exit(0 if success else 1)


if __name__ == "__main__":
    main()
