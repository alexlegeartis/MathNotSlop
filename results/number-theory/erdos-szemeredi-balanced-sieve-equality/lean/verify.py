"""Compile the single-file proof and check the two theorem axiom reports."""
from pathlib import Path
import re
import subprocess

proof = Path(__file__).with_name("ErdosSzemerediBalancedSieve.lean")
run = subprocess.run(["lean", str(proof)], text=True, capture_output=True)
print(run.stdout, end="")
print(run.stderr, end="")
run.check_returncode()
expected = {"propext", "Classical.choice", "Quot.sound"}
for theorem in ("moving_balanced_sharpness", "fixed_balanced_sharpness"):
    name = re.escape(f"BalancedPrimeMass.{theorem}")
    match = re.search(rf"'{name}' depends on axioms: \[(.*?)\]", run.stdout)
    if not match or {s.strip() for s in match[1].split(",")} != expected:
        raise RuntimeError(f"Unexpected axiom inventory for {theorem}")
