"""Rebuild the Erdős 945 certificate and check the final axiom inventory."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

modules = (
    "Sieve", "Labels", "Dictionary", "Pattern", "Allocation",
    "EndpointFinite", "Inversion", "PrimeAsympt", "PartitionRate",
    "PoolRate", "Endpoint",
)
root = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix="erdos945-lean-") as build:
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(
        path for path in (build, env.get("LEAN_PATH", "")) if path
    )
    for module in modules:
        print(f"Checking {module}", flush=True)
        args = [
            "lean", f"--root={root}", "-o", str(Path(build) / f"{module}.olean"),
            str(root / f"{module}.lean"),
        ]
        run = subprocess.run(args, env=env, text=True, capture_output=True)
        print(run.stdout, end="", flush=True)
        if run.stderr:
            print(run.stderr, end="", flush=True)
        run.check_returncode()
        if module == "Endpoint":
            match = re.search(r"'Erdos945\.erdos945_lower_bound' depends on axioms: \[(.*?)\]",
                              run.stdout, re.S)
            expected = {"propext", "Classical.choice", "Quot.sound"}
            if not match or {name.strip() for name in match[1].split(",")} != expected:
                raise RuntimeError("Unexpected endpoint axiom inventory")
