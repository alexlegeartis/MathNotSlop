"""Rebuild the certificate into a fresh directory and check endpoint axioms."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

modules = (
    "Frame", "ColorCharge", "RadiusLower", "MatrixBridge", "Endpoint",
    "WeightedPerfect", "Neighborhoods", "Cycle", "OddCycle",
)
endpoints = {
    "WeightedPerfect": ("locally_perfect_renyi",),
    "Neighborhoods": ("triangle_free_locally_perfect", "line_graph_locally_perfect"),
    "OddCycle": ("cycle_fractional_packing",),
}
root = Path(__file__).resolve().parent
expected = {"propext", "Classical.choice", "Quot.sound"}
with tempfile.TemporaryDirectory(prefix="renyi-lean-") as build:
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (build, env.get("LEAN_PATH"))))
    for module in modules:
        print(f"Checking {module}", flush=True)
        run = subprocess.run(
            ["lean", f"--root={root}", "-o", str(Path(build) / f"{module}.olean"),
             str(root / f"{module}.lean")], env=env, text=True, capture_output=True)
        print(run.stdout, end="", flush=True)
        if run.stderr:
            print(run.stderr, end="", flush=True)
        run.check_returncode()
        for theorem in endpoints.get(module, ()):
            name = re.escape("LocalRenyi." + theorem)
            match = re.search(rf"'{name}' depends on axioms: \[(.*?)\]", run.stdout)
            if not match or {name.strip() for name in match[1].split(",")} != expected:
                raise RuntimeError(f"Unexpected axiom inventory for {theorem}")
