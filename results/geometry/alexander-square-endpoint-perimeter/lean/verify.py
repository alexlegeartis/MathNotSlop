"""Rebuild the Alexander square-source certificate and check the final axiom inventory."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

modules = (
    "SineBounds", "Numeric", "Shape", "Differential", "Envelope", "ScalarEndpoint",
    "CapGeometry", "ArcEnvelope", "EndpointGeometry", "CapPerimeter",
    "LabelledEndpoint", "SingleSite", "Finish",
)
root = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix="alexander-lean-") as build:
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
        endpoints = {"LabelledEndpoint": "labelled_three_rows", "Finish": "labelled_single_site"}
        if module in endpoints:
            name = re.escape("Alexander." + endpoints[module])
            match = re.search(rf"'{name}' depends on axioms: \[(.*?)\]", run.stdout, re.S)
            expected = {"propext", "Classical.choice", "Quot.sound"}
            if not match or {name.strip() for name in match[1].split(",")} != expected:
                raise RuntimeError("Unexpected endpoint axiom inventory")
