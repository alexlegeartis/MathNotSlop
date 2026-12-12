"""Clean theorem rebuild and exact Pell replay."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
done: set[str] = set()
ax = {"propext", "Classical.choice", "Quot.sound"}
endpoints = {
    "Endpoint": ("hilbert_eisenstein_criterion", "no_congruence_of_zero_residue"),
    "Leopoldt": ("exists_congruence_iff_residue",),
    "Exception": ("exceptional_small_weight_integral", "exceptional_minimum_from_exact_order"),
    "Standard": ("standard_cyclotomic",),
}

with tempfile.TemporaryDirectory(prefix="hilbert-eisenstein-") as build:
    env = dict(os.environ)
    env["LEAN_PATH"] = build + os.pathsep + env.get("LEAN_PATH", "")

    def verify(module: str) -> None:
        if module in done:
            return
        src = root / (module + ".lean")
        content = src.read_text(encoding="utf-8")
        for dep in re.findall(r"^import (\w+)$", content, re.M):
            if (root / (dep + ".lean")).is_file():
                verify(dep)
        if re.search(r"\b(?:sorry|admit|axiom)\b", content):
            raise RuntimeError(f"Untrusted declaration or placeholder in {src.name}")
        print("Checking", src.name, flush=True)
        cmd = ["lean", "-j1", "--root=" + str(root), "-o",
               str(Path(build) / (module + ".olean")), str(src)]
        log = subprocess.check_output(cmd, cwd=root, env=env, text=True,
                                      stderr=subprocess.STDOUT)
        if re.search(r"sorryAx|declaration uses 'sorry'", log):
            raise RuntimeError(log)
        for endpoint in endpoints.get(module, ()):
            match = re.search(
                rf"'EisensteinCongruence\.{endpoint}' depends on axioms: \[(.*?)\]",
                log,
            )
            if not match or set(match.group(1).split(", ")) - ax:
                raise RuntimeError(log)
        if module == "PellReplay":
            if "(4453237, 24634175695078206642754831852, 28540459419470447329097039604)" not in log:
                raise RuntimeError(log)
        print(log, end="", flush=True)
        done.add(module)

    verify("Standard")
    verify("PellReplay")
    print(f"Verified the criterion, consequences and Pell replay across {len(done)} Lean modules.")
