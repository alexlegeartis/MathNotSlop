"""Rebuild every source module and validate the printed endpoint dependencies."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
done: set[str] = set()

with tempfile.TemporaryDirectory(prefix="gardner-lean-") as build:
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
        if module == "Gardner":
            for endpoint in ("gardner_counterexample", "dimension_five_test"):
                match = re.search(
                    rf"'GardnerSection\.{endpoint}' depends on axioms: \[(.*?)\]",
                    log,
                )
                if not match or set(match.group(1).split(", ")) - {
                    "propext", "Classical.choice", "Quot.sound"
                }:
                    raise RuntimeError(log)
        print(log, end="", flush=True)
        done.add(module)

    verify("Gardner")
    print(f"Verified the published endpoint across {len(done)} Lean modules.")
