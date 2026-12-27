"""Replay all local modules from source and check the four printed axiom lists."""
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
sources = {p.stem: p for p in sorted(root.glob("*.lean"))}
endpoints = ("six", "seven", "universal_seven", "problem_10_5")
standard = {"propext", "Classical.choice", "Quot.sound"}
graph = TopologicalSorter()
for name, src in sources.items():
    text = src.read_text(encoding="utf-8")
    if re.search(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by)\b", text):
        raise SystemExit(f"Unexpected declaration or placeholder in {src.name}")
    graph.add(name, *re.findall(r"^import (\w+)$", text, re.M))
graph.prepare()

with tempfile.TemporaryDirectory(prefix="soifer-seven-") as build:
    env = os.environ.copy()
    env["LEAN_PATH"] = build + os.pathsep + env.get("LEAN_PATH", "")

    def verify(name):
        print("Checking", sources[name].name, flush=True)
        result = subprocess.run(
            ["lean", "-j1", "--root=" + str(root), "-o",
             str(Path(build) / (name + ".olean")), str(sources[name])],
            cwd=root, env=env, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
            raise RuntimeError(f"Placeholder in {name}")
        if name == "Soifer":
            for theorem in endpoints:
                found = re.search(
                    rf"'Soifer\.{theorem}' depends on axioms: \[(.*?)\]",
                    result.stdout,
                )
                if not found or set(found[1].split(", ")) != standard:
                    raise RuntimeError(f"Unexpected axiom report for {theorem}")

    with ThreadPoolExecutor(max_workers=int(os.getenv("SOIFER_JOBS", "2"))) as pool:
        while graph.is_active():
            ready = graph.get_ready()
            list(pool.map(verify, ready))
            graph.done(*ready)
    if "Soifer" not in sources:
        raise RuntimeError("Missing Soifer.lean")
    print(f"Checked {len(sources)} modules and {len(endpoints)} endpoints.")
