"""Check all local sources afresh, then check the actual endpoint dependencies."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
ENDPOINTS = {
    "Katz.Twist.prescribed_ricci_flow",
    "Katz.Twist.half_turn_decay",
    "Katz.Twist.realization",
    "Katz.Twist.initial_geometry",
    "Katz.Twist.systole_estimate",
    "Katz.Twist.systole_derivative",
    "Katz.Twist.projects_onto",
    "Katz.Twist.cyclic_value",
    "Katz.Twist.normal_iff",
    "Katz.Twist.Up.holonomy",
    "Katz.Twist.Up.field_parallel",
    "Katz.Twist.rot_plane",
    "Katz.Twist.pole_geodesic",
    "Katz.Twist.vertical_le",
    "Katz.Twist.vertical_north",
    "Katz.Twist.mixed_zero",
    "Katz.Flow.Solution.taylor",
    "DifferentialGeometry.RicciFlow.ricci_flow_short_time_existence",
    "Katz.lifted_realization", "Katz.prescribed_angles", "Katz.extremal_gap",
    "Katz.length_realization", "Katz.length_derivative", "Katz.length_quadratic",
    "Katz.Lift.length_deficit", "Katz.sharp_length_bound",
    "Katz.variation_derivative", "Katz.tensor_derivative", "Katz.quadratic_estimate",
    "Katz.Lift.warp_critical", "Katz.Lift.return_block", "Katz.deck_isometry",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    os.chdir(ROOT)
    subprocess.run(["lean", "--version"], check=True)
    checked = set()
    sources = {p.stem: p for p in ROOT.glob("*.lean")}
    printed = {}
    with tempfile.TemporaryDirectory(prefix="katz-") as build:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([build, env.get("LEAN_PATH", "")])

        def check(name):
            if name in checked:
                return
            src = sources[name]
            text = src.read_text(encoding="utf-8")
            for dep in re.findall(r"^(?:public )?import (\w+)$", text, re.M):
                if dep in sources:
                    check(dep)
            if re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", text):
                raise RuntimeError(f"Unexpected proof shortcut in {src.name}")
            print(f"Checking {src.name}", flush=True)
            command = ["lean", "-t", "0", "--root=.", "-o", str(Path(build) / (name + ".olean")), src.name]
            result = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
                raise RuntimeError(f"Incomplete proof in {src.name}")
            for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", result.stdout, re.S):
                printed[decl] = {a.strip() for a in axioms.split(",")}
            checked.add(name)

        check("Katz")
    if checked != set(sources):
        raise RuntimeError(f"Unreferenced files: {set(sources) - checked}")
    if printed.keys() != ENDPOINTS or any(a - ALLOWED for a in printed.values()):
        raise RuntimeError(f"Unexpected endpoint dependency report: {printed}")
    print(f"Checked {len(checked)} modules and {len(printed)} dependency reports.")


if __name__ == "__main__":
    main()
