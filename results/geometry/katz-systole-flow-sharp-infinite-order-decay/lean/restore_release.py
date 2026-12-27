"""Optionally restore only the v1.0.0 build artifacts used by this package.

Run after Lake has checked out the pinned dependencies. Provide a directory
with the four upstream release parts. This program never fetches the parts.
It uses Lake's ordinary Mathlib cache for the separate Mathlib dependency.
"""
from pathlib import Path
import argparse
import hashlib
import re
import shutil
import subprocess
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parent
DG = ROOT / ".lake/packages/DifferentialGeometry"
PIN = "260d78bde1734eea2c25ed8b015c254d680f481f"
SHA256 = (
    "4d3458fca9676a882af5301f4e62a6e283aff44b35ac273d8fb47a6c9d1869f3",
    "220a6fad4315e6fbd3c9330792f7965adfcba57c58f1d01b6d9b18bbd35338f2",
    "570b81af049f3ce1a65ad932816a2fff406129f19f74047565f0847c46be49e6",
    "cfe8882fc2f3c94e6257c38a01cfef133fdeb2293a8a66e7ffd72ec2634034bc",
)
IMPORT = re.compile(r"^(?:(?:public|meta|private) +)*import +(?:all +)?([\w.]+)", re.M)


def closure():
    todo = list(ROOT.glob("*.lean"))
    upstream, mathlib = set(), set()
    while todo:
        for name in IMPORT.findall(todo.pop().read_text(encoding="utf-8")):
            if name.startswith("Mathlib."):
                mathlib.add(name)
            if name.startswith("DifferentialGeometry.") and name not in upstream:
                upstream.add(name)
                todo.append(DG / (name.replace(".", "/") + ".lean"))
    return {name.replace(".", "/") for name in upstream}, sorted(mathlib)


def extract(stream, wanted):
    base = (DG / ".lake/build").resolve()
    prefixes = (".lake/build/ir/", ".lake/build/lib/lean/")
    count = 0
    with tarfile.open(fileobj=stream, mode="r|", bufsize=128 * 1024) as archive:
        for member in archive:
            if not member.isfile() or not member.name.startswith(prefixes):
                continue
            stem = member.name
            for prefix in prefixes:
                stem = stem.removeprefix(prefix)
            if stem.split(".", 1)[0] not in wanted:
                continue
            target = DG / member.name
            if not target.resolve().is_relative_to(base):
                raise ValueError(f"Bad cache entry {member.name}")
            if target.exists():
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            with archive.extractfile(member) as src, tempfile.NamedTemporaryFile(
                dir=target.parent
            ) as tmp:
                shutil.copyfileobj(src, tmp)
                tmp.flush()
                target.hardlink_to(tmp.name)
            count += 1
    print(f"Restored {count} files from DifferentialGeometry v1.0.0.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parts", type=Path, help="directory with the split .tar.zst archive")
    args = parser.parse_args()
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=DG, text=True).strip()
    if rev != PIN:
        raise RuntimeError(f"Expected {PIN}. Found {rev}.")
    parts = []
    for i, digest in enumerate(SHA256):
        part = (args.parts / f"differential-geometry-v1.0.0-build.tar.zst.part0{i}").resolve()
        with part.open("rb") as src:
            if hashlib.file_digest(src, "sha256").hexdigest() != digest:
                raise ValueError(f"Checksum mismatch for {part}")
        parts.append(part)
        print(f"Checked {part.name}.", flush=True)
    wanted, mathlib = closure()
    print(f"{len(wanted)} upstream modules and {len(mathlib)} Mathlib imports.", flush=True)
    subprocess.run(["lake", "exe", "cache", "get", *mathlib], cwd=ROOT, check=True)
    with subprocess.Popen(["cat", *parts], stdout=subprocess.PIPE) as joined:
        with subprocess.Popen(["zstd", "-dc"], stdin=joined.stdout, stdout=subprocess.PIPE) as dec:
            joined.stdout.close()
            extract(dec.stdout, wanted)
            # Drain any padding after the tar end marker before checking zstd.
            while dec.stdout.read(1024 * 1024):
                pass
            if dec.wait() or joined.wait():
                raise RuntimeError("Archive extraction failed")
    missing = [m for m in wanted if not (DG / ".lake/build/lib/lean" / (m + ".olean")).is_file()]
    if missing:
        raise RuntimeError(f"Missing artifacts, including {missing[:3]}")


if __name__ == "__main__":
    main()
