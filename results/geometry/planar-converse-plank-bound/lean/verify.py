from pathlib import Path
import re
import subprocess
import tempfile

source = Path(__file__).with_name("PlanarConversePlank.lean").resolve()
with tempfile.TemporaryDirectory() as work:
    p = subprocess.run(["lean", "-o", str(Path(work) / "check.olean"), str(source)],
                       cwd=source.parent, check=True, text=True, capture_output=True)
print(p.stdout, end="")
for name in ("translates_cover_disk", "psi_exists"):
    check = re.search(r"'ConversePlank\." + name + r"' depends on axioms: \[(.*?)\]", p.stdout)
    assert check and set(check.group(1).split(", ")) == {"propext", "Classical.choice", "Quot.sound"}, name
