"""Rebuild the citation statistics from a complete checkout and its matching site catalogue."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', type=Path, default=here.parents[1])
parser.add_argument('--catalogue', type=Path, required=True, help='catalogue.json from the matching website snapshot')
parser.add_argument('--output', type=Path, default=here)
args = parser.parse_args()
with tempfile.TemporaryDirectory(prefix='slop-citations-') as name:
    subprocess.run([sys.executable, str(here/'extract.py'), '--repo', str(args.repo), '--catalogue', str(args.catalogue), '--workdir', name], check=True)
    subprocess.run([sys.executable, str(here/'aggregate.py'), '--workdir', name, '--output', str(args.output)], check=True)
