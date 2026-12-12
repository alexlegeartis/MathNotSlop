"""Rebuild the three-dimensional Busemann counterexample, auditing its trust base."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
modules = ('Polynomials', 'Cells', 'Explicit', 'CellResult', 'Integrate', 'Zonal',
           'AreaIntegrand', 'Smooth', 'Geometry', 'Physical', 'Endpoint')
noncomputational = {'propext', 'Quot.sound', 'Classical.choice'}
computational = {f'BusemannCertificate.{n}._native.native_decide.ax_1_1' for n in
                 ('exact_quadrature', 'exact_replay', 'square_radius')}
endpoint = 'BusemannCertificate.busemann_counterexample'

with tempfile.TemporaryDirectory(prefix='busemann-lean-') as tmp:
    env = os.environ.copy()
    env['LEAN_PATH'] = tmp + os.pathsep + env.get('LEAN_PATH', '')
    for name in modules:
        source = root / (name + '.lean')
        if re.search(r'\b(sorry|admit|axiom)\b', source.read_text(encoding='utf-8')):
            raise RuntimeError(f'Placeholder or custom declaration: {source}')
        print(f'Checking {name}', flush=True)
        args = ['lean', '-j1', '--root=' + str(root),
                '-o', str(Path(tmp) / (name + '.olean')), str(source)]
        log = subprocess.check_output(args, cwd=root, env=env, text=True, stderr=subprocess.STDOUT)
        if re.search(r'sorryAx|declaration uses .sorry.', log):
            raise RuntimeError(log)
        print(log, end='', flush=True)
        found = False
        for theorem, dep in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", log, re.S):
            extra = {x.strip() for x in dep.split(',')} - noncomputational
            if extra - computational:
                raise RuntimeError(f'Unexpected trust base for {theorem}: {dep}')
            if theorem == endpoint:
                found = extra == computational
        if name == 'Endpoint' and not found:
            raise RuntimeError('No matching endpoint trust base was reported')
