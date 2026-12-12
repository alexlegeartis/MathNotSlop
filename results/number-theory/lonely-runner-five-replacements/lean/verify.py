"""Clean build, followed by an explicit trust-base check."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
modules = ('LonelyRunnerCover', 'RealDistance', 'Family', 'PackedProof',
           'PackedInput', 'PackedLeaf', 'Concrete', 'Reduced',
           'NativeCore', 'AotEquivalence', 'AotEndpoint')
standard = {'propext', 'Quot.sound', 'Classical.choice'}
query = 'OSP.LonelyRunner.verified_five_replacements'

with tempfile.TemporaryDirectory(prefix='lonely-lean-') as tmp:
    cfile = Path(tmp) / 'NativeCore.c'
    shared = Path(tmp) / 'libNativeCore.so'
    env = os.environ.copy()
    env['LEAN_PATH'] = tmp + os.pathsep + env.get('LEAN_PATH', '')
    for name in modules:
        source = root / (name + '.lean')
        if re.search(r'\b(sorry|admit|axiom)\b', source.read_text(encoding='utf-8')):
            raise RuntimeError(f'Placeholder or custom declaration: {source}')
        print(f'Checking {name}', flush=True)
        args = ['lean', '-j1', '--root=' + str(root),
                '-o', str(Path(tmp) / (name + '.olean')), str(source)]
        if name == 'NativeCore':
            args[1:1] = ['-c', str(cfile)]
        if name == 'AotEndpoint':
            args[1:1] = [f'--plugin={shared}=initialize_NativeCore']
        log = subprocess.check_output(args, cwd=root, env=env, text=True, stderr=subprocess.STDOUT)
        if name == 'NativeCore':
            subprocess.check_call(['leanc', '-DLEAN_EXPORTING', '-O3', '-shared', '-fPIC',
                                   '-o', str(shared), str(cfile)], cwd=root, env=env)
        if re.search(r'sorryAx|declaration uses .sorry.', log):
            raise RuntimeError(log)
        print(log, end='', flush=True)
        for theorem, dep in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", log, re.S):
            extra = {x.strip() for x in dep.split(',')} - standard
            if theorem == query:
                if len(extra) != 1 or not next(iter(extra)).startswith(
                    'OSP.LonelyRunner.aot_closed_reduced_replay._native.native_decide.'
                ):
                    raise RuntimeError(f'Unexpected endpoint trust base: {dep}')
            elif extra:
                raise RuntimeError(f'Unexpected trust base for {theorem}: {dep}')
        if name == 'AotEndpoint' and query + "' depends on axioms:" not in log:
            raise RuntimeError('No endpoint axiom inventory reported')
