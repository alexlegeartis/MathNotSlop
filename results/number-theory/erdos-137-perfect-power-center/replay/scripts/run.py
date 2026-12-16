"""Compile frozen sources and create fresh receipts outside the frozen data directory."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from os import environ
from shlex import split
from subprocess import run
from tempfile import TemporaryDirectory

from verify import ROOT, PROOFSETS, manifest

def call(cmd):
    p=run(cmd,capture_output=True,check=True)
    if p.stderr: raise RuntimeError((cmd,p.stderr.decode()))
    assert p.stdout.endswith(b'\n')
    return p.stdout

def build(name,out):
    target=out/name
    cmd=split(environ.get('CXX','g++'))+['-std=gnu++17','-O3','-Wall','-Wextra',
         str(ROOT/'src'/f'{name}.cpp'),'-lgmpxx','-lgmp','-o',str(target)]
    run(cmd,check=True)
    return target

def lattice(name,binary,out,jobs):
    rows=manifest(name)
    def rerun(row):
        a,b=row
        return f'{a}-{b}.log\n'.encode()+call([str(binary),'132',str(a),str(b)])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        with (out/f'{name}.logs').open('wb') as target:
            for i,result in enumerate(pool.map(rerun,rows),1):
                target.write(result)
                if i==len(rows) or i%10==0:print(name,i,len(rows),flush=True)

def direct(binary,out):
    for method in ('fast','referee'):
        lines=call([str(binary),method])
        (out/f'direct-{method}.log').write_bytes(lines)
        print(lines.decode().splitlines()[-2:],flush=True)

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('task',choices=('smoke','direct','lattices','all'))
    ap.add_argument('--out',type=Path,default=Path('rerun'))
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--only',choices=PROOFSETS,default=None,help='optional one lattice branch')
    a=ap.parse_args()
    if a.jobs<1:ap.error('--jobs must be positive')
    if a.only and a.task!='lattices':ap.error('--only is for lattices')
    out=a.out.resolve()
    if ROOT/'data'==out or ROOT/'data' in out.parents:
        ap.error('choose an output directory other than the frozen data directory')
    if a.task!='smoke':out.mkdir(parents=True,exist_ok=True)
    branches=(a.only,) if a.only else PROOFSETS
    with TemporaryDirectory(prefix='erdos137-build-') as t:
        b=Path(t)
        if a.task in ('direct','all'):
            direct(build('direct_tail',b),out)
        if a.task in ('smoke','lattices','all'):
            for k in branches:
                binary=build(k.replace('-','_'),b)
                if a.task=='smoke':
                    sample=call([str(binary),'36','5','5'])
                    hit=b'hit 0 5 1431125 3 86\n'
                    assert (hit in sample)==k.startswith('missing'),(k,sample)
                    print(k,'PASS at the 36-bit parity-coverage witness')
                else:
                    lattice(k,binary,out,a.jobs)
        if a.task=='smoke':build('direct_tail',b)

if __name__=='__main__':main()
