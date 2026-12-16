"""Check exact bounds, receipts, candidate reconstructions and the four domain manifests."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import isqrt
from sys import argv
import direct_receipts as direct

ROOT=Path(__file__).resolve().parents[1]
D=ROOT/'data' if len(argv)==1 else Path(argv[1])
PROOFSETS=('ordinary-low','missing-low','ordinary-high','missing-high')
H=1<<132

def manifest(k):
    rows=[]
    lo=2 if k.endswith('low') else 4098
    while lo<(4098 if k.endswith('low') else 400000):
        hi=min(4097,lo+max(1,isqrt(lo)//2)-1) if k.endswith('low') else lo+4095
        rows.append((lo,hi));lo=hi+1
    assert rows[-1][1]==(4097 if k.endswith('low') else 401409)
    suffix='low' if k.endswith('low') else 'high'
    inp=(ROOT/'ranges'/f'{suffix}.tsv').read_text()
    assert rows==[tuple(map(int,l.split())) for l in inp.splitlines()]
    return rows

def lattice(k):
    rows=manifest(k)
    lines=iter((D/f'{k}.logs').read_text().splitlines())
    ctr=Counter(); found=set()
    for lo,hi in rows:
        assert next(lines)==f'{lo}-{hi}.log'
        hits=Counter()
        while True:
            text=next(lines).split()
            if text[0]=='done':break
            assert text[0]=='hit' and len(text)==6
            mode,b,n,t,s=map(int,text[1:])
            assert mode in (0,1,2) and lo<=b<=hi and b%2
            assert all(b%(p*p) for p in range(2,isqrt(b)+1))
            assert min(t,s)>0 and n>1 and n%2
            assert n*b**3<=H and n%b**3==0 and isqrt(n//b**3)**2==n//b**3
            cap=H//b**3+1
            M=t*t*s**3
            if mode==0:
                assert b%4==n%4==1 and t%2 and s%4==2 and 4*(n+1)==M
            elif mode==1:
                assert b%4==n%4==3 and n%16!=7 and n+1==4*M
            else:
                assert b%8==7 and n%16==7 and t%4==s%4==2 and 4*(n+1)==M
            if k.startswith('missing'):
                assert mode==0 and t**5<=4*cap
            elif mode==0:
                # The old impossible even-t branch cannot emit this mode.
                assert s**5<=4*cap
            else:
                assert min(t,s)**5<=(cap//4 if mode==1 else 4*cap)
            hits[mode]+=1;found.add(n)
        assert text[:4]==['done','132',str(lo),str(hi)] and len(text)==10
        forms,shorts,visits,raw,total=map(int,text[4:9])
        assert min(forms,shorts,visits,raw,total)>=0
        assert total==sum(hits.values()) and raw>=total
        ctr.update(dict(forms=forms,shorts=shorts,visits=visits,raw=raw,hits=total))
        ct=0
        for j in range(3):
            mode,i,form,nshort,nhit=next(lines).split()
            assert mode=='mode' and int(i)==j and int(nhit)==hits[j]
            assert int(form)>=0 and int(nshort)>=0
            if k.startswith('missing') and j!=0:
                assert (int(form),int(nshort),int(nhit))==(0,0,0)
            ct+=int(nshort)
        assert ct==shorts
    assert next(lines,None) is None
    print(k,len(rows),rows[0][0],rows[-1][1],dict(ctr),len(found),'distinct retained centers')
    return found

if __name__=='__main__':
    assert len(argv)<=2
    assert 9*2908167**6<H<=9*2908168**6
    if D==ROOT/'data':
        sums=(ROOT/'SHA256SUMS').read_text().splitlines()
        entries={p.relative_to(ROOT).as_posix() for d in ('src','scripts','data','ranges') for p in (ROOT/d).rglob('*')
                 if p.is_file() and '__pycache__' not in p.parts}|{'README.md','replay.py','low-prefilters.md'}
        assert {line.split('  ',1)[1] for line in sums}==entries
        for l in sums:
            hashval,name=l.split('  ',1)
            assert sha256((ROOT/name).read_bytes()).hexdigest()==hashval,name
    results={k:lattice(k) for k in PROOFSETS}
    assert not results['ordinary-high'] and not results['missing-high']
    ledger={}
    for l in (ROOT/'data'/'low-witnesses.tsv').read_text().splitlines():
        n,p=map(int,l.split());assert n not in ledger;ledger[n]=p
        assert p>2 and p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
        assert (n-1)%p==0 and (n-1)%(p*p)!=0
    assert set(ledger)==results['ordinary-low']|results['missing-low']
    app=direct.check(D/'direct-fast.log','fast')
    assert app==direct.check(D/'direct-referee.log','referee')
    assert not app[-1]
    print('direct',app[1],len(direct.expected),'rows')
    print('PASS: complete four lattice receipts and both independent direct tail receipts; zero counterexamples')
