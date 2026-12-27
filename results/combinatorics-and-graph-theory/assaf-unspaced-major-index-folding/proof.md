# A counterexample to major-index folding without spacers (2008)

We refute the ordinary-permutation version of Assaf's Conjecture 5.7. For eight letters, a 3-equivalence class of size 599 and 3-major index 16 cannot inject into any single 4-equivalence class preserving inverse descents. The certificate is finite and reproducible. It does not use empty positions, unlike the closely related fixed-spacer counterexample of Ye and Guo.

# Obstruction

For a permutation $w$ of $[8]$, let $a<b<c$ be the positions of $i-1,i,i+1$, with $2\le i\le7$. The moves $D_i^{(k)}$ of Assaf , (19)–(21), fix $w$ when the middle position holds $i$. Otherwise they exchange the outside entries if $c-a>k$; if $c-a\le k$, they rotate the triple to move the entry $i$ from one extreme to the other. The $k$-classes are the connected components of these involutions. Define $$m_k(w)=\sum_{j=1}^{8-k}j\,1_{\{w_j>w_{j+k}\}}+
 \sum_{0<b-a<k}1_{\{w_a>w_b\}},
\quad
 d(w)=\sum_{j=1}^7 2^j1_{\{w^{-1}(j)>w^{-1}(j+1)\}}.$$ Both $m_k$ and the mask $d$ used below are integer-valued; the first is constant on a $k$-class. A bijection as conjectured preserves $d$, maps $m_3$ to $m_4$, and takes an entire 3-class injectively into one 4-class.

<div class="theorem">

There is no such bijection for $k=4$ on $S_8$.

</div>

<div class="proof">

*Proof.* The 3-class $C$ containing $23718654$ has size $599$, $m_3=16$, and exactly seven members with $d=114$. All 4-classes of major index 16 are listed in Table <a href="#tab" data-reference-type="ref" data-reference="tab">1</a>. Only one has at least 599 members, and it has only six members with mask 114. Thus class containment, major-index preservation, inverse-descent preservation, and injectivity are incompatible. ◻

</div>

<div id="tab">

| Representative | Size | Mask 114 | Representative | Size | Mask 114 |
|---------------:|-----:|---------:|---------------:|-----:|---------:|
|       12587643 |  614 |        6 |       13587246 |  134 |        0 |
|       15487362 |  517 |        7 |       16754328 |   99 |        2 |
|       23681754 |  258 |        1 |       24681357 |   14 |        0 |
|       26581473 |  258 |        3 |       26817543 |  204 |        3 |
|       27651438 |  573 |        7 |       32187654 |   28 |        0 |
|       34672851 |   64 |        0 |       35682471 |  251 |        1 |
|       43281765 |   14 |        0 |       45382761 |  289 |        5 |
|       54832716 |  113 |        1 |       65432187 |   20 |        0 |

All target classes of major index 16; representatives are lexicographic minima.

</div>

# Exact verification

The following dependency-free Python program enumerates all $8!$ permutations and all allowed edges. Each union joins exactly one edge; the final disjoint-set partition is therefore the reachability partition. The assertions certify the displayed obstruction, including involutivity and major-index invariance.

    from itertools import permutations
    from collections import defaultdict
    P = list(permutations(range(1,9)))
    ix = {w:i for i,w in enumerate(P)}
    def move(w,i,k):
        a,b,c = sorted(w.index(j) for j in (i-1,i,i+1))
        v = list(w)
        if w[b] == i: return w
        if c-a > k: v[a],v[c] = w[c],w[a]
        elif w[a] == i: v[a],v[b],v[c] = w[b],w[c],w[a]
        else: v[a],v[b],v[c] = w[c],w[a],w[b]
        return tuple(v)
    def maj(w,k):
        return sum(i+1 for i in range(8-k) if w[i]>w[i+k])+sum(
            w[i]>w[j] for i in range(8)
            for j in range(i+1,min(8,i+k)))
    def mask(w):
        return sum(1<<j for j in range(1,8)
                   if w.index(j)>w.index(j+1))
    def groups(k):
        par = list(range(len(P)))
        def find(a):
            while par[a]!=a:
                par[a] = par[par[a]]
                a = par[a]
            return a
        for a,w in enumerate(P):
            for i in range(2,8):
                v=move(w,i,k)
                assert move(v,i,k)==w and maj(v,k)==maj(w,k)
                par[find(a)]=find(ix[v])
        out=defaultdict(list)
        for a,w in enumerate(P): out[find(a)].append(w)
        return list(out.values())
    C=next(B for B in groups(3) if tuple(map(int,'23718654')) in B)
    assert (len(C),maj(C[0],3),sum(mask(w)==114 for w in C))==(599,16,7)
    rows=[]
    for B in sorted(groups(4),key=min):
        if maj(B[0],4)==16:
            rows.append((min(B),len(B),sum(mask(w)==114 for w in B)))
    assert len(rows)==16
    assert [(n,m) for _,n,m in rows if n>=599]==[(614,6)]

# Related work and scope

Ye and Guo  have already refuted the fixed-spacer formulation of the conjecture. Their Remark on p. 5 explicitly leaves ordinary permutations untreated; this motivated the present test without spacers. The obstruction here also uses the inverse-descent multiplicity, not just class size. We make no claim to the first broader refutation or to any new result on Macdonald positivity. A current literature and catalogue search found no matching unspaced example.

## AI Usage

OpenAI Dot selected the ordinary-permutation problem after identifying the closer fixed-spacer result, developed the class-capacity argument, and implemented exact enumeration.

## AI Reviewers

Independent OpenAI Dot review checked the source equations and conditions, then reproduced the complete table using breadth-first search in a separate implementation.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
