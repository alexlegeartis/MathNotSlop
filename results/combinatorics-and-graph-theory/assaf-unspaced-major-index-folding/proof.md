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

Enumerate all $8!$ permutations and regard each permitted move $D_i^{(k)}$ ($2\le i\le7$) as an undirected edge for $k=3,4$. Starting with the singleton partition, merge the two blocks containing $w$ and $D_i^{(k)}w$ for every such edge. The resulting partition is exactly the equivalence-class partition: every merge is along an edge and every edge is included. For each permutation also check that the move is involutive and preserves $m_k$. For every block $B$ of the resulting partition form
$
 \bigl(\min_{\rm lex}B,\ |B|,\ |\{w\in B:d(w)=114\}|\bigr).
$
The block containing $23718654$ for $k=3$ gives $(|B|,m_3,|\{d=114\}|)=(599,16,7)$. Retaining exactly the blocks with $m_4=16$ for $k=4$ gives the sixteen rows of the displayed table. In particular only $(|B|,|\{d=114\}|)=(614,6)$ meets $|B|\ge599$.

# Related work and scope

Ye and Guo  have already refuted the fixed-spacer formulation of the conjecture. Their Remark on p. 5 explicitly leaves ordinary permutations untreated; this motivated the present test without spacers. The obstruction here also uses the inverse-descent multiplicity, not just class size. We make no claim to the first broader refutation or to any new result on Macdonald positivity. A current literature and catalogue search found no matching unspaced example.

## AI Usage

OpenAI Dot selected the ordinary-permutation problem after identifying the closer fixed-spacer result, developed the class-capacity argument, and implemented exact enumeration.

## AI Reviewers

Independent OpenAI Dot review checked the source equations and conditions, then reproduced the complete table using breadth-first search in a separate implementation.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
