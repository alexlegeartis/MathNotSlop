# Closed Determinant Enumeration of 321-Avoiding Comb Extensions (2016)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1710

Alexey Kravatskiy

Research led by OpenAI Dot

First published 26 December 2026; revised 31 December 2026.

## Abstract

We prove a uniform enumeration formula that answers Defant's general closed-form question (2016) for the two families of naturally labeled comb posets. A canonical decomposition of a 321-avoiding permutation reduces its linear-extension constraints to monotone position bounds. The classical lattice-path determinant evaluates each contribution, giving a nonrecursive finite sum of binomial determinants for every naturally labeled poset. For the separate fixed-tooth-length growth question, we obtain the exact exponential growth rate $27/4$ when the tooth length is two.

## The question

For positive integers $s,t$, a comb consists of an ordered spine of $s$ roots, with an ordered tooth of $t$ vertices including each root. The alpha labeling numbers tooth levels from left to right, then the next level. The beta labeling numbers each whole tooth successively. These are Yakoubov's two families ([Yakoubov, §4, Definitions 3–4, p. 253](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2015/0006/0001/JOC-2015-0006-0001-a013.pdf#page=5)). Defant asks:

> "is there a reasonably nice closed formula for $A_{321}(K^\alpha_{s,t})$ or $A_{321}(K^\beta_{s,t})$ for general $s,t$?"
>
> [Defant, §4, preprint p. 17 (2016).](https://arxiv.org/pdf/1608.03951v1#page=17)

The first preprint, entitled *Some poset pattern-avoidance problems posed by Yakoubov*, also asks for the growth rate of the alpha count at each fixed $t\ge2$. The published article ([Defant](https://doi.org/10.4310/joc.2018.v9.n2.a2)) gives the exact two-row alpha characterization, growth bounds, and a recursive beta enumeration (Theorems 3.3–3.5). Our enumeration formula extends the two-class encoding of his Lemma 3.2 and Theorem 3.3: the additional constraint is the rank of each lower cover in the complementary value class.

## A uniform determinant formula

Let $P$ be a poset on $[N]=\{1,\ldots,N\}$, naturally labeled in the sense that $a<_P b$ implies $a<b$. Write $\operatorname{Par}(b)$ for the set of lower covers of $b$. For $W=\{w_1<\cdots<w_k\}\subseteq[N]$ set 

$$
\begin{aligned}
u_j&=w_j-1-j,\\
b_j&=\max\bigl(\{0\}\cup\{a-|W\cap[a]|:a\in\operatorname{Par}(w_j)\setminus W\}\bigr),\\
\ell_j&=\max_{h\le j}b_h.
\end{aligned}
$$

Define $D_P(W)=0$ if some $\ell_j>u_j$, and otherwise put 

$$
D_P(W)=\det_{1\le i,j\le k}\binom{u_i-\ell_j+1}{j-i+1}\tag{1}
$$

Use the ordinary counting convention: a binomial coefficient is zero if its lower index is negative or exceeds the nonnegative top, and a negative top with a positive lower index also contributes zero. If the lower index is zero, then $j=i-1$ and feasibility and monotonicity imply $\ell_j\le\ell_i\le u_i$, so the top is nonnegative. The empty determinant is one.

**Theorem 1.** The number of 321-avoiding linear extensions of $P$ is 

$$
A_{321}(P)=\sum_{W\subseteq[N]}D_P(W)\tag{2}
$$

*Proof.* For a 321-avoiding permutation let $W$ be its values other than right-to-left minima. They occur in increasing order: any descent among them followed by a smaller later value of the second would form 321. The complement also occurs in increasing order. Every value $w\in W$ has all preceding values smaller than $w$ (otherwise a larger preceding value, $w$, and a smaller later value form 321), and at least one smaller value lies later. Its position $i$ thus satisfies $i<w$. Conversely $i<w$ implies by the pigeonhole principle that a smaller value occurs later. Hence $W$ is precisely the set of values at strict excedance positions.

Conversely, fix $W$ and $i_1<\cdots<i_k$ with $i_j<w_j$. Place $w_j$ at $i_j$ and fill the remaining positions with the complementary values in order. This avoids 321, being the union of two increasing subsequences. Each $W$ value has a smaller later value. A complementary value cannot have a smaller later complementary value; if it has a smaller later $W$ value, that value's own smaller later value gives 321, again impossible. Thus this is a bijection for fixed $W$.

For a cover $a<_P b$, one has $a<b$. The cover holds automatically when both labels are in the same class. If $a\in W$ and $b\notin W$, it holds since $b$ cannot have the smaller $a$ later. Only $a\notin W,b=w_j\in W$ needs a constraint. There are exactly $i_j-j$ complementary values before $w_j$, namely the smallest such values. The rank of $a$ in the complementary class, counted from one, is $a-|W\cap[a]|$. The cover is therefore respected exactly when 

$$
i_j-j\ge a-|W\cap[a]|\tag{3}
$$

All covers suffice, since each comparison in a finite poset is a chain of covers. Setting $x_j=i_j-j$ gives a nondecreasing nonnegative integer array. The strict-excedance constraints are $x_j\le u_j$, and (3) gives $x_j\ge b_j$, equivalent for a nondecreasing array to $x_j\ge\ell_j$. Hence the remaining count is that of nondecreasing integer arrays 

$$
\ell_j\le x_j\le u_j,\qquad x_1\le\cdots\le x_k\tag{4}
$$

Both barriers are nondecreasing: the lower one is a prefix maximum, and $w_j<w_{j+1}$ gives $w_j-j\le w_{j+1}-(j+1)$. The upper bound guarantees every $i_j$ is in $[N]$. Conversely (4) gives strictly increasing positions $i_j=j+x_j$ with all the required conditions. Infeasibility means there are no arrays.

For feasible barriers with $k>0$, every array in (4) is the sequence of heights of the horizontal steps of the unique north-east lattice path from $(0,\ell_1)$ to $(k,u_k)$. The vertical runs before, between and after horizontal steps are determined uniquely and are nonnegative by the barriers and monotonicity. Conversely any such path defines exactly that array. The classical Kreweras formula, as stated and proved by Krattenthaler ([Theorem 10.7.1, Eq. (10.41), p. 614](https://www.mat.univie.ac.at/~kratt/artikel/encylatt.pdf#page=26)), counts these paths by (1); its hypotheses are precisely the nondecreasing integral barriers with upper at least lower. Summing the disjoint canonical classes, including the empty class, proves (2). ◻

## The two comb labelings

The generating comparisons are consecutive roots along the spine and consecutive levels within each tooth. The sole lower cover of label $b>1$ is 

$$
p_\alpha(b)=\begin{cases}b-1&2\le b\le s,\\b-s&b>s,\end{cases}
\qquad
p_\beta(b)=\begin{cases}b-t&b\equiv1\pmod t,\\b-1&\text{otherwise}.\end{cases}
$$

Label 1 has no lower cover. The coordinate descriptions of the labelings give these formulas directly, and the generating comparisons are indeed covers since each label except 1 has only one parent. In alpha every smaller label precedes a spine value $b\le s$, so such a value cannot belong to $W$. Thus the alpha sum may be restricted to $W\subseteq\{s+1,\ldots,st\}$. In beta we sum over all $W$, with parent rank determined by the formula above. This is a finite nonrecursive sum of explicit determinants, not a closed product or a polynomial-time algorithm. Defant's beta recursion may be faster for some parameters.

## Exact exponential growth for alpha combs with two rows

**Theorem 2.** For $a_s=A_{321}(K^\alpha_{s,2})$, 

$$
\lim_{s\to\infty}a_s^{1/s}=\frac{27}{4}.
$$

*Proof.* The identity permutation is a valid extension, so $a_s\ge1$. Here we use zero-based labels, positions and increasing-array indices. A selected value has relative top-row label $v\in\{0,\ldots,s-1\}$, so its actual label is $s+v$. Its parent is $v$ and all selected labels lie in the top row. Thus its complementary rank, counted from one, is $v+1$. The preceding encoding gives Defant's exact two-row characterization ([Defant, Theorem 3.3](https://arxiv.org/pdf/1608.03951v1#page=9)) in the form 

$$
v_j+j+1\le i_j<s+v_j,\qquad j=0,\ldots,k-1\tag{5}
$$

Both arrays strictly increase. In one-based notation the condition is $v_j+j\le i_j\le s+v_j-1$. Conversely, any such pair produces the unique valid extension. For longer teeth, the analogous sufficient bound $w_j-s+j\le i_j$ need not be necessary: the one-based alpha extension $124365$ for $s=2,t=3$ violates it at $w_2=6$, $i_2=5$. The exact constraint is (3).

For the known Defant upper bound, ignore the conditions in (5) but keep equal cardinalities of selected value and position sets. Inject each pair $(V,I)$, with $V\subseteq\{0,\ldots,s-1\}$, $I\subseteq\{0,\ldots,2s-1\}$ and $|V|=|I|$, into an $s$-element subset of a disjoint union of an $s$-element set and a $2s$-element set, by taking the complement of $V$ in the first component and $I$ in the second. The pair is recoverable from the two components, so 

$$
a_s\le\binom{3s}{s}\tag{6}
$$

This is the Vandermonde bound in Defant's Theorem 3.4.

For a lower bound fix an integer $B\ge1$ and choose a positive integer $L$ divisible by three such that $(B+3)L\le s$. Write $k=2L/3$ for the quota per block (thus $Bk$ labels are selected in total). Use $B$ consecutive $L$-element blocks of relative top-row labels and $B$ corresponding $2L$-element blocks of positions, shifting the entire position range by $2L$. Within each label block independently choose a $k$-subset, and within each position block independently choose a $k$-subset. Sort each chosen subset increasingly, and concatenate blocks. For the $h$-th block ($h=0,\ldots,B-1$), the indices, labels and positions obey 

$$
\begin{aligned}
hk\le j&<(h+1)k,\\
hL\le v_j&<(h+1)L,\\
2L+2hL\le i_j&<2L+2(h+1)L.
\end{aligned}
$$

Since $k\le L$, 

$$
v_j+j+1\le hL+hk+L+k-1<2(h+1)L\le i_j.
$$

Also $i_j-v_j<(h+4)L\le(B+3)L\le s$. The labels are below $s$ and positions below $2s$. Thus the shift separates the blocks sufficiently to enforce (5), and all independent choices yield distinct extensions: the canonical labels and their positions recover each chosen subset. In particular with $k=2L/3$, 

$$
a_s\ge\left[\binom{L}{2L/3}\binom{2L}{2L/3}\right]^B\tag{7}
$$

The same construction works for any integer quota $0\le k\le L$.

For completeness the binomial asymptotic follows without Stirling. Let $E_n=\log(n!)-n\log n+n$ for $n\ge1$. Then 

$$
E_{n+1}-E_n=1-n\log(1+1/n).
$$

The elementary inequalities $1/(n+1)\le\log(1+1/n)\le1/n$ imply 

$$
0\le E_{n+1}-E_n\le\log(1+1/n).
$$

Since $E_1=1$, summation gives $0\le E_n\le1+\log n$, hence $E_n/n\to0$. For fixed positive integers $a,b$, the factorial identity for binomial coefficients now gives 

$$
\begin{split}
\lim_{r\to\infty}\frac1r\log\binom{(a+b)r}{ar}
&=(a+b)\log(a+b)\\
&\quad-a\log a-b\log b.
\end{split}\tag{8}
$$

Indeed, substitute $\log(n!)=n\log n-n+E_n$ for each of the three factorials. The terms involving $\log r$ and the linear terms cancel, while $E_{ar}/r\to0$, and similarly for the other two arguments.

Set $C=\log(27/4)=3\log3-2\log2$. Equations (8) with $(a,b)=(1,2)$ and (6) give $\limsup s^{-1}\log a_s\le C$. For fixed $B$, take $r=\lfloor s/(3(B+3))\rfloor$ and $L=3r$ in (7) for sufficiently large $s$. The two binomial factors have logarithmic rates $C$ and $2C$ per $r$, by (8) with $(a,b)=(2,1)$ and $(2,4)$ respectively. Thus 

$$
\frac1{3r}\log\left[\binom{3r}{2r}\binom{6r}{2r}\right]\longrightarrow C.
$$

Since $3r/s\to1/(B+3)$, (7) implies $\liminf s^{-1}\log a_s\ge BC/(B+3)$. Letting $B\to\infty$ gives the matching lower bound. Exponentiating proves the theorem. ◻

Defant's Theorem 3.4 proves existence of the two-row growth limit and bounds it between $3+2\sqrt2$ and $27/4$; the new lower bound reaches his upper bound. His simultaneous 231/321 avoidance result (Theorem 3.7 and Corollary 3.1) is distinct. The sequences [A234282](https://oeis.org/A234282) ($t=2$) and [A234283](https://oeis.org/A234283) ($t=3$) are recorded in the OEIS. We do not resolve the growth question for $t>2$.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/78b7e24ef93697fadc2a8682b8f82d8d65c9e4bf/results/combinatorics-and-graph-theory/defant-yakoubov-comb-321-determinant-enumeration/lean) verifies both theorems, including the comb specializations. The sole additional mathematical input for Theorem 1 is the classical Kreweras determinant for feasible nonempty barriers, in the precise form of Krattenthaler's Theorem 10.7.1 ([Theorem 10.7.1](https://www.mat.univie.ac.at/~kratt/artikel/encylatt.pdf#page=26)), applied in the proof above. Empty and infeasible cases are handled directly. Theorem 2 needs no additional mathematical input beyond Lean's mathematical library.

## AI Usage

OpenAI Dot developed and formalized the enumeration and growth proofs, including the synchronized blocks and factorial estimate.

## AI Reviewers

Separate AI reviewers checked the original and revised proofs, the sources and the external inputs. The second reviewer also rebuilt the Lean modules.

## Revision history

Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics-and-graph-theory/defant-yakoubov-comb-321-determinant-enumeration/note.pdf), the growth proof uses simpler synchronized blocks and a logarithmic factorial estimate in place of Stirling. The enumeration argument, both conclusions and their scopes are unchanged.

## References

1. Colin Defant. Poset pattern-avoidance problems posed by Yakoubov. *Journal of Combinatorics*, 9(2):233–257, 2018.  
   [doi:10.4310/joc.2018.v9.n2.a2](https://doi.org/10.4310/joc.2018.v9.n2.a2) · [arXiv:1608.03951v1](https://arxiv.org/abs/1608.03951v1)
2. Christian Krattenthaler. Lattice path enumeration. In Miklós Bóna, editor, *Handbook of Enumerative Combinatorics*, pages 589–678. CRC Press, 2015.  
   [doi:10.1201/b18255-16](https://doi.org/10.1201/b18255-16) · [arXiv:1503.05930v3](https://arxiv.org/abs/1503.05930v3)
3. Sophia Yakoubov. Pattern avoidance in extensions of comb-like posets. *Journal of Combinatorics*, 6(1–2):249–272, 2015.  
   [doi:10.4310/joc.2015.v6.n1.a13](https://doi.org/10.4310/joc.2015.v6.n1.a13) · [arXiv:1310.2979v3](https://arxiv.org/abs/1310.2979v3)
