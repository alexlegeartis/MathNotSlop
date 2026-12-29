# The multiplicity of the Laplacian eigenvalue four on finite grids (2011)

Alexey Kravatskiy

## The question

For positive integers $n,d$, let $P_n$ be the path on $n$ vertices and $G=P_n^{\square d}$ its $d$-fold Cartesian product. Write $m_G(4)$ for the multiplicity of the eigenvalue 4 of the combinatorial Laplacian $D-A$.

Saito and Woei [Saito and Woei (2011), equation (15), p. 90](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1743-06.pdf#page=14) posed the multiplicity problem for higher-dimensional equal-sided grids. Nakatsukasa, Saito and Woei [Nakatsukasa, Saito and Woei (2013), equation (8.20), p. 3245; 2011 preprint equation (19)](https://doi.org/10.1016/j.laa.2012.12.012) repeated it, giving the known values zero for $d=1$ and $n-1$ for $d=2$. They use the tensor products of the path eigenvectors; the indices are the canonical representatives $0,\ldots,n-1$, not frequencies of a cycle graph.

**Theorem.** For all positive integers $n,d$,
$$
 m_G(4)=\binom d2(n-1)+
 \binom d3\bigl(3\mathbf1_{6\mid n}+6\mathbf1_{15\mid n}\bigr)
 +\binom d4\mathbf1_{3\mid n}.
$$
A binomial coefficient is zero when its lower index exceeds $d$.

## Proof

The product eigenbasis used by Saito and Woei, and attributed there to Burden and Hedstrom [Burden and Hedstrom (1972)](https://doi.org/10.1007/BF01932957), has one eigenvector for each ordered index tuple $j_i\in\{0,\ldots,n-1\}$, with eigenvalue $4\sum_i\sin^2(\pi j_i/(2n))$. Equivalently, this follows from the path eigenvalues $2-2\cos(\pi j/n)$, which are distinct for $0\le j<n$, and the Kronecker-sum property of the graph Laplacian under Cartesian products. The multiplicity is therefore exactly the number of ordered tuples satisfying
$$
 \sum_i\sin^2\frac{\pi j_i}{2n}=1.
$$
Use $s$ for the number of positive indices. The cases $s=0,1$ are impossible since each summand is strictly below one.

Let $\zeta=e^{2\pi i/(2n)}$ and average algebraic identities over the Galois group of $\mathbb Q(\zeta)$. If $0<j<n$, the order $q$ of $\zeta^j$ is at least three. As $\zeta^j$ ranges over its conjugates, each primitive $q$-th root is visited equally often: the reduction map of unit groups modulo $2n$ to modulo $q\mid 2n$ is onto (by the Chinese remainder theorem on prime powers). The sum of the primitive $q$-th roots is $\mu(q)$, by Möbius inversion of the sum of all roots of unity of a given order. Thus the normalized trace of $\cos(\pi j/n)=(\zeta^j+\zeta^{-j})/2$ is
$$
 t(q)=\frac{\mu(q)}{\varphi(q)}.
$$
For $q\ge3$, $\varphi(q)$ is positive and even (pair each unit with its negative), so $t(q)\le1/2$. The trace of the positive-index sine-square is $(1-t(q))/2\ge1/4$. Since the sum is the rational number one, its normalized trace is itself; hence $s\le4$.

For $s=2$, the identity $\sin^2 a+\sin^2 b=1$ with $a,b\in(0,\pi/2)$ implies $\sin b=\cos a=\sin(\pi/2-a)$, so $a+b=\pi/2$ and the two positive indices add to $n$. There are $n-1$ ordered possibilities on any chosen two-element support, reproducing the source's known two-dimensional answer.

For $s=4$, each normalized trace of a sine-square must equal $1/4$, so all corresponding $t(q)=1/2$. The only such order is $q=6$. Indeed, $\mu(q)=1$ and $\varphi(q)=2$. More generally when $\mu(q)=1$, $q$ is squarefree with an even number of prime factors and $\varphi(q)=\prod_{p\mid q}(p-1)$. For totient 2, the odd-prime factors must consist exactly of 3, and the even parity forces the factor 2, giving $q=6$. For totient 4, the odd-prime factors must consist exactly of 5 (there cannot be two distinct odd primes each with $p-1=2$); parity forces 2, giving $q=10$. The restriction $0<j<n$ puts the angle of $\zeta^j$ in $(0,\pi)$; for $q=6$ the unique primitive angle there is $\pi/3$, yielding $j=n/3$. Consequently all four indices equal $n/3$, possible exactly if $3\mid n$. This tuple works since each sine-square is $1/4$.

For $s=3$, the traced identity becomes $\sum_{i=1}^{3}t(q_i)=1$. At least one $t(q_i)=1/2$: otherwise each positive $t(q_i)\le1/4$, and their sum could not exceed $3/4$. The corresponding index is $n/3$. The other two traces sum to $1/2$. If at least one of these two is nonpositive, the upper bound $1/2$ forces the pair to be $0,1/2$. If both are positive and neither equals $1/2$, then both are at most $1/4$, forcing equality at $1/4$. A positive trace equal to $1/2$ in this latter pair would leave a zero trace, already covered. These exhaust all cases.

In the first case, two indices equal $n/3$, and the actual unaveraged sine-square identity forces the remaining sine-square to equal $1/2$, or equivalently its angle in the cosine equation to equal $\pi/2$. Hence the third index is $n/2$. Conversely $(n/3,n/3,n/2)$ works exactly when $6\mid n$, and gives three distinct orderings on a fixed support. The zero trace requirement is met because the order of the third root is 4.

In the second case the two remaining orders are both $q=10$, by the totient classification above. The only possible angles in $(0,\pi)$ are $\pi/5$ and $3\pi/5$, with indices $n/5$ and $3n/5$. Their cosine values are distinct by strict monotonicity of cosine on $(0,\pi)$, and their sum is $1/2$ because the sum of all four primitive tenth roots equals $\mu(10)=1$. The actual cosine equation for three nonzero indices is $\sum_i\cos(\pi j_i/n)=1$. After removing the first cosine $1/2$, the remaining two must sum to $1/2$, so they must be different (twice either value is unequal to their sum). Thus the indices are exactly $(n/3,n/5,3n/5)$, up to ordering. This works exactly when $15\mid n$, and all six orderings are distinct. The two three-coordinate families are disjoint, even if both divisibility conditions hold.

Selecting the supports in $\binom ds$ ways and adding these mutually exclusive counts gives the formula. When $n=1$ no positive index exists and all terms vanish; when $d=1$ no support of size at least two exists. $\square$

## Related results

The classical product spectrum and the two-dimensional value are already in [Saito and Woei (2011)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1743-06.pdf#page=14); [Nakatsukasa, Saito and Woei (2013)](https://doi.org/10.1016/j.laa.2012.12.012). In his account of these results [Saito, Scientific Contributions](https://www.math.ucdavis.edu/~saito/contrib/), Saito reports discussing the problem with Terence Tao in June 2012 and Greg Kuperberg's suggestion that Euler's totient function might be relevant. The trace argument uses that suggestion to bound the number of positive indices in any dimension.

Theorem 7 of Conway and Jones [Conway and Jones (1976)](https://doi.org/10.4064/aa-30-3-229-240) classifies minimal rational relations among small sets of cosines. More recently, Xue [Xue (2026), Proposition 2.12](https://arxiv.org/abs/2607.20907v1) gives the exact two-angle representations of $1/2$: the angle pairs in $[0,\pi]$ are $\{0,2\pi/3\}$, $\{\pi/5,3\pi/5\}$, and $\{\pi/2,\pi/3\}$. After the trace has identified the first $\pi/3$ in the three-coordinate case, this classification supplies the same two admissible remaining pairs. The argument above gives a direct proof and also bounds the support and counts all ordered tuples. Xue's graph applications concern cyclic Cayley graphs rather than the finite Cartesian path grids considered here.

## AI Usage

OpenAI Dot developed the proof.

## AI Reviewers

Two independent OpenAI Dot research agents checked the source question, the cyclotomic trace classification, the support counts and earlier related results. The second performed a blinded review of the same proof.
