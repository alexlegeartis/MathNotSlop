# Martin–Pomerance 2010/2011: Large sets without infinite primitive subsets

## Exact original
Greg Martin and Carl Pomerance, *Primitive sets with large counting functions*, manuscript 26 October 2010; Publ. Math. Debrecen 79 (2011), 521–530. Author PDF https://math.dartmouth.edu/~carlp/primitivefinal.pdf#page=4 and journal PDF https://publi.math.unideb.hu/paper/1619/download/#page=4. On manuscript p4 (printed p524), immediately after Theorem 2, the authors explicitly ask if a set A with divergent reciprocal sum can be constructed such that every primitive subset of A has relative density zero in A. The preceding theorem additionally has zero natural density and convergent sum 1/(a log a), which are maintained below. No explicit growth lower bound in literal question. The new statement addresses even consistently large counting functions, the paper's surrounding theme, and all primitive subsets are finite rather than merely zero relative density. No monetary prize.

## Result
Let g:[e^e,∞)→[1,∞) be nondecreasing, tending to infinity, and
\[
\int_{e^e}^\infty \frac{dx}{x\log x\,g(x)}<\infty.
\]
There exists A⊂N_{≥2} of asymptotic density zero such that
(i) every primitive subset of A is finite;
(ii) \(\sum_{a\in A}1/(a\log a)<\infty\);
(iii) \(A(x)\ge x/(4g(x))\) for all sufficiently large x.
If additionally \(\int^\infty dx/(xg(x))=\infty\), then \(\sum_{a\in A}1/a=\infty\).
In particular \(g(x)=\log x\) or \(g(x)=(\log\log x)^2\) satisfies both integral hypotheses. The first integral condition is necessary for (ii)+(iii) by partial summation; no regularity or slow variation assumption needed beyond monotonicity.

## Proof
For j≥1, let r_j=max{r≥1:r!≤2^j}; define
\[
m_j=r_j!\left\lceil2^j/r_j!\right\rceil,\qquad 2^j\le m_j\le2^{j+1}.
\]
Thus every fixed positive integer d divides every sufficiently late m_j. Put F(t)=g(exp(exp t)) for t≥1; it is nondecreasing and unbounded and ∫_1^∞dt/F(t)<∞. Define
\[
T_{j+1}=\max(1,\sup\{t\ge1:F(t)<2^{j+1}\}),\quad
Y_j=\exp(\exp T_{j+1}),
\]
with T=1 for an empty set. These are finite real cutoffs. The interval {t:F(t)<2^{j+1}} differs from [1,T_{j+1}) by at most endpoints. Tonelli and a geometric sum give
\[
\sum_{j\ge1}\frac{T_{j+1}}{2^j}
=\sum_{j\ge1}2^{-j}+\int_1^\infty
\sum_{j:\,2^{j+1}>F(t)}2^{-j}\,dt
\le 1+4\int_1^\infty \frac{dt}{F(t)}<\infty.
\]
This handles discontinuities and simultaneous thresholds.

Let \(\mathcal S(Y)=\{n\ge1:\text{every prime divisor of }n\text{ is}\le Y\}\), including n=1, and set
\[
A_j=m_j\mathcal S(Y_j),\qquad A=\bigcup_{j\ge1} A_j.
\]
All A_j have finite prime support (fixed m_j as well as primes ≤Y_j). In a fixed finite prime support, divisibility corresponds to coordinatewise comparison of finitely many nonnegative exponents. Dickson's lemma says every set of pairwise incomparable vectors is finite. Elementary proof: any infinite sequence of nonnegative integers has an infinite nondecreasing subsequence (some value repeats infinitely, or choose successively strictly larger values). Iterating through finitely many coordinates produces two comparable exponent vectors.

Suppose S is primitive. Pick a∈S if nonempty, and take J with a|m_j for all j>J. Every element of A_j, j>J, is therefore a multiple of a. Primitivity forces S⊂{a}∪⋃_{j≤J}A_j; each intersection S∩A_j finite by Dickson. Hence S finite, as claimed. This is stronger than both absolute reciprocal convergence and zero relative density.

Each fixed A_j(x)=O_j((1+log x)^{k_j}), where k_j is the number of primes in its support: exponents are individually ≤log x/log2. For every fixed J,
\[
A(x)\le\sum_{j\le J}A_j(x)+\sum_{j>J}\lfloor x/m_j\rfloor
\le o_J(x)+x\sum_{j>J}2^{-j}.
\]
Divide by x, take limsup then J→∞. Natural density zero.

Weighted sum: for m=m_j≥2 and Y=Y_j≥e^e, split S(Y) into n≤Y and n>Y. Since \(1/(u\log(mu))\) decreases,
\[
\begin{aligned}
\sum_{a\in A_j}\frac1{a\log a}
&=\frac1m\sum_{n\in\mathcal S(Y)}\frac1{n\log(mn)}\\
&\le\frac1m\left[\frac1{\log m}+\int_1^Y\frac{du}{u\log(mu)}
+\frac1{\log Y}\prod_{p\le Y}(1-1/p)^{-1}\right]\\
&\le\frac{C(1+\log\log Y)}m.
\end{aligned}
\]
The last step uses Mertens' classical product bound ∏_{p≤Y}(1−1/p)^{-1}=O(log Y) and the displayed integral \(\log(1+\log Y/\log m)\le C+\log\log Y\). Sum j, using m_j≥2^j and loglog Y_j=T_{j+1}; overlaps can only improve the upper bound. Thus (ii).

For all large x choose j≥1 with \(2^j\le g(x)<2^{j+1}\). Then \(x\le Y_j\), so every positive multiple m_j n≤x has \(n≤Y_j\) and belongs to A_j. Hence \(A(x)\ge\lfloor x/m_j\rfloor\). If x/m_j≥2, this is at least x/(2m_j)≥x/(4g(x)). If x/m_j<2 then x/(4g(x))≤1, and A(x)≥1 for all sufficiently large x (fixed element of A_1). The bound follows in both cases. Finally,
\[
\sum_{a\in A}\frac1a=\int_1^\infty\frac{A(x)}{x^2}\,dx
\]
as nonnegative extended sums, so the additional reciprocal integral condition proves divergence. In particular g=(loglog x)^2 yields ∫ dx/(x log x g)=∫dt/t²<∞ and ∫ dx/(xg)=∞. No special-case or numerical assumption.

Necessity of first integral condition for weighted convergence and this counting lower bound follows from partial summation:
\(\sum_{a\ge2}1/(a\log a)=\int_2^\infty A(t)[1/(t²\log t)+1/(t²(\log t)^2)]dt\), allowing infinity. Thus the growth side has the optimal integrability requirement. No claim of an exact asymptotic \(A(x)\sim Cx/g(x)\); only the lower envelope.


## Attribution and review
Research led by OpenAI Dot. Independent Dot mathematical review passed all displayed arguments and primary scope. Classical Dickson and Mertens credited. No human or Lean certification, no cash claim. No exact contemporary prior found in checked sources.

## Related Work
Martin–Pomerance (2011), Theorem 2, already construct a sparse set of divergent reciprocal sum with every primitive subset having convergent reciprocal sum. The stronger relative-density question remains their stated question; Dickson and Mertens are classical ingredients of the present construction.
