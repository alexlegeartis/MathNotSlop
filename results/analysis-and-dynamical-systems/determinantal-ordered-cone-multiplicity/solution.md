# Phase Multiplicity under Finite Exhaustion of an Ordered Cone

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We give a spectral criterion for Question 9.6 of Lyons and Steif. The test uses a single Toeplitz operator on the positive cone, not a sequence of conditionings. For an archimedean ordering it reduces to convergence of a scalar series at each positive frequency of the symbol. We construct an example on the two-dimensional torus where both geometric means are positive but the two conditional limits differ. Thus deleting finite sets from a cone and translating the entire cone have different effects, even for an irrational ordering.

## 1. The question and the criterion

Let $\Pi$ be the strictly positive cone of a translation-invariant total order on $\mathbb Z^d$. Thus $\Pi+\Pi\subseteq\Pi$ and $\mathbb Z^d$ is the disjoint union of $\Pi,\{0\},-\Pi$. Put $e_k(x)=e^{2\pi i k\cdot x}$ and use normalized Haar measure on $\mathbb T^d$. Let $f:\mathbb T^d\to[0,1]$ be measurable and not almost everywhere constant. Write $p_f=\int f$. The stationary determinantal process with symbol $f$ has inclusion probabilities

$$
\Pr_f(X_i=1,\ i\in A)=\det(\widehat f(i-j))_{i,j\in A}
$$

for finite $A$. For any increasing exhaustion $\Pi_n\uparrow\Pi$ by finite sets put

$$
a(f)=\lim_n\Pr_f(X_0=1\mid X_i=1,\ i\in\Pi\setminus\Pi_n).
$$

Conditioning on an infinite set means taking the limit over finite subsets. By complementation, the corresponding limit with zeros instead of ones is $1-a(1-f)$. Lyons and Steif [1, Question 9.6] ask when these numbers differ. Their Theorem 8.9 concerns translated cones, a different exhaustion.

Let $P_+$ project onto the strictly positive frequencies in $L^2(\mathbb T^d)$, and let $C_f=P_+M_fP_+$ act on this subspace, where $M_f$ is multiplication by $f$. In the character basis this is the matrix $(\widehat f(i-j))_{i,j\in\Pi}$. Call a trigonometric polynomial $P$ with frequencies in $\Pi$ admissible if

$$
\mathcal E_f(P):=\sum_{n=0}^\infty
       \langle (I-C_f)^n P,P\rangle<\infty .
$$

The terms are nonnegative. Write $\mathcal D_f$ for these polynomials and $D_f$ for their closure in ordinary, unweighted $L^2$. Set $\operatorname{GM}(f)=\exp\int\log f$, allowing zero.

**Theorem 1.** The two limits agree if and only if, for both $w=f$ and $w=1-f$,

$$
\operatorname{GM}(w)>0\qquad\text{and}\qquad P_+ w\in D_w .
$$

If $\operatorname{GM}(f)=0$, then $a(f)=0$. Otherwise, with $\phi$ the analytic spectral factor of $f$ for this order,

$$
a(f)=p_f-\operatorname{dist}_{L^2}(P_+\phi,D_f)^2 .
$$

For constant symbols strictly between zero and one the two limits trivially agree. At the deterministic endpoints one of the two conditioning events is impossible.

**Theorem 2.** Suppose the order is archimedean: for any $r,s>0$ some integer $n$ satisfies $nr>s$. For each $w=f,1-f$ the condition $P_+w\in D_w$ is equivalent to

$$
\sum_{n=0}^\infty [(I-C_w)^n]_{kk}<\infty
 \quad\text{for each } k\in\Pi\text{ with }\widehat w(k)\ne0.
$$

The indices with a converging series form an initial segment of $\Pi$.

On the line with positive geometric mean, $P_+ (\bar\phi\,\cdot)$ on the first $k$ positive modes is triangular with nonzero diagonal, so every index passes the test, recovering [1, Theorem 8.3]. Section 3 also treats nonarchimedean orders. Section 4 shows why geometric means alone no longer suffice.

## 2. The prediction space

We use the Helson–Lowdenslager prediction theorem [2], as in [1, proof of Theorem 5.11] and [3, Section 5]: for every nonnegative integrable $w$,

$$
\inf_{P}\int|1-P|^2 w=\operatorname{GM}(w),
$$

over polynomials with frequencies in $\Pi$. Call functions analytic if all frequencies are nonnegative, and anti-analytic if all are nonpositive. In particular, if $h\in L^2$ is analytic with nonzero mean, applying the formula to $|h|^2$ gives $\operatorname{GM}(|h|^2)\ge|\widehat h(0)|^2$: the mean of $(1-P)h$ is unchanged.

**Lemma 3.** In $L^2(f)=L^2(\mathbb T^d,f\,dx)$, let $U$ be the closed span of those $u$ for which $P_+(fu)$ is a trigonometric polynomial. Then $a(f)$ is the squared norm of the projection of $1$ onto $U$.

*Proof.* For finite $A\subseteq\Pi$ the conditional probability given all ones on $A$ is a ratio of Gram determinants, hence the squared distance from $1$ to the span of $e_k$, $k\in A$, in $L^2(f)$. The denominator is positive since $f$ is positive on a set of positive measure and nonzero trigonometric polynomials are nonzero almost everywhere, by repeated one-variable slicing. Passing to the closed span for $A=\Pi\setminus\Pi_n$ gives the infinite conditioning. Its orthogonal complement consists of $u$ with $P_+(fu)$ supported on $\Pi_n$. These complements increase to a dense union in $U$. The claim follows from convergence of projections. □

If $\operatorname{GM}(f)=0$, every such $u$ has $\int fu=0$. Otherwise $fu$ has a largest nonzero Fourier index $k\ge0$, as its strictly positive support is finite. Then $h=e_k\overline{fu}$ is analytic in $L^2$ with nonzero mean, contradicting $\operatorname{GM}(|h|^2)=0$. Indeed, $|h|^2=f\cdot(f|u|^2)$, and the second factor is integrable. This proves the zero-mean assertion.

Suppose now $\operatorname{GM}(f)>0$. We recall the spectral factor construction to fix conventions. Let $r$ be the residual after projecting $1$ onto the closed positive-frequency span in $L^2(f)$, and put $c=\|r\|_{L^2(f)}=\sqrt{\operatorname{GM}(f)}$. Then $fr$ is anti-analytic. For every $k>0$, $e_k r$ is in the positive-frequency span and is orthogonal to $r$. Thus $f|r|^2=c^2$ almost everywhere, by Fourier uniqueness and conjugation. It follows that

$$
\phi=f\bar r/c,\qquad |\phi|^2=f,\qquad
 \widehat\phi(0)=c,\qquad 1/\phi=r/c .
$$

The analytic function $\phi$ is bounded, and $1/\phi$ is a limit of analytic polynomials in $L^2(f)$. We will use that a closed subspace invariant under nonpositive character shifts is invariant under every bounded anti-analytic multiplier: rectangular Fejér means of that multiplier are uniformly bounded and converge in $L^2$, so they converge strongly as multiplication operators by truncation.

**Lemma 4.** Multiplication by $\phi$ sends $U$ unitarily onto

$$
V=H_-\oplus D_f,\qquad H_-=\{v\in L^2:P_+v=0\}.
$$

*Proof.* Multiplication by $\phi$ is unitary from $L^2(f)$ onto $L^2$ since $f>0$ almost everywhere. Its image $W$ of $U$ is the closure of the $v$ for which $Tv=P_+(\bar\phi v)$ is a polynomial. Both $W$ and the space of such $v$ before closure are invariant under nonpositive character shifts, which can only discard positive frequencies or move them down. Also $H_-\subset W$.

We first show that a positive-frequency polynomial belongs to $\mathcal D_f$ precisely when it belongs to the range of $T$. Indeed $TT^*=C_f$. By the spectral theorem the series defining $\mathcal E_f(P)$ is the integral of $1/x$ against the spectral measure of $P$ for $C_f$, infinite for positive mass at zero. Thus finiteness is equivalent to $P\in\operatorname{ran} C_f^{1/2}=\operatorname{ran} T$, with actual ranges, by polar decomposition.

If $P=Tv$ is a polynomial, then $\bar\phi v\in W$ by multiplier invariance, so $P\in W$ after subtracting the nonpositive part. Thus $V\subseteq W$. Conversely $V$ too is invariant under nonpositive shifts: the positive part of a downward shift of $P=Tv$ is $T$ applied to the same shift of $v$ and is still a polynomial.

For $0<t<1$ let $\psi_t$ be the spectral factor constructed above for $f\vee t$. Its reciprocal is bounded and analytic, since convergence in $L^2(f\vee t)$ implies convergence in $L^2$. We have

$$
|\phi/\psi_t|\le1,\qquad
 \int\phi/\psi_t=\sqrt{\operatorname{GM}(f)/\operatorname{GM}(f\vee t)}
 \longrightarrow1 .
$$

The product mean factors by analyticity, and convergence follows from monotone convergence of the negative logarithms. Thus $\phi/\psi_t\to1$ in $L^2$ and the multipliers converge strongly. Whenever $Tv$ is a polynomial, $\bar\phi v\in V$ by the range criterion. Multiplying by $1/\bar\psi_t$ and taking the limit gives $v\in V$. Hence $W=V$. □

*Proof of Theorem 1.* Lemmas 3 and 4 give the distance formula by projecting $\phi$ onto $V$. We have $\phi\in V$ if and only if $f\in V$: multiply by $\bar\phi$ in one direction, and take the limit of $f/\bar\psi_t$ in the other. Consequently $a(f)=p_f$ precisely under the stated test for $f$. Since $a(f)\le p_f\le1-a(1-f)$, both tests are necessary and sufficient. □

## 3. Which frequencies need testing?

*Proof of Theorem 2.* The admissible polynomials are a vector space closed under downward shifts followed by $P_+$, by Lemma 4 when the geometric mean is positive. For zero geometric mean, the same range argument with $Tv=P_+(\sqrt f\,v)$ applies; no nonzero polynomial is in its range, since $\sqrt f\,v$ with a largest positive index would contradict the geometric-mean argument above.

If an admissible polynomial has largest frequency $k$, a shift down by $k-j$ followed by $P_+$ gives a polynomial with top frequency $j$ for each $0<j\le k$. For a monomial we are done. Otherwise, let $\delta>0$ be the gap between the two largest frequencies of the original polynomial. Each lower term in the shifted polynomial has index at most $j-\delta$. Iterating the same operation to eliminate the lower terms terminates in finitely many layers since $n\delta>k$ for some $n$. Thus every such $e_j$ is admissible. Hence $D_f$ is the coordinate space on the stated initial segment, proving the criterion. □

For a general order we give a further simplification. Let $\ell:\mathbb Z^d\to\mathbb R$ be any nonzero additive functional nonnegative on $\Pi$. Such an $\ell$ exists: each finite set of positive vectors admits a strictly positive linear functional by separation, since a convex combination giving zero could be taken rational and would contradict positivity after clearing denominators. Use compactness of the unit sphere for the weak inequalities. Write $v_s$ for the part of a function $v$ at height $\ell(k)=s$. Set

$$
A=\sup\big(\{0\}\cup\{\ell(k):\widehat P(k)\ne0,\ P\in\mathcal D_f\}\big).
$$

**Proposition 5.** If $A>0$, $V=H_-\oplus D_f$ contains every layer of height $s<A$ and none above $A$. If $A$ is finite, its component at $A$ is the ordinary $L^2$ closure of the $P_A$ for $P\in\mathcal D_f$.

*Proof.* Choose an admissible $P$ of top height $t>0$. We show that $V$ contains all layers at $s<t$. Negative heights are already included. Let $\delta$ be the least positive drop from $t$ to another occupied height of $P$, taking any $\delta>0$ if there is no other. For $0\le s<t$ in the height group, translate the top layer to height $s$ by a character shift. The shift is strictly negative in the order. All remaining layers have height at most $s-\delta$, so they may be subtracted by induction on $\lfloor s/\delta\rfloor$.

All further shifts by $\ker\ell$ can be incorporated in the original negative shift. These translates of the top layer span a dense subspace of the entire layer: after removing one character they are translates in frequency of a nonzero polynomial on the dual torus of $\ker\ell$. This polynomial is nonzero almost everywhere, so its multiples by characters are total by Fourier uniqueness. This proves the assertion below $A$. The rest follows by definition of $A$ and orthogonal projection. □

If $A=0$, no positive height occurs in $V$. Thus the only case where this gives no simplification is when $f$ itself is supported in frequency on $\ker\ell$. Then the original question reduces to that lower rank subgroup: distinct cosets have zero cross kernel and hence independent processes, so only the coset containing zero matters.

## 4. Two phases despite positive geometric means

Take $\ell(k)=k_1+\sqrt2 k_2$ on $\mathbb Z^2$, and $\Pi=\{\ell>0\}$. Let $L_j=2^{2j}$, $R_j=L_j^4$ for $j\ge1$, and choose $b_j$ with $0<\ell(b_j)<1/(jR_j)$ by density. With $F_L(t)=L^{-1}|\sum_{r=0}^{L-1}e^{2\pi i rt}|^2$, set

$$
f(x)=\tfrac12\exp\!\left(-\sum_{j\ge1}2^{-j}F_{L_j}(b_j\cdot x)\right).
$$

The sum is integrable with integral one, so $\operatorname{GM}(f)=1/(2e)$ and $\operatorname{GM}(1-f)\ge1/2$. It is nonconstant: every Fourier coefficient of the sum is nonnegative and that at $b_1$ is positive.

Fix $k\in\Pi$. The polynomial $e_k(1-F_{R_j}(b_j\cdot x))$ has zero coefficient at $k$. Its other frequencies have heights strictly within $1/j$ of $\ell(k)$, so eventually they lie in $\Pi$ and avoid any given finite subset, by injectivity of $\ell$. Moreover,

$$
\int f(x) F_{R_j}(b_j\cdot x)^2\,dx
 \le C\left(R_j e^{-c2^j}+L_j^3/R_j^2\right)\longrightarrow0 .
$$

Indeed $b_j\cdot x$ is uniform modulo one. On $|t|\le1/(2L_j)$ the sine formula gives $F_{L_j}(t)\ge4L_j/\pi^2$, and $\int F_{R_j}^2\le R_j$. Elsewhere on $[-1/2,1/2]$, use $F_{R_j}(t)\le1/(4R_j t^2)$ and integrate its square.

Consequently, after deleting any finite set from $\Pi$, the remaining characters still span the entire positive-frequency space in $L^2(f)$. The prediction formula gives $a(f)=\operatorname{GM}(f)<p_f$ by strict Jensen. Since $1-f\ge1/2$, every polynomial is admissible for $1-f$ and $1-a(1-f)=p_f$. Both geometric means are positive, yet finite exhaustion gives phase multiplicity.

**AI usage.** OpenAI Dot developed the arguments and drafted this note.

## References

1. R. Lyons and J. E. Steif. [Stationary determinantal processes: phase multiplicity, Bernoullicity, entropy, and domination](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54). Duke Math. J. 120 (2003), 515–575. Theorems 5.11, 8.7, 8.9 and Question 9.6.

2. H. Helson and D. Lowdenslager. [Prediction theory and Fourier series in several variables](https://doi.org/10.1007/BF02392425). Acta Math. 99 (1958), 165–202.

3. R. Lyons. [Szegő limit theorems](https://rdlyons.pages.iu.edu/pdf/t-w.pdf#page=12). Geom. Funct. Anal. 13 (2003), 574–590. Section 5.
