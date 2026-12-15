# Quasilocality of Stationary Determinantal Processes

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

For a stationary determinantal process on a lattice, almost sure continuity of the one-site conditional probability given all other sites is equivalent to the strong full K property of Lyons and Steif. The proof compares the dimensions of two random spaces of weighted polynomials by a translation-invariant trace. We also give an exact completeness test for continuity everywhere, an example distinguishing the two notions, and a criterion for one-sided continuity on the line.

## 1. Results

Write $e_j(x)=e^{2\pi i j\cdot x}$ on $\mathbb T^d$ with normalized Haar measure. For a measurable symbol $0\le f\le1$, let $X$ be the stationary determinantal process on $\mathbb Z^d$ with kernel $K_{ij}=\widehat f(i-j)$. Thus $\Pr(X_i=1,\ i\in B)=\det K[B,B]$ for finite $B$. Assume $0<\int f<1$; the deterministic processes have constant conditional versions.

The process is quasi-local if $\Pr(X_0=1\mid (X_j)_{j\ne0})$ has an everywhere continuous version in the product topology, and almost surely quasi-local if some version is continuous at almost every exterior configuration. These are the two-sided questions in Lyons and Steif [1, Question 9.8]. We treat their one-sided question on the line in Section 5.

**Theorem 1.** The process is almost surely quasi-local if and only if there is a nonzero trigonometric polynomial $R$ with

$$
\int\frac{|R|^2}{f(1-f)}<\infty .
$$

This is precisely the criterion of [1, Theorem 7.7 and Corollary 7.14] for the strong full K property. We show why it also controls conditional probabilities after the intervening spins have been observed. For continuity everywhere there are two additional tests.

Assume the polynomial condition. In particular $0<f<1$ almost everywhere. Put $w=f/(1-f)$. For a positive weight $v$ write $\mathcal I_v$ for the ideal of trigonometric polynomials in $L^2(v)$. For $E\subseteq\mathbb Z^d$ set

$$
\mathcal I_v(E)=\{P\in\mathcal I_v:\operatorname{supp}\widehat P\subseteq E\},\qquad
 V_v(E)=\overline{\{\sqrt v P:P\in\mathcal I_v(E)\}}^{\,L^2}.
$$

Say that a sequence $a=(a_j)$ annihilates $\mathcal I_v$ if $\sum_j a_j\widehat P(j)=0$ for every $P\in\mathcal I_v$. No growth restriction is imposed.

**Theorem 2.** The process is quasi-local if and only if the polynomial condition in Theorem 1 holds and both of the following conditions hold:

- For every $E\subseteq\mathbb Z^d$ one has $V_w(E)\oplus V_{1/w}(E^c)=L^2$.
- There are no sequences $a,b$ annihilating $\mathcal I_w,\mathcal I_{1/w}$ respectively with $a_j b_j=\mathbf 1_{\{j=0\}}$ for all $j$.

When $w,1/w$ are integrable, the second test is automatic. The first is hereditary completeness: every system consisting of $\sqrt w\,e_j$ on one set and $e_j/\sqrt w$ on its complement is complete. The two families are biorthogonal and each is complete by Fourier uniqueness. If $f$ is bounded away from zero and one, the first family is a bounded invertible image of an orthonormal basis, so the test holds. This case is covered by Shirai and Takahashi [2, Theorem 6.2]. Dual variational distances as below appear in [2, Theorem 6.3] and Yoo [3, Theorems 2.3–2.5], the latter for bounded operators satisfying the reproducing-kernel hypothesis (H). We allow both weights to be nonintegrable.

## 2. Extremal conditional probabilities

We first use an arbitrary positive contraction $K$ on $\ell^2(J)$ for a countable set $J$, assuming $0<K[B,B]<I$ on every nonempty finite set. The lattice kernels satisfy this by Fourier transformation, since nonzero trigonometric polynomials are nonzero almost everywhere. Every finite configuration has positive probability: for an exact occupied set $S$ in $B$ its probability is

$$
\det(I-K_B)\det\big[(K_B(I-K_B)^{-1})[S,S]\big],
 \qquad K_B=K[B,B],
$$

by inclusion-exclusion. For a finite vector $z$ set

$$
d_K(z)=\inf\{\|h\|^2:K^{1/2}h=z\}-\|z\|^2 ,
$$

where an empty infimum is infinite. For $i\notin F$ write

$$
b_K(i,F)=\inf\{d_K(z):z\text{ finitely supported on }F\cup\{i\},\ z_i=1\}.
$$

**Lemma 3.** Fix the bits on a finite set outside $i$, with occupied set $E$ and vacant set $F$. The essential infimum and supremum on this cylinder of the conditional probability at $i$ given the other sites are

$$
\frac{1}{1+b_K(i,F)},\qquad 1-\frac{1}{1+b_{I-K}(i,E)}
$$

respectively. The same formulas for a partition $E\sqcup F=J\setminus\{i\}$ give the limiting bounds along shrinking cylinders. Their equality characterizes continuity at that configuration for a single canonical version; strict inequality rules out continuity there for every version.

*Proof.* Conditioning at a site with diagonal $p$ and cross column $v$ replaces the remaining kernel $L$ by $L-vv^*/p$ for occupation or $L+vv^*/(1-p)$ for vacancy. This follows from Schur complementation and the complement process. Thus for every finite extension the smallest prediction uses all ones on the new sites and the largest uses all zeros. Leaving a site unobserved gives a convex combination. Along an exhaustion these bounds are nested; the finite predictions converge almost surely to the conditional probability by the martingale theorem. The extremal limits are essential extrema since every finite extension has positive probability and its prediction is the average of the conditional probability there.

For the lower extreme, put $B=F\cup\{i\}$. First condition on occupation of increasing finite subsets of $J\setminus B$. The limiting kernel $S$ on $B$ is the Gram matrix of the vectors $K^{1/2}e_j$, $j\in B$, projected orthogonally off the closed span of the corresponding vectors outside $B$. Here $e_j$ denotes a coordinate vector. This follows by the finite Schur formula and convergence of projections. We have $0\le S\le K_B<I$.

For $z$ supported on $B$, the equation $K^{1/2}h=z$ already requires $h$ to be perpendicular to that outside span. The least squared norm is therefore $z^*S^\dagger z$ for $z\in\operatorname{ran}S$ and infinite otherwise, by the Gram formula for minimum-norm interpolation. Here $S^\dagger$ denotes the inverse on the range, zero on the kernel. The odds of occupation at $i$ after additionally requiring vacancy on $F$ are

$$
[S(I-S)^{-1}]_{ii}
 =\sup_{0\ne z\in\operatorname{ran}S}\frac{|z_i|^2}{z^*(S^\dagger-I)z}
 =\frac{1}{b_K(i,F)} .
$$

Indeed the first expression is the ratio of probabilities of exactly $\{i\}$ and the empty set, using the finite formula by continuity; the empty set has positive probability. The second equality follows by inversion on the range, with zero for a zero range. Complementation gives the upper bound.

For an infinite exterior pattern the infima run over the union of finite supports. At every configuration use the limsup of the finite predictions along one fixed exhaustion. This is always a version, lies in all the intervals, and is continuous wherever the widths vanish. A positive limiting width precludes continuity by the essential extrema. □

For lattice kernels, Fourier transformation gives $d_K(P)=\int(1/w)|P|^2$ and $d_{I-K}(P)=\int w|P|^2$ when $0<f<1$ almost everywhere. More generally the first term in the definition of $d_K$ is $\int |P|^2/f$, with the quotient infinite wherever the numerator is positive and the denominator zero. If the polynomial condition fails, either there is no nonzero polynomial with finite integral against $1/f$ or there is none for $1/(1-f)$: otherwise multiply two witnesses. Thus either every cylinder has essential infimum zero or every cylinder has essential supremum one. Almost sure continuity is impossible since the mean is strictly between zero and one. This proves necessity in Theorem 1.

## 3. Completeness for a stationary partition

Assume the polynomial condition from now on. Fix $i$ and a partition $E\sqcup F=\mathbb Z^d\setminus\{i\}$. The two spaces $V_w(E)$ and $V_{1/w}(F)$ are orthogonal by disjoint Fourier supports. Consider the increments

$$
L=V_w(E\cup\{i\})\ominus V_w(E),\qquad
 M=V_{1/w}(F\cup\{i\})\ominus V_{1/w}(F).
$$

Here $\ominus$ means orthogonal difference. Say the first side admits $i$ if some $P\in\mathcal I_w(E\cup\{i\})$ has $\widehat P(i)=1$; define admission on the second side similarly.

**Lemma 4.** The limiting bounds of Lemma 3 agree exactly when at least one side admits $i$ and $L=M$.

*Proof.* If the first side admits $i$, project $\sqrt w P$ orthogonally off $V_w(E)$ for any such $P$. This residual spans $L$, is independent of the choice, and has squared norm $a=b_{I-K}(i,E)$ by the distance formula. Otherwise $L=0$ and $a=\infty$. Write $b=b_K(i,F)$ for the other side. If both admit $i$, the residuals have inner product one, since the two original polynomials have only the index $i$ in common and the subtracted vectors are orthogonal to the opposite enlarged space. The bounds agree if and only if $ab=1$, exactly equality in Cauchy–Schwarz. If only the first admits $i$, the bounds agree precisely for $a=0$, or $L=M=0$; the reverse case is identical. If neither admits $i$, the bounds are zero and one. □

**Lemma 5.** If $A$ is any stationary random subset of $\mathbb Z^d$ and $v=w$ or $1/w$, then

$$
\mathbb E\langle P_{V_v(A)} e_0,e_0\rangle=\Pr(0\in A),
$$

where $P_H$ denotes orthogonal projection onto $H$. Almost surely every $i\in A$ is the site of a nonzero coefficient of some polynomial in $\mathcal I_v(A)$.

*Proof.* First take $D(A)$ to be the unweighted $L^2$ closure of $\mathcal I_v(A)$. For cubes $B_n=\{0,\ldots,n-1\}^d$ consider all translates in frequency of the fixed witness $R$ whose support lies inside $B_n$. Their span has dimension at least $|B_n|-O_R(n^{d-1})$, since multiplication by a nonzero polynomial is injective. Requiring zeros on $B_n\setminus A$ removes at most $|B_n\setminus A|$ dimensions. Hence

$$
\sum_{j\in B_n}\langle P_{D(A)}e_j,e_j\rangle
 \ge |B_n\cap A|-O_R(n^{d-1}).
$$

After expectation and division by $|B_n|$, stationarity gives
$\mathbb E\langle P_{D(A)}e_0,e_0\rangle\ge\Pr(0\in A)$. As $D(A)$ is contained in the coordinate space on $A$, equality holds. Almost surely the difference of these two projections has zero diagonal at every site, hence is zero. Thus $D(A)$ is the entire coordinate space on $A$, proving also the assertion on coefficients.

To pass to the weight without boundedness assumptions, form the closed subspace

$$
G(A)=\overline{\{(P,\sqrt v P):P\in\mathcal I_v(A)\}}\ \subseteq L^2\oplus L^2 .
$$

Both coordinate maps $C_1,C_2:G(A)\to L^2$ are injective, by taking an almost everywhere convergent subsequence in both coordinates and using $0<v<\infty$ almost everywhere. Their ranges are dense in $D(A)$ and $V_v(A)$ respectively. Therefore $C_2 C_1^*$ has kernel $D(A)^\perp$ and range dense in $V_v(A)$. Its polar partial isometry $U_A$ has initial space $D(A)$ and final space $V_v(A)$.

All projections here are measurable and covariant under shifts of $A$ and multiplication by characters. Indeed, restrict first to polynomials supported in a finite cube: the spaces then depend on finitely many bits, and the projections converge strongly along an exhaustion. The operator $C_2 C_1^*$ is a block of the projection onto $G(A)$. Its polar partial isometry is likewise measurable and covariant, by taking strong limits of $T(T^*T+tI)^{-1/2}$ as $t\downarrow0$ with $T=C_2 C_1^*$. Finally stationarity and summation of nonnegative terms give

$$
\mathbb E\|U_A e_0\|^2
 =\sum_j\mathbb E|\langle U_A e_0,e_j\rangle|^2
 =\sum_j\mathbb E|\langle U_A e_{-j},e_0\rangle|^2
 =\mathbb E\|U_A^*e_0\|^2 .
$$

This transfers the diagonal expectation to $V_v(A)$. □

**Lemma 6.** For the occupied set $A$ of $X$, almost surely for each $i\notin A$ there is a polynomial in $\mathcal I_w(A\cup\{i\})$ with coefficient one at $i$. The same holds for the vacant set with $1/w$.

*Proof.* In the coordinate space on $B_n$ take the quotient by the span of the translates of $R$ used above. Its dimension $r$ is $O_R(n^{d-1})$. Write $u_i$ for the class of $e_i$ and let $L$ be the span of the $u_i$ for $i\in A\cap B_n$. The number of possible $L$ is at most $(|B_n|+1)^r=\exp(o(|B_n|))$, since at most $r$ indices specify a basis.

For each possible $L$, all sites in $S_L=\{i\in B_n:u_i\notin L\}$ must be vacant if this $L$ occurs. The probability that a fixed $S$ is vacant is $\det(I-K_S)\le(1-\int f)^{|S|}$ by Hadamard's inequality. Hence for every $\delta>0$ the probability that $|S_L|\ge\delta|B_n|$ tends to zero by a union bound. The expected fraction outside the span therefore tends to zero. For $i\in B_n\setminus A$ with $u_i\in L$, subtracting a linear combination of occupied characters from $e_i$ gives a multiple of $R$ with coefficient one at $i$. The expected fraction of sites in $B_n$ which are vacant and have no global witness is thus $o(1)$, and by stationarity this fraction in expectation is the probability of failure at zero. Use countability and then complementation. □

*Proof of sufficiency in Theorem 1.* For any stationary partition $A,A^c$, apply Lemma 5 twice. The expected diagonal at zero of the projection onto the orthogonal sum $V_w(A)\oplus V_{1/w}(A^c)$ is one. As before, the sum is the entire space almost surely. Now take $A$ to be the occupied set and remove site zero from its side. By Lemmas 5 and 6 both sides admit zero. The increment on the original side fills the entire remaining orthogonal complement, of dimension at most one. The two residuals have inner product one, so both span this same line. Lemmas 4 and 3 prove almost sure continuity. □

## 4. Continuity at every configuration

*Proof of Theorem 2.* The second test says precisely that in every partition off site zero at least one side admits zero. Indeed, if the first side fails to admit it, the class of $e_0$ in the vector space of all trigonometric polynomials modulo $\mathcal I_w$ is outside the span of the classes of the $e_j$, $j\in E$. A linear functional annihilating this span and taking value one at $e_0$ gives a sequence $a$ with $a_0=1$ and $a|_E=0$. The opposite failure gives $b$ similarly, so $a_j b_j=\mathbf 1_{\{j=0\}}$. Conversely, such sequences give a partition: put the nonzero indices where $a$ vanishes on the first side and all others except zero on the second.

If both tests hold, the two increments in Lemma 4 must both equal the orthogonal complement of the original pair of spaces. Thus the bounds agree everywhere. Conversely, continuity implies the second test by Lemma 4. It also implies equality of increments at every site by translation, so switching one site between the two parts of a partition leaves their orthogonal sum unchanged. By finite switches this sum contains $\sqrt w P$ for every $P\in\mathcal I_w$, since the finite support can be put entirely on the first side. Already the characters times $\sqrt w R$ are total, as $\sqrt w R$ is nonzero almost everywhere. This gives the first test. □

On the line the second test is automatic under the polynomial condition. Each annihilating sequence obeys the nontrivial two-sided recurrence obtained by translating $R$, so its translates span a finite-dimensional space. The same is true of the product of two such sequences, but not of a point mass.

In dimension two write $z_j=e^{2\pi i x_j}$ and take

$$
w=\frac{|1-z_1|^2}{|1-z_2|^2},\qquad f=\frac{w}{1+w}.
$$

The witness $R=(1-z_1)(1-z_2)$ satisfies Theorem 1. Yet take as occupied sites all $(k,l)$ with $k\ne0$ and as vacant sites $(0,l)$ with $l\ne0$. Any polynomial in $\mathcal I_w$ must vanish identically on $z_2=1$ by integration in the second variable. A polynomial supported on the occupied sites and zero with constant coefficient one cannot do so: at $z_2=1$ its constant coefficient in $z_1$ is one. Likewise a polynomial on the vacant sites and zero with constant coefficient one cannot vanish identically on $z_1=1$ as required for $\mathcal I_{1/w}$. Thus the essential bounds are zero and one at every finite stage of this configuration. Almost sure quasi-locality does not imply quasi-locality.

## 5. One-sided conditioning on the line

Index the site and its past by $0,1,\ldots$ in that order, and write $K$ in this section for the compression of the process kernel to this ray. Its symbol is $g(x)=f(-x)$. Put $\alpha=\exp\int\log f$, $\beta=\exp\int\log(1-f)$.

**Theorem 7.** The conditional probability given the past has an almost surely continuous version if and only if $\alpha\beta>0$. It has a continuous version everywhere if and only if, in addition, the biorthogonal pair

$$
A e_j,\quad A^{-1} e_j,\qquad
 A=\big(K(I-K)^{-1}\big)^{1/2},\qquad j\ge0
$$

is hereditarily complete: choosing the first vectors on any subset and the second on its complement gives a complete system.

*Proof.* For the almost sure assertion we include the entropy argument. The all-ones and all-zeros bounds on the ray with no observations are $\alpha$ and $1-\beta$ by the prediction formula [1, Theorem 5.3]. When $\alpha=0$, conditioning on an increasing past run of ones makes any fixed following block converge to all zeros [1, Theorem 6.12]. For any finite recent prefix replace its observed bits by zeros, which only raises the prediction. The prediction after that run and zero prefix tends to zero, since the prefix probability after the run tends to one. Thus every cylinder has essential infimum zero. Complementation covers $\beta=0$.

Suppose $\alpha\beta>0$. Given $j$ most recent bits, write $p_j$ for the prediction and $q_j,u_j$ for the lower and upper bounds from Lemma 3. Then $q_j$ increases and $u_j$ decreases. In chronological order let $K_n$ be the unconditional kernel of a block of length $n$ and $V_n$ its limiting kernel after a preceding run of ones of length tending to infinity. Successive conditioning gives $V_n\le K_n<I$ and $\det V_n=\alpha^n$ by multiplying $n$ successive all-ones predictions. For an exact occupied set $S$ with complement $B$, its probability under $K_n$ is
$\det K_n\det[(K_n^{-1}-I)[B,B]]$ by the finite formula applied to vacancies. Thus its likelihood relative to $V_n$ is at most $\det K_n/\alpha^n$ by inverse monotonicity. The conditional predictions inside the latter law are precisely $q_j$ by limits of positive cylinder ratios. The relative entropy chain rule and the Bernoulli inequality $D(p\Vert q)\ge2(p-q)^2$ give

$$
o(n)=\log\det K_n-n\log\alpha
 \ge 2\sum_{j=0}^{n-1}\big(\mathbb E(p_j-q_j)\big)^2
 \ge 2n\big(\textstyle\int f-\mathbb E q_n\big)^2 .
$$

Here the first equality averages the logarithms of the successive all-ones predictions, and expectations use the original law. Complementation gives the analogous estimate for $u_n$. The decreasing widths tend to zero almost surely, as claimed.

For the everywhere assertion the operators are understood by spectral calculus. To check domains and completeness, take the bounded analytic outer factor $\psi$ of $1-g$ on the circle. Multiplication by $\psi$ on the analytic Hardy space has dense range by outerness and is injective. Its adjoint $T$ satisfies $TT^*=I-K$ in the character basis, and maps each finite prefix space onto itself by triangularity with nonzero diagonal. Thus $T=(I-K)^{1/2}U$ with $U$ unitary, and $(I-K)^{-1/2}$ maps the finite sequences onto their image under $U$, a dense subspace. Applying the bounded operator $K^{1/2}$ with dense range shows completeness of $A e_j$. The other family follows by swapping $g$ and $1-g$; biorthogonality follows by spectral calculus.

The two forms in Lemma 3 are now $d_{I-K}(z)=\|Az\|^2$ and $d_K(z)=\|A^{-1}z\|^2$. The proof of Lemma 4 applies with these two families in place of the weighted characters, and every site is admitted. Thus hereditary completeness gives continuity at zero.

Conversely, a continuous version at zero on the ray provides by translation continuous predictions from the tail at each site, all between $\alpha$ and $1-\beta$ by full support. Multiplying these predictions or their complements in reverse index order gives continuous, uniformly positive conditional probabilities of every finite prefix given its remaining tail. Bayes' formula for such a prefix ending at $i$ now gives a continuous version at $i$ given all other sites on the ray. As in Theorem 2, the closed span of any mixed system is therefore unchanged by every finite switch. It contains all $A e_j$ and hence is the whole space. □

**AI usage.** OpenAI Dot developed the arguments and drafted this note.

## References

1. R. Lyons and J. E. Steif. [Stationary determinantal processes: phase multiplicity, Bernoullicity, entropy, and domination](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54). Duke Math. J. 120 (2003), 515–575. Question 9.8 and [Corollary 7.14](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=47).

2. T. Shirai and Y. Takahashi. [Random point fields associated with certain Fredholm determinants II](https://doi.org/10.1214/aop/1055425789). Ann. Probab. 31 (2003), Theorems 6.2 and 6.3.

3. H. J. Yoo. [A variational principle in the dual pair of reproducing kernel Hilbert spaces and an application](https://arxiv.org/pdf/math/0506189#page=7). Theorems 2.3–2.5.
