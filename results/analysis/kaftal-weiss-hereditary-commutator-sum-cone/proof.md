# Hereditary positive cones of sums of ideals and commutator spaces (2007)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Historical question and theorem

Let $H$ be a separable infinite-dimensional complex Hilbert space, and let $B(H)$ denote its algebra of bounded operators. We consider algebraic two-sided ideals, with no topological closure assumption. For an ideal $I$, write
$$
C_I=[I,B(H)]=\operatorname{span}_{\mathbb C}\{AB-BA:A\in I,\ B\in B(H)\}.
$$
For an adjoint-invariant linear space $V$, write $V^+$ for its positive elements. The cone $V^+$ is hereditary if $0\le E\le P$ and $P\in V^+$ imply $E\in V^+$.

In [Kaftal–Weiss (2007), Question 5, p. 15](https://arxiv.org/pdf/0707.3271v1#page=15), the authors asked whether $(J+C_I)^+$ is hereditary for every pair of ideals $I,J$ and, if not, under what conditions. They recalled affirmative answers for $J=0$, the finite-rank ideal, the trace-class ideal, and ideals comparable with $C_I$. The same general question remained open in their [2010 article, p. 5](https://jot.theta.ro/jot/archive/2010-063-001/2010-063-001-001.pdf#page=3), first circulated as [arXiv:0707.3169v1](https://arxiv.org/pdf/0707.3169v1#page=3).

**Theorem.** For every pair of algebraic two-sided ideals $I,J$ in $B(H)$, the cone $(J+C_I)^+$ is hereditary.

We prove the theorem by transferring a prescribed smaller positive eigenvalue sequence to the negative part of a self-adjoint commutator sum. A final contraction argument converts this spectral statement into an operator-order statement.

## 1. Spectral criterion

For a compact operator $S$, let $s_n(S)$ be its singular values in decreasing order, counted with multiplicity and completed by zeros in the finite-rank case. The characteristic set $\Sigma(I)=\{s(S):S\in I\}$ of a proper ideal is a cone of nonnegative decreasing null sequences, closed under addition, pointwise domination by decreasing nonnegative sequences, and finite repetition of each entry. These are standard consequences of Calkin's correspondence, recalled in [Kaftal–Weiss (2007), p. 4](https://arxiv.org/pdf/0707.3271v1#page=4). In particular, if $S$ is compact and $s(S)$ is dominated by an element of $\Sigma(I)$, then $S\in I$.

Let $D_2$ denote the repetition operation on sequences, so $(D_2u)_{2n-1}=(D_2u)_{2n}=u_n$. We use the spectral criterion of [Dykema–Figiel–Weiss–Wodzicki (2004), §5.5 and Theorem 5.6(f),(g), p. 53](https://math.berkeley.edu/~wodzicki/prace/Advances-185.pdf#page=53): if $S\in I$ is compact normal and $(\lambda_k)$ lists all its nonzero eigenvalues with multiplicity, in any order admitting a decreasing characteristic majorant $|\lambda_k|\le u_k$ with $u\in\Sigma(I)$, then
$$
S\in C_I \quad\Longleftrightarrow\quad
\left|\sum_{k=1}^n\lambda_k\right|\le n\eta_n
\quad(n\ge1)
$$
for some $\eta\in\Sigma(I)$. Indeed, the upper nonincreasing envelope of the absolute eigenvalue list is bounded by $u$, and the arithmetic-mean sequence belongs to the symmetric sequence space associated with $I$ exactly when it has a characteristic majorant. The quasiorbit convention permits adding or removing zero entries, including when $S$ is injective; see [§1.3, p. 8](https://math.berkeley.edu/~wodzicki/prace/Advances-185.pdf#page=8). This convention allows us to interleave positive and negative eigenvalues.

## 2. Transfer lemma

**Lemma.** Let $Y=Y^*\in C_I$ with $Y_-\in J$, where $Y_+,Y_-$ are the positive and negative parts of $Y$. If $T$ is positive compact and $s_n(T)\le s_n(Y_+)$ for all $n$, then $T\in J+C_I$.

**Proof.** Write $a_n=s_n(Y_+)$, $b_n=s_n(Y_-)$ and $c_n=s_n(T)$. Then $0\le c_n\le a_n$, the sequences $a,b$ lie in $\Sigma(I)$, $b\in\Sigma(J)$, and $T\in I$. The membership of $Y_\pm$ in $I$ follows from the polar decomposition and bounded spectral projections. Put
$$
 A_n=\sum_{i=1}^n a_i,\qquad
 B_n=\sum_{i=1}^n b_i,\qquad A_0=B_0=0.
$$
The interleaved sequence $(a_1,-b_1,a_2,-b_2,\ldots)$ lists all nonzero eigenvalues of $Y$ and is dominated in absolute value by $D_2s(Y)\in\Sigma(I)$. The criterion gives an $\eta\in\Sigma(I)$ satisfying
$$
 |A_n-B_n|\le 2n\eta_{2n}\le 2n\eta_n. \tag{1}
$$

Define a measurable function $f:[0,\infty)\to[0,1]$ by
$$
f(t)=\frac{c_i}{a_i}\quad\text{if }A_{i-1}\le t<A_i,\quad a_i>0,
$$
and set $f(t)=0$ outside these intervals. Intervals with $a_i=0$ are empty, and then $c_i=0$. Define
$$
 d_i=\int_{B_{i-1}}^{B_i} f(t)\,dt,\qquad
 F(t)=\int_0^t f(u)\,du.
$$
Thus $0\le d_i\le b_i$, and $F$ is 1-Lipschitz. Moreover,
$$
 F(A_n)=\sum_{i=1}^n c_i,\qquad
 F(B_n)=\sum_{i=1}^n d_i.
$$
All these integrals are over finite intervals, so the construction also applies when either total mass is finite or infinite, without requiring equality of the total masses. By (1),
$$
 \left|\sum_{i=1}^n(c_i-d_i)\right|
 =|F(A_n)-F(B_n)|
 \le |A_n-B_n|\le 2n\eta_n. \tag{2}
$$

In a fixed orthonormal basis, put
$$
 Z=\operatorname{diag}(c_1,-d_1,c_2,-d_2,\ldots).
$$
Its absolute diagonal entries are bounded by $D_2s(Y)$, so $Z\in I$ and the displayed eigenvalue order has a characteristic majorant. The mean of the first $2n$ displayed entries has absolute value at most $\eta_n$ by (2). For $2n-1$ entries we use (2) and $d_n\le b_n$:
$$
\left|\sum_{k=1}^{2n-1}\lambda_k(Z)\right|
 \le 2n\eta_n+d_n
 \le (2n-1)(2\eta_n+b_n).
$$
Hence every absolute arithmetic mean is bounded by the corresponding entry of the decreasing sequence $D_2(2\eta+b)\in\Sigma(I)$. The criterion gives $Z\in C_I$.

On the same basis let $D=\operatorname{diag}(0,d_1,0,d_2,\ldots)$. We have $s_n(D)\le b_n$: for $i\ge n$, each $d_i\le b_i\le b_n$, so at most $n-1$ entries can exceed $b_n$. Therefore $D\in J$. Consequently,
$$
 \operatorname{diag}(c_1,0,c_2,0,\ldots)=Z+D\in J+C_I. \tag{3}
$$

To transfer (3) back to $T$, choose a partial isometry $W$ carrying an orthonormal list of the nonzero eigenvectors of $T$, with the eigenvalues in decreasing order, to the odd-coordinate vectors in the fixed basis, and zero on $\ker T$. Its initial projection is the support projection of $T$. Then $WTW^*$ equals the diagonal in (3), while $TW^*W=T$. Since $TW^*\in I$,
$$
 WTW^*-T=[W,TW^*]\in C_I.
$$
It follows that $T\in J+C_I$. This completes the proof of the lemma.

## 3. Proof of the theorem

It suffices first to consider proper ideals. All their elements are compact. Let $0\le E\le P$ with $P\in J+C_I$. By taking self-adjoint parts in an arbitrary decomposition, write $P=X+Y$ with $X=X^*\in J$ and $Y=Y^*\in C_I$. (Both spaces are adjoint-invariant.) Positivity of $P$ implies $-Y\le X$. By the min–max principle,
$$
 s_n(Y_-)\le s_n(X_+)\qquad(n\ge1).
$$
Indeed, on a spectral subspace of $Y_-$ for eigenvalues greater than $t>0$, the quadratic form of $X$ is strictly greater than $t$ times the squared norm. Hence $X$ has at least as many positive eigenvalues greater than $t$. This works for every $t>0$, and also yields the asserted inequality for finite-rank operators with the zero-padding convention. We deduce $Y_-\in J$.

Now set $X'=X-Y_-\in J$, so $P=X'+Y_+$. In particular,
$$
 0\le E\le M:=|X'|+Y_+.
$$
There exists a contraction $K$ with $E^{1/2}=KM^{1/2}$. To see this directly, define $K(M^{1/2}u)=E^{1/2}u$ on the range of $M^{1/2}$. This is well-defined and contractive by $E\le M$. Extend continuously to the closure of that range and set it to zero on the orthogonal complement. We obtain
$$
 E=KMK^*=K|X'|K^*+KY_+K^*.
$$
The first summand belongs to $J$. The second is positive compact, with
$$
 s_n(KY_+K^*)\le \|K\|^2s_n(Y_+)\le s_n(Y_+).
$$
The transfer lemma places the second summand in $J+C_I$. This proves $E\in(J+C_I)^+$ for all proper ideals, without any comparability hypothesis.

The zero ideals are included in the argument. If $J=B(H)$, the assertion is immediate. If $I=B(H)$, use the classical identity $[B(H),B(H)]=B(H)$, recalled in [Dykema–Figiel–Weiss–Wodzicki (2004), Introduction](https://math.berkeley.edu/~wodzicki/prace/Advances-185.pdf#page=1). This completes the proof for all pairs.

## Related work

The spectral criterion is due to Dykema, Figiel, Weiss and Wodzicki (2004), who also established the hereditariness of $C_I^+$ in Theorem 5.11(i). Kaftal and Weiss's original question and its reprise give the additional cases described above. The contribution here is only the unrestricted result for the cone $(J+C_I)^+$, using the cumulative integral in the transfer lemma to control arbitrary smaller positive eigenvalues.

Pietsch's three papers *Traces on operator ideals and related linear forms on sequence ideals*, [Part I](https://doi.org/10.1016/j.indag.2012.08.008), [Part II](https://doi.org/10.1007/s00020-013-2114-9) and [Part III](https://doi.org/10.1016/j.jmaa.2014.07.069), develop a related general trace correspondence. The full texts of these three papers were not available in the literature search for this note; no priority claim is made for that correspondence. The present argument does not give a new classification of commutator spaces or address the other numbered questions of the 2007 survey.

## AI Usage

An OpenAI Dot research agent derived the cumulative-mass transfer argument and the operator-order decomposition, and investigated the historical question and related literature.

## AI Reviewers

A separate OpenAI Dot agent checked the complete proof, the hypotheses and eigenvalue-ordering convention of the spectral theorem, the original question and its 2010 reprise, and relevant prior work within the accessible literature. No Lean formalization is claimed.
