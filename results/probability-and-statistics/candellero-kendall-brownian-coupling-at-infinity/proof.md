# Brownian coupling at infinity without a basis hypothesis (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Question and result

Let $W$ be a real separable Banach space carrying a centered nondegenerate Gaussian probability measure $\mu$, with associated Cameron–Martin space $H_\mu$. Two $W$-valued Brownian motions with covariance $\mu$ per unit time couple at infinity if their difference in the norm of $W$ tends to zero almost surely.

[Candellero and Kendall (2017), Question 18, p. 9](https://arxiv.org/pdf/1705.08300v1#page=9), ask whether this is possible for all initial points in every abstract Wiener space, or whether further geometric conditions are necessary. The question numbering refers to the 2017 preprint; the [journal article](https://doi.org/10.1214/18-ECP109) appeared in 2018.

Their Theorem 10 establishes finite-time coupling precisely for initial displacements in $H_\mu$. Remark 11 gives a coupling to within any prescribed tolerance, and Theorem 13 and Corollary 16 obtain coupling at infinity by simultaneous reflections along orthogonal directions under an expansion hypothesis. We instead perform reflections in successive disjoint time intervals, controlling the excursions in the original Banach norm. Reflection itself is classical; see [Lindvall and Rogers (1986)](https://doi.org/10.1214/aop/1176992442).

**Theorem.** Let $B$ be a $W$-valued Brownian motion started at $0$, with law $\mu$ at time $1$, and $(\mathcal F_t)$ its completed, right-continuous natural filtration. For every $x\in W$ there exists a continuous $W$-valued Brownian motion $\widetilde B$, started at $x$ and adapted to the same filtration, with the same covariance per unit time, such that
$$
\lim_{t\to\infty}\|\widetilde B(t)-B(t)\|_W=0
\qquad\text{almost surely}.
$$
The increments of both motions after each deterministic time $s$ are independent of $\mathcal F_s$. Arbitrary starting points follow by translation.

## Proof

### Successive reflections

For $\ell,m\in W^*$ define
$$
Q\ell=\int_W y\,\ell(y)\,\mu(dy),\qquad
C(\ell,m)=m(Q\ell)=\int_W\ell(y)m(y)\,\mu(dy).
$$
The Bochner integral exists by Fernique's theorem. Nondegeneracy means $C(m,m)>0$ for $m\ne0$. The linear space $D=Q(W^*)$ is dense in $W$: otherwise Hahn–Banach supplies a nonzero $m\in W^*$ vanishing on $D$, contradicting $m(Qm)>0$.

Choose deterministic $a_k\in D$ such that $\|x-a_k\|_W\le4^{-k}$, and set $a_0=0$. Put $h_k=a_k-a_{k-1}$ and $r_k=x-a_k$. For $k\ge2$,
$$
\|h_k\|_W\le5\cdot4^{-k}.
$$
When $h_k\ne0$, choose $\ell_k\in W^*$ with $Q\ell_k=h_k$, and let
$$
c_k=\sqrt{C(\ell_k,\ell_k)},\qquad
e_k=h_k/c_k,\qquad
\beta_k(t)=\ell_k(B(t))/c_k.
$$
Then $c_k>0$, $\beta_k$ is a standard scalar Brownian motion for $(\mathcal F_t)$, and $C(m,\ell_k)/c_k=m(e_k)$ for every $m\in W^*$.

Starting at $T_0=0$, recursively define $S_k=T_{k-1}+1$ and
$$
T_k=\inf\{t\ge S_k:\ \beta_k(t)-\beta_k(S_k)=c_k/2\}
$$
when $h_k\ne0$. If $h_k=0$, set $T_k=S_k$ instead. These are stopping times. The strong Markov property and almost-sure finiteness of a scalar Brownian hitting time show inductively that all $T_k$ are finite almost surely. Since $T_k\ge k$, they tend to infinity.

Define
$$
\widetilde B(t)=x+B(t)-2\sum_{k:h_k\ne0}e_k
\big(\beta_k(t\wedge T_k)-\beta_k(t\wedge S_k)\big).
$$
On each bounded interval the sum is finite because $S_k\ge k$, giving a continuous adapted process. Its increments are synchronous with those of $B$ outside the reflection intervals. At each completed reflection the difference changes by $-h_k$, so $\widetilde B(T_k)-B(T_k)=r_k$.

### The Brownian marginal

Write $M_m=m(B)$ and $\widetilde M_m=m(\widetilde B-x)$. We have
$$
[M_m,M_n]_t=tC(m,n),\quad
[M_m,\beta_k]_t=t\,m(e_k),\quad [\beta_k]_t=t.
$$
Each $\widetilde M_m$ is a continuous local martingale, since the interval indicators $1_{\{S_k<t\le T_k\}}$ are predictable and only finitely many are active on bounded time intervals. During a reflection interval,
$$
d\widetilde M_m=dM_m-2m(e_k)\,d\beta_k.
$$
Thus the differential of the cross-bracket is
$$
\begin{aligned}
d[\widetilde M_m,\widetilde M_n]_t
&=\big(C(m,n)-2m(e_k)n(e_k)-2n(e_k)m(e_k)
+4m(e_k)n(e_k)\big)\,dt\\
&=C(m,n)\,dt.
\end{aligned}
$$
The same holds on synchronous intervals. The finite-dimensional Lévy characterization shows that every finite list of projected processes is Brownian for the common filtration. Singular covariance matrices are handled by taking a maximal independent list and recovering the remaining coordinates by linear combinations.

To pass from projections to $W$, take supporting unit functionals at a countable dense subset of the unit sphere. The supremum of their absolute values equals the norm, so their cylinder sets generate the Borel sigma-field by separability. The projected Gaussian laws and independence from $\mathcal F_s$ therefore give
$$
\widetilde B(t)-\widetilde B(s)\sim(\sqrt{t-s}\,\mathrm{id})_\#\mu
$$
independently of $\mathcal F_s$, whenever $t\ge s$. Continuity of paths then proves that $\widetilde B$ is a $W$-valued Brownian motion with the required covariance.

### Convergence at all times

For a nonzero stage, let
$$
U_k(u)=\beta_k(S_k+u)-\beta_k(S_k),\qquad A_k=c_k/2.
$$
By the strong Markov property, $U_k$ is standard Brownian motion until its first hit of $A_k$. Its probability of hitting $-b$ first, for $b>0$, is $A_k/(A_k+b)$, by optional stopping on exit from $(-b,A_k)$.

Put $\delta_k=2^{-k}$. For all sufficiently large $k$, $\|h_k\|_W<\delta_k$. The positive excursion of the reflected difference cannot exceed $2\|e_k\|_W A_k=\|h_k\|_W$. An excursion of norm larger than $\delta_k$ must therefore cross the negative scalar level $-\delta_k/(2\|e_k\|_W)$. Consequently,
$$
\begin{aligned}
&\mathbb P\left(\sup_{S_k\le t\le T_k}
\|2e_k(\beta_k(t)-\beta_k(S_k))\|_W>\delta_k\right)\\
&\qquad\le \frac{A_k}{A_k+\delta_k/(2\|e_k\|_W)}
=\frac{\|h_k\|_W}{\|h_k\|_W+\delta_k}
\le5\cdot2^{-k}.
\end{aligned}
$$
Zero increments have no excursions. Borel–Cantelli now gives, almost surely for all sufficiently late stages,
$$
\sup_{S_k\le t\le T_k}\|\widetilde B(t)-B(t)\|_W
\le \|r_{k-1}\|_W+\delta_k
\le4^{-(k-1)}+2^{-k}.
$$
During the waits the distance is simply $\|r_{k-1}\|_W$. Every stage ends in finite time almost surely and the times $T_k$ tend to infinity, proving convergence at every real time as $t\to\infty$, not just at the stage endpoints. This proves the theorem.

The two Brownian motions have independent future increments in the same filtration, hence their natural filtrations are immersed in the joint filtration. We do not assert the stronger time-homogeneous Markov property of the pair alone. The previously known finite-time coupling theorem gives a stronger conclusion when the initial displacement is in $H_\mu$.

## References

- E. Candellero and W. S. Kendall, *Coupling of Brownian motions in Banach spaces*, [arXiv:1705.08300v1](https://arxiv.org/abs/1705.08300v1), 2017.
- E. Candellero and W. S. Kendall, *Coupling of Brownian motions in Banach spaces*, Electronic Communications in Probability 23 (2018), Paper 9, 1–13. [DOI](https://doi.org/10.1214/18-ECP109).
- T. Lindvall and L. C. G. Rogers, *Coupling of multidimensional diffusions by reflection*, Annals of Probability 14 (1986), 860–872. [DOI](https://doi.org/10.1214/aop/1176992442).

## AI Usage

OpenAI Dot carried out the mathematical investigation.

## AI Reviewers

A separate OpenAI Dot research agent checked the original question, the proof, and its relation to prior results.
