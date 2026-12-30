# Ordinary compensators do not preserve multiple point-process integral criteria (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

A simple quasi-left-continuous point process with predictable intensity bounded by one admits deterministic indicator kernels for which the coupled double integrals vanish identically, while the corresponding ordinary-compensator existence and convergence criteria fail. The same example works for Rademacher symmetrizations. This refutes the literal compensator-substitution conjecture posed by Kallenberg in 2013. His subsequent 2017 results establish a different, more general positive theory using sequential compensators in enlarged filtrations; the counterexample does not contradict that theory.

## Original question and statement

In Problem 5 of his June 2013 Mittag-Leffler workshop lecture [1, PDF pp. 21–23], Kallenberg conjectured that the existence and continuity criteria for coupled multiple positive and symmetrized Poisson integrals extend to arbitrary simple quasi-left-continuous point processes, “with all Lebesgue integrals replaced by integrals with respect to the compensator.” This follows a discussion of tangential Cox processes for independent integrators. The question concerns the same integrating point process in every coordinate, so using one ordinary compensator repeatedly is materially different from decoupling independent processes.

Kallenberg later developed a solution of the broader positive integration problem using sequential compensators [3, Theorem 6.1], together with one-sided results in the signed case [3, Theorem 6.2]. Here we give a counterexample specifically to the literal 2013 formulation.

**Theorem.** There is a locally finite simple quasi-left-continuous point process $\xi$ on $(0,\infty)$ whose compensator in its own usual natural filtration is a diffuse random measure $A$ with predictable intensity bounded by one. There are deterministic indicator kernels $f,f_n$ supported on $\{(s,t):s<t\}$ such that $\xi^2f=0$ and $\xi^2 f_n=0$ almost surely for every $n$. Nevertheless the Kallenberg–Szulga existence criterion with Lebesgue measure replaced by $A$ fails almost surely for $f$, and its convergence criterion fails for $(f_n)$, both almost surely and in probability. Both failures also hold for Rademacher symmetrizations.

Here $\xi^2g=\int g(s,t)\xi(ds)\xi(dt)$ is the product-measure integral, not a compensated Itô integral.

## 1. Construction of the point process

Let $\Pi$ be a rate-one Poisson process on $(0,\infty)$, with usual natural filtration $(\mathcal F_t)$. From each unit interval $I_n=(n,n+1]$, $n=0,1,\ldots$, retain only its first point, if there is one. Denote the resulting point measure by $\xi$.

For $t\in I_n$, define
$$
H_t=\mathbf 1\{\Pi((n,t))=0\}.
$$
With the stated convention at integer endpoints this is adapted and left-continuous, including at a first arrival and an interval reset. Hence it is predictable. We have
$$
\xi(dt)=H_t\Pi(dt),\qquad A(dt)=H_t\,dt.
$$
Indeed, on each bounded time horizon,
$$
M_t=\xi((0,t])-A((0,t])
=\int_{(0,t]}H_s(\Pi(ds)-ds)
$$
is an integrable martingale, since $0\le H_s\le1$.

Write $(\mathcal G_t)$ for the usual natural filtration of $\xi$. The first point in each interval is always retained, so
$$
H_t=\mathbf 1\{\xi((n,t))=0\},\qquad t\in I_n.
$$
It follows that $H$ is also $\mathcal G$-predictable and $M$ is $\mathcal G$-adapted. Since $\mathcal G_t\subseteq\mathcal F_t$, the tower property makes $M$ a $\mathcal G$-martingale. Thus $A$ is the compensator of $\xi$ in its own filtration. No enlarged filtration is involved in this construction.

Simplicity and local finiteness follow from those of $\Pi$. The compensator $t\mapsto A((0,t])$ is continuous; for any predictable stopping time $T$, the compensation identity applied to its predictable graph gives
$$
\mathbb E[\xi(\{T\});T<\infty]=\mathbb E[A(\{T\});T<\infty]=0,
$$
first on bounded horizons and then by localization. This establishes quasi-left-continuity.

Let $L_n=A(I_n)$. By independence of the restrictions of $\Pi$ to disjoint intervals, the $L_n$ are independent and identically distributed as $\min(E,1)$ for $E$ an exponential random variable of mean one. In particular
$$
0<L_n\le1,\qquad
\mathbb P(L_n\ge1/2)=e^{-1/2},\qquad
\mathbb E L_n^2=2-4/e>0.
$$
The measure $A$ is diffuse even though $L_n$ has an atom at 1.

## 2. Kernels and their integrals

For every $n\ge0$, let
$$
f_n(s,t)=\mathbf 1\{s,t\in I_n,\ s<t\},\qquad f=\sum_{n\ge0}f_n.
$$
The kernels are indicators, vanish on the diagonal, and are supported on the strict ordered triangle. Since each interval has at most one retained point, no ordered pair contributes:
$$
\xi^2 f_n=0\quad(n\ge0),\qquad \xi^2 f=0.
$$
The last identity follows by monotone additivity.

Attach independent Rademacher signs to the atoms of $\xi$ to form the signed measure $\widetilde\xi$. The same absence of contributing pairs makes all $\widetilde\xi^2 f_n$ zero. The integral of $f$ also exists with value zero, since all dominated bounded-support approximations vanish on the support of the product measure. This conforms to the symmetrized integrability convention of Kallenberg and Szulga [2, Section 4, pp. 116–117].

## 3. Failure of the exact Poisson criteria

In Theorem 2.2 [2, p. 106], for a nonnegative measurable kernel $g$, Kallenberg and Szulga define the section integrals
$$
g'(x)=\int(g(x,y)\wedge1)\,dy,\qquad
g''(y)=\int(g(x,y)\wedge1)\,dx .
$$
Their three conditions for almost-sure finiteness of the coupled double-Poisson integral, assuming $g$ vanishes on the diagonal, are
$$
\begin{gathered}
\lambda\{g'\vee g''=\infty\}=0,\qquad
\lambda\{g'\vee g''>1\}<\infty,\\
(\lambda\otimes\lambda)[g\wedge1;
\{g'\le1\}\times\{g''\le1\}]<\infty .
\end{gathered}
$$
Replace Lebesgue measure $\lambda$ by the ordinary compensator $A$ as in the 2013 conjecture. The section integrals become
$$
g'_A(x)=\int(g(x,y)\wedge1)A(dy),\qquad
g''_A(y)=\int(g(x,y)\wedge1)A(dx).
$$
For $g=f$, and likewise for each $f_n$, every section is bounded by the mass of its unit interval, which is at most 1. The first two conditions therefore hold trivially.

Since $A$ is diffuse, symmetry gives exactly half the product mass of $I_n\times I_n$ to the strict ordered triangle. Thus
$$
(A\otimes A)f=\frac12\sum_{n\ge0} L_n^2=\infty
\quad\text{almost surely},
$$
where the last equality is the strong law of large numbers. This is precisely the substituted third condition, which fails although $\xi^2f=0$.

For convergence in probability to zero, Theorem 2.5(a) and Eq. (8) [2, pp. 107–108] use the quantities
$$
\begin{aligned}
a_n&=\lambda\{f_n'\vee f_n''>1\},\\
b_n&=(\lambda\otimes\lambda)[f_n\wedge1;
\{f_n'\le1\}\times\{f_n''\le1\}]
\end{aligned}
$$
and require $a_n+b_n\to0$. With the conjectured substitution the corresponding quantities are
$$
a_{n,A}=0,\qquad b_{n,A}=L_n^2/2.
$$
They do not converge to zero in probability, since
$$
\mathbb P(b_{n,A}\ge1/8)=e^{-1/2}>0
$$
for every $n$. Nor do they converge to zero almost surely, by independence and the second Borel–Cantelli lemma. But $\xi^2 f_n=0$ identically.

The symmetric-integral criterion [2, Theorems 4.1 and 4.2, pp. 116–117] uses finiteness of the positive integral of the squared kernel; for tetrahedral kernels the convergence-in-probability equivalence likewise uses $\xi^2f_n^2$. Since $f^2=f$ and $f_n^2=f_n$, the same failures apply to symmetrized integrals.

## 4. Direct Cox comparison

The counterexample can also be expressed directly in terms of Cox processes. Let $\zeta$ be a Cox process directed by $A$. Conditionally on $A$, its counts $C_n=\zeta(I_n)$ are independent Poisson variables of parameters $L_n$. Since the $L_n$ are independent with the same law, the $C_n$ are independent and identically distributed unconditionally. Diffuseness of $A$ gives
$$
\zeta^2 f_n=\binom{C_n}{2}.
$$
Moreover
$$
\mathbb P(C_n=2)\ge e^{-1}\cdot\frac18
\mathbb P(L_n\ge1/2)=e^{-3/2}/8.
$$
Infinitely many counts equal 2 almost surely, so $\zeta^2f=\infty$ almost surely, and the $\zeta^2f_n$ do not converge to zero in probability.

For the signed Cox measure $\widetilde\zeta$, the integral of $f_n$ has absolute value one whenever $C_n=2$. Hence $\widetilde\zeta^2 f_n$ also fails to converge to zero in probability. Consecutive differences of the signed truncated sums $\widetilde\zeta^2\sum_{n=0}^{N}f_n$ fail to converge to zero in probability, proving that these sums are not Cauchy in probability and the signed multiple integral of $f$ does not exist in the stated convention. This gives the direct tangential-Cox interpretation of the same failures and completes the proof.

## 5. Relation to the sequential-compensator theory

Kallenberg's 2017 paper [3, p. 23] explicitly refers to Problem 5 of the 2013 lecture. Its general comparison uses sequential compensators, with $\eta_1$ the original compensator of the first integrating process and $\eta_k$ the compensator of the $k$th process relative to the filtration
$$
\mathcal F_t\vee\sigma(\eta_1,\ldots,\eta_{k-1}).
$$
Theorem 6.1 (pp. 47–48) gives the positive existence and convergence criteria; Corollary 6.1 (p. 49) covers independent integrators using independent copies of their compensators. Theorem 6.2 (pp. 49–50) provides related one-sided signed-integral criteria under a maximum property. These results also appear in his 2017 monograph [4, Section 10.6, pp. 442–446, Theorem 10.34, Corollary 10.36 and Theorem 10.37]. Earlier work [2,5] develops the Poisson and Lévy integral criteria and decoupling methods.

In our example, the complete ordinary compensator $A$ determines the entire retained point configuration almost surely: if $L_n<1$ the unique retained point lies at $n+L_n$, and if $L_n=1$ there is no retained point (a deterministic endpoint is almost surely not an atom). Upon initially enlarging the filtration by $\sigma(A)$, all jump times and unit jump sizes are already known, so the second compensator is $\xi$ itself. Thus the sequential compensators for two copies of $\xi$ are $A$ and $\xi$, not $A$ and $A$.

For example, using the descending time convention of [4, p. 406] and reversing our kernel to $g(s,t)=f(t,s)$ gives $(A\otimes\xi)g=0$: once a retained point has occurred in its interval, the ordinary compensator has no mass strictly after that point in the same interval. This illustrates the extra information supplied by sequential compensation. The present counterexample refutes only the literal reuse of one ordinary compensator in 2013; it does not contradict the later sequential comparison or claim novelty for the general multiple-integration problem.

## References

1. O. Kallenberg, [Some Failures, Problems, and Conjectures from a Lifetime in Probability](https://www.math.uni-frankfurt.de/~ismi/Kallenberg_symposium/Presentations/Kallenberg.pdf#page=23), Kallenberg Symposium, Mittag-Leffler Institute, 24–28 June 2013, Problem 5.
2. O. Kallenberg and J. Szulga, [Multiple integration with respect to Poisson and Lévy processes](https://doi.org/10.1007/BF00333146), *Probability Theory and Related Fields* **83** (1989), 101–134.
3. O. Kallenberg, [Tangential existence and comparison, with applications to single and multiple integration](https://doi.org/10.19195/0208-4147.37.1.2), *Probability and Mathematical Statistics* **37** (2017), 21–52; [full text](https://www.math.uni.wroc.pl/~pms/files/37.1/Article/37.1.2.pdf).
4. O. Kallenberg, [Random Measures, Theory and Applications](https://doi.org/10.1007/978-3-319-41598-7), Probability Theory and Stochastic Modelling, vol. 77, Springer, 2017.
5. O. Kallenberg, [Some Uses of Point Processes in Multiple Stochastic Integration](https://doi.org/10.1002/mana.19911510102), *Mathematische Nachrichten* **151** (1991), 7–31.

## AI Usage

OpenAI Dot developed the counterexample and its proof.

## AI Reviewers

Two separate OpenAI Dot research agents independently checked the original formulation, the mathematical proof, and related literature; the second review was blind to the first verdict.
