# The Failure of a Scalar Fourier Criterion for Markov Random Walks (2001)

Alexey Kravatskiy

Research led by OpenAI Dot

Recurrence of a Markov random walk is not determined by the driving transition kernel, its stationary distribution and the characteristic function of the next increment conditional on the current state. We construct two walks with identical such data, one recurrent and one transient. A third, transient walk has a divergent scalar Fourier integral. These examples refute both directions of Alsmeyer's 2001 conjecture even under the hypotheses of the Fourier-operator theorem of Cénac, de Loynes, Offret and Rousselle, thereby answering their explicit comparison question.

## Original question

Let $(M_n,S_n)_{n\ge0}$ be a Markov random walk, with $S_0=0$ and increments $X_n=S_n-S_{n-1}$. Given the past, the law of $(M_n,X_n)$ depends only on $M_{n-1}$. Given the complete internal path, the increments are independent and their laws depend on the corresponding internal transitions. Suppose the driving chain has a unique stationary probability $\pi$. Write $\varphi(s,t)=E_s e^{itX_1}$, where $E_s$ means $M_0=s$.

[Alsmeyer (2001), Remark (e), p. 126](https://www.math.uni.wroc.pl/~pms/files/21.1/Article/21.1.6.pdf#page=4), conjectures recurrence if and only if

$$
(M_n,S_n)_{n\ge0}\ \text{is recurrent}\quad\Longleftrightarrow\quad
I_\varepsilon:=\int\pi(ds)\int_{-\varepsilon}^{\varepsilon}
  \operatorname{Re}\frac{1}{1-\varphi(s,t)}\,dt=\infty.
$$

Recurrence here means the scalar walk has a nonempty set of points approached arbitrarily closely infinitely often; transience means every bounded interval is visited only finitely often. We use integer-valued walks, whose recurrent set in our examples is all of $\mathbb Z$.

Cénac, de Loynes, Offret and Rousselle ([2017 preprint, p. 11](https://arxiv.org/pdf/1712.02999v1#page=11); [2020, p. 870, Eq. (2.14)](https://projecteuclid.org/journals/bernoulli/volume-26/issue-2/Recurrence-of-multidimensional-persistent-random-walks-Fourier-and-series-criteria/10.3150/18-BEJ1098.pdf#page=13)) explicitly restate this conjecture and ask for its comparison with their proved criterion (final Eq. (2.11)), which uses the leading eigenvalue of a Fourier-perturbed transition operator rather than the conditional characteristic function.

## Theorem

There exist two one-dimensional integer-valued Markov random walks with the same internal state space, strictly positive iid internal transition kernel, stationary probability $\pi$, and the same conditional characteristic functions $\varphi(s,t)$ for every $s,t$, one recurrent and the other transient. For both, $I_\varepsilon<\infty$ for every finite $\varepsilon>0$. There is also a transient walk with a two-state iid internal chain for which $I_\varepsilon=\infty$ for every $\varepsilon>0$. All three satisfy the probabilistic, spectral and sector assumptions of Cénac et al.'s 2020 Fourier-operator recurrence theorem on $L^2(\pi)$.

The failure of necessity also occurs for bounded increments with zero stationary mean.

## A heavy-tailed integer law

Let $V$ have the Sibuya probability generating function
$$
E z^V=1-\sqrt{1-z}=\sum_{k\ge1}a_kz^k,\qquad |z|<1.
$$
The binomial expansion gives $a_k=(-1)^{k+1}\binom{1/2}{k}>0$, and letting real $z\uparrow1$ shows $\sum_k a_k=1$. Let $H=V-\widetilde V$ for an independent copy $\widetilde V$, and let $\pi$ denote its law. Every integer is a difference of two positive integers, so $\pi(j)>0$ for every $j\in\mathbb Z$. The characteristic function of $H$ is
$$
\psi(t)=\left|1-\sqrt{1-e^{it}}\right|^2,\qquad 0\le \psi(t)\le1.
$$
The square root is on the principal branch, and the series extends to the boundary by absolute convergence. Setting $w=1-e^{it}$ gives
$$
1-\psi(t)=2\operatorname{Re}\sqrt w-|w|
=\sqrt{2(|w|+\operatorname{Re}w)}-|w|
\sim\sqrt{2|t|}\qquad(t\to0).
$$
Also $\psi(t)<1$ away from $2\pi\mathbb Z$, since equality in the modulus of the characteristic function would make $e^{itH}$ constant on its full integer support.

Let $(Z_n)$ be an independent iid sequence with $P(Z_n=0)=1/2$ and $P(Z_n=\pm1)=1/4$. Set $W_n=\sum_{k=1}^nZ_k$. The lazy symmetric walk $W$ visits every integer infinitely often almost surely, by the recurrence of the ordinary simple symmetric walk and the infinitely many nonzero steps. Its one-step characteristic function is $\chi(t)=(1+\cos t)/2$, so $1-\chi(t)\sim t^2/4$ at zero.

We use the following elementary transience estimate. Suppose iid integer increments have characteristic function $u$ satisfying
$$
|u(t)|\le 1-c\sqrt{|t|}\quad (0<|t|<\delta),\qquad
|u(t)|\le r<1\quad(\delta\le |t|\le\pi).
$$
Then the $n$-step sum $T_n$ has, by Fourier inversion,
$$
\sup_j P(T_n=j)\le\frac{1}{2\pi}\int_{-\pi}^{\pi}|u(t)|^n\,dt
 \le C(n^{-2}+r^n).
$$
Indeed, the small-$t$ integral is bounded by $2\int_0^\infty e^{-cn\sqrt t}\,dt=4/(c^2n^2)$. These probabilities are summable, so Borel–Cantelli gives transience. The same holds for a different initial increment independent of the later iid increments, by conditioning and the uniform bound.

## Two walks with identical data

Let the driving chain be iid on $\mathbb Z$ with law $\pi$, transition $P(s,\{y\})=\pi(y)>0$. When started at $s$, set $M_0=s$ and sample the subsequent $M_n$ independently. The unique stationary distribution is $\pi$, since every initial distribution becomes $\pi$ after one step. Let $(M'_n)$ be an independent iid copy, also independent of $(Z_n)$.

**Walk A.** Define $X_n^A=M_n-M_{n-1}+Z_n$. At each step the next pair is obtained by sampling $M_n$ and $Z_n$ independently, and, conditional on the complete internal path, the increments are independent with the stated transition-dependent laws. In particular this is a genuine Markov random walk, with
$$
S_n^A=M_n-M_0+W_n.
$$
Fix $M_0=s$ and $j\in\mathbb Z$. Conditional on the entire lazy-walk path, there are infinitely many times $n\ge1$ with $W_n=0$. At these times $S_n^A=j$ precisely when $M_n=s+j$, independent events of constant positive probability $\pi(s+j)$. Conditional Borel–Cantelli and then countable intersection over $j$ prove recurrence from every initial state. Even each joint state $(y,j)$ is visited infinitely often: use instead the times with $W_n=j-y+s$ and the events $M_n=y$. Moreover $S_n^A/n\to0$ in probability, since $W_n/n\to0$ almost surely and $M_n/n\to0$ in probability.

**Walk B.** Define $X_n^B=M'_n-M_{n-1}+Z_n$, keeping precisely the same driving chain. This is again Markov additive, with conditionally independent increments given the internal path. At stationarity the increments are iid, since the triples $(M'_n,M_{n-1},Z_n)$ are independent across $n$, with characteristic function $u_B(t)=\psi(t)^2\chi(t)$. The transience estimate applies: $1-u_B(t)\ge1-\psi(t)\ge c\sqrt{|t|}$ near zero and $\chi$ is bounded strictly below one away from zero in $[-\pi,\pi]$. A deterministic initial state only changes the first independent step, so B is transient from every initial state.

Yet for both A and B the conditional law of the next increment given the present state $s$ is the law of $H-s+Z_1$. Thus
$$
\varphi_A(s,t)=\varphi_B(s,t)=e^{-its}\psi(t)\chi(t),
$$
and their driving transitions and invariant probabilities coincide. Moreover, off $2\pi\mathbb Z$,
$$
0\le\operatorname{Re}\frac1{1-e^{-its}\psi(t)\chi(t)}
 \le \frac1{1-\psi(t)\chi(t)}
 \le \frac1{1-\psi(t)}.
$$
The last expression is $O(|t|^{-1/2})$ near zero, uniformly in $s$, with the same integrable singularity at integer multiples of $2\pi$ and bounded on compact subintervals away from them. Therefore $I_\varepsilon$ is finite for every finite $\varepsilon>0$. Walk A disproves necessity. More strongly, no criterion depending only on the common data $(P,\pi,(\varphi(s,t))_{s,t})$ can distinguish A and B. These data omit the coupling between each jump and the next internal state.

## Failure of sufficiency

Now take an iid driving chain uniform on $\{0,1\}$, independently sample $H_n$ and $Z_n$ at each step, and set
$$
X_n^C=Z_n+\mathbf{1}_{\{M_{n-1}=1\}}H_n.
$$
At stationarity the increments are iid symmetric with characteristic function
$$
u_C(t)=\chi(t)\frac{1+\psi(t)}2.
$$
The same transience estimate applies since $1-u_C(t)\ge (1-\psi(t))/2$ and $|u_C(t)|\le\chi(t)$. But in state zero, which has stationary mass $1/2$, $\varphi(0,t)=\chi(t)$ and $(1-\chi(t))^{-1}\sim4/t^2$. The real parts in the conjectured integral are nonnegative wherever defined. Hence $I_\varepsilon=\infty$ for every $\varepsilon>0$ in this transient walk.

For completeness, necessity fails even with bounded increments. Let the independent iid driving chain be uniform on $\{-1,1\}$ and set $X_n=M_{n-1}+Z_n$. These increments are iid at stationarity, centered and nondegenerate with finite variance, so the scalar walk is recurrent by the classical one-dimensional recurrence theorem. Nevertheless, for $s=\pm1$,
$$
\operatorname{Re}\frac1{1-e^{ist}\chi(t)}
=\frac{1-\chi(t)\cos t}
{(1-\chi(t)\cos t)^2+\chi(t)^2\sin^2t}.
$$
The numerator is $O(t^2)$ and the denominator is bounded below by $ct^2$ near zero. The same holds periodically around every multiple of $2\pi$, proving finiteness of $I_\varepsilon$.

## Comparison with the Fourier-operator criterion

Cénac et al.'s earlier Theorem 2.1 applies to an irreducible, aperiodic, positive recurrent countable internal chain, with aperiodic conditional jump distributions (not supported on a coset of a proper subgroup of $\mathbb Z^d$). Their operator assumptions require a Banach space containing constants and continuously embedded in $L^1(\pi)$, a spectral gap of the transition operator, norm continuity of the twisted operators, and peripheral spectrum consisting of eigenvalues. The sector condition is $|\operatorname{Im}\lambda(t)|\le K\operatorname{Re}(1-\lambda(t))$ near zero.

All internal chains here have strictly positive iid transition probabilities. Every state's marginal jump support contains consecutive integers; moreover the conditional jump support given a transition contains consecutive integers, so the original lattice span is exactly 1 and zero shift is permissible. Positive conditional randomness rules out null-homology. Use $L^2(\pi)$ for the operator space, and the previously defined probability $\pi$ on the relevant state space.

The Fourier operator is
$$
P_tf(s)=E_s[e^{itX_1}f(M_1)].
$$
For walks A and B these operators are respectively
$$
\begin{aligned}
 P_{A,t}f(s)&=\chi(t)e^{-its}\sum_y\pi(y)e^{ity}f(y),\\
 P_{B,t}f(s)&=\chi(t)\psi(t)e^{-its}\sum_y\pi(y)f(y).
\end{aligned}
$$
Applying to $s\mapsto e^{-its}$ gives the respective nonzero eigenvalues near zero
$$
\lambda_A(t)=\chi(t),\qquad
\lambda_B(t)=\chi(t)\psi(t)^2.
$$
The rest of the spectrum is zero. For C, $P_{C,t}f(s)=g_s(t)\sum_y\pi(y)f(y)$, with $g_0=\chi$ and $g_1=\chi\psi$, so $\lambda_C(t)=u_C(t)$. In the bounded example the corresponding eigenvalue is $\chi(t)\cos t$.

These operators are rank one, or zero when a prefactor vanishes. At zero they are projections onto constants, with a spectral gap. Constants belong to $L^2(\pi)$ and $\|f\|_1\le\|f\|_2$. Norm continuity follows from the continuity of the scalar characteristic functions and dominated convergence of the vectors $s\mapsto e^{\pm its}$ in $L^2(\pi)$: the norm difference of rank-one operators is bounded by the sum of products of the vector and functional norm differences. Finite-rank operators have only eigenvalues in the peripheral spectrum (including zero when the entire operator is zero). The leading eigenvalues are real, so the sector condition holds.

The known Fourier-operator criterion uses $\lim_{r\uparrow1}\int_{\mathcal V}\operatorname{Re}(1-r\lambda(t))^{-1}\,dt$ on a sufficiently small neighborhood $\mathcal V$ of zero. Our eigenvalues are nonnegative near zero, so this equals the integral of $(1-\lambda(t))^{-1}$ by monotone convergence. For A, $1-\lambda_A(t)\sim t^2/4$ and the integral diverges. For B and C, $1-\lambda(t)\asymp\sqrt{|t|}$ and the integral converges. Thus the earlier operator criterion correctly distinguishes the walks, whereas the scalar criterion does not. This answers their exact comparison question without asserting a new general Fourier recurrence theorem.

## Related work

Alsmeyer's Theorem 2 already proves recurrence in the zero-drift-in-probability, zero-shift setting, and the classical one-dimensional iid recurrence criteria are due to Chung and Fuchs (1951), Stone (1969) and Ornstein (1969). Schmidt (2006), Proposition 2, establishes recurrence invariance under the addition of a coboundary; Walk A is a concrete instance. We use these established principles without claiming novelty for them. The Sibuya distribution is also classical.

Alsmeyer and Buckmann (2018), immediately after Theorem 6.1 (author manuscript p. 17), explain why the stationary marginal increment distribution cannot in general determine fluctuation type; Example 11.3 (author manuscript p. 63) addresses tail disparity, and their Example 7.2 (p. 20) gives an embedded-walk versus full-walk oscillation discrepancy. These are related but distinct from the present pair, which shares the driving transition kernel and *every current-state conditional increment law* while having opposite recurrence behavior.

Rogers (1985) studied recurrence of additive functionals of Markov chains; the finite-mean stationary drift criterion is also described in Georgiou and Wade (2014), Eq. (3.3). The full Rogers article was not available for inspection. Berbee (1979), §2.3, establishes the classical recurrence dichotomy for ergodic stationary increments, and his Example 2.3.2 uses a nonergodic mixture; it does not supply two walks with a common strictly positive iid driving chain and identical conditional data. Hervé and Pène (2013) study planar recurrence using local limit theorems; Alsmeyer and Mukherjee (2023) investigate null-homology and tightness. The later work of de Loynes (2023) concerns the distinct setting of a null recurrent internal chain; its full text was not available.

The valid Fourier-operator criterion of Cénac et al. (2020) is prior. The present contribution is the explicit separation of that criterion from Alsmeyer's scalar conjecture and the demonstration that the proposed scalar data do not determine recurrence. We make no claim of novelty for the general Fourier-operator method.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope.

## References

- [Alsmeyer (2001)](https://www.math.uni.wroc.pl/~pms/files/21.1/Article/21.1.6.pdf#page=4)
- [Cénac et al. (2020)](https://doi.org/10.3150/18-BEJ1098)
- [Cénac et al. (2017 preprint)](https://arxiv.org/abs/1712.02999v1)
- [Schmidt (2006)](https://www.mat.univie.ac.at/~kschmidt/Publications/keane061228.pdf#page=2)
- [Alsmeyer and Buckmann (2018)](https://doi.org/10.1007/s10959-017-0778-9)
- [Rogers (1985)](https://www.jstor.org/stable/25050516)
- [Georgiou and Wade (2014)](https://arxiv.org/abs/1402.2558)
- [Berbee (1979)](https://ir.cwi.nl/pub/12694/12694D.pdf)
- [Hervé and Pène (2013)](https://doi.org/10.1007/s10959-012-0414-7)
- [Alsmeyer and Mukherjee (2023)](https://doi.org/10.1007/s10959-023-01249-6)
- [de Loynes (2023)](https://doi.org/10.1017/jpr.2022.73)
- K. L. Chung and W. H. J. Fuchs (1951), *[On the distribution of values of sums of random variables](https://doi.org/10.1090/memo/0006)*. Memoirs of the AMS, no. 6, 1–12.
- C. J. Stone (1969), *[On the potential operator for one-dimensional recurrent random walks](https://doi.org/10.1090/s0002-9947-1969-0238398-7)*. Transactions of the AMS 136, 413–426.
- D. Ornstein (1969), *[Random walks I](https://doi.org/10.1090/s0002-9947-1969-0238399-9) and [II](https://doi.org/10.1090/s0002-9947-69-99948-6)*. Transactions of the AMS 138, 1–43 and 45–60.
