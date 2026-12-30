# Strong continuity can fail under conditioning to survive forever (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A countable-state absorbing Markov chain satisfies the uniform quasi-stationarity assumptions of Champagnat and Villemonais, and its original semigroup is Feller on the compactification by the cemetery and strongly continuous on the killed space. Nevertheless, its conditioned Q-process has a uniform-norm discontinuity of size one for every positive time on a suitable indicator. This answers their Remark 3 (2014). In contrast, strong continuity on the entire bounded measurable-function space does transfer to the Q-process.

## Original question

Champagnat and Villemonais, [arXiv:1404.1349v2 Remark 3, p. 11](https://arxiv.org/pdf/1404.1349v2#page=11), ask whether strong continuity of the original absorbing Markov semigroup entails the uniform-norm convergence of its conditioned semigroup when $\eta f$ lies in the original space. [Version 1, p. 10](https://arxiv.org/pdf/1404.1349v1#page=10) asserted failure without an example; we supply an explicit counterexample satisfying Assumption (A).

## Explicit counterexample

Let $E=\{0,1,\dots\}$ be discrete, with a distinct absorbing cemetery $\partial$. From $0$ the process jumps to $\partial$ at rate one. From $n\ge1$ it jumps to $0$ at rate one and to $\partial$ at rate $q_n-1$, where $q_n=n^2+2$. Set $a_n=q_n-1=n^2+1$. Paths have at most two jumps, so the process is nonexplosive, càdlàg, almost surely absorbed, and has strictly positive survival from every living state at every finite time.

By conditioning on the first jump, the only nonzero living transition probabilities from $n\ge1$ are

$$
P_t(n,n)=e^{-q_nt},\qquad
P_t(n,0)=\int_0^t e^{-q_ns}e^{-(t-s)}\,ds
=\frac{e^{-t}-e^{-q_nt}}{a_n}.
$$

From $0$, $P_t(0,0)=e^{-t}$. The survival probabilities obey

$$
S_n(t)=e^{-t}\left(e^{-a_nt}+\frac{1-e^{-a_nt}}{a_n}\right)\le S_0(t)=e^{-t}.
$$

Choose $\nu=\delta_0$. At $t_0=1$, the conditional probability of state $0$ from $n\ge1$ is $(e^{a_n}-1)/(a_n+e^{a_n}-1)\ge1/2$, because $e^{a_n}\ge1+a_n$. From $0$ it is one. Thus Assumption (A1) holds with $c_1=1/2$ and (A2) holds with $c_2=1$ by the survival inequality. The unique quasi-stationary law is $\delta_0$, with decay exponent $\lambda_0=1$. The source's Proposition 2.3 gives the ground state, here explicitly

$$
\eta(0)=1,\qquad \eta(n)=a_n^{-1}\ (n\ge1),\qquad \eta(\partial)=0.
$$

Indeed $e^tS_n(t)-a_n^{-1}=(1-a_n^{-1})e^{-a_nt}$ tends uniformly to zero. The transform formula (3.1),

$$
Q_tf(x)=e^{\lambda_0 t}\frac{P_t(\eta f)(x)}{\eta(x)},
$$

now yields

$$
Q_t(0,0)=1,\qquad Q_t(n,n)=e^{-a_nt},\qquad Q_t(n,0)=1-e^{-a_nt}
\quad(n\ge1).
$$

## Continuity before and after conditioning

Let $P_t$ act on $c_0=C_0(E)$ with functions extended by zero at $\partial$. For $g\in c_0$,

$$
|P_tg(n)|\le |g(n)|+\frac{|g(0)|}{a_n},\qquad
|P_tg(n)-g(n)|\le2|g(n)|+\frac{|g(0)|}{a_n}.
$$

Both right sides tend to zero uniformly in $t\ge0$. On finitely many remaining coordinates the transition formula gives convergence to the identity as $t\downarrow0$. This proves invariance and strong continuity on $c_0$. On the compact one-point compactification $E\cup\{\partial\}$, subtract the constant cemetery value from any continuous function and use the same argument. The original conservative semigroup is Feller on the compactification.

Take $f=\mathbf1_{\{0\}}$, with $\eta f=f$ extended by zero at $\partial$. This product belongs to each of the strongly continuous spaces just described. Yet

$$
Q_tf(n)-f(n)=1-e^{-a_nt}\quad(n\ge1),\qquad \|Q_tf-f\|_\infty=1\quad(t>0).
$$

The normalized difference in the original question has norm $\max\{e^{-t},1-e^{-t}\}$, tending to one as $t\downarrow0$. This directly answers the question negatively. Moreover, on the restrictions to $E$ of continuous functions on the compactification, namely the convergent sequences, $Q_t$ is invariant: for $g$ convergent, $Q_tg(n)\to g(0)$ when $t>0$. Thus the discontinuity persists even on an invariant Banach space, rather than merely arising from failure to preserve $c_0$.

## The full bounded measurable space

Suppose instead that the original conservative Markov semigroup is strongly continuous on the entire space $B(S)$ of bounded measurable functions on $S=E\cup\{\partial\}$, in the uniform norm, under the source's kernel and absorption hypotheses. We give a direct kernel proof that in this case $Q$ is uniformly continuous on $B(E)$.

First $P$ is uniformly continuous in operator norm. Otherwise there are $\varepsilon>0$, times $t_j\downarrow0$ and states $x_j$ such that the signed countably additive measures

$$
\nu_j=p(x_j;t_j,\cdot)-\delta_{x_j}
$$

remain at least $2\varepsilon$ from zero in total variation norm. After decreasing $\varepsilon$ if necessary, choose measurable $A_j$ containing $x_j$ with $p(x_j;t_j,A_j)\le1-\varepsilon$; this follows from the total variation formula for a probability measure minus a point mass, replacing a positive-difference set by its complement if necessary. For each fixed measurable $A$,

$$
|\nu_j(A)|\le\|P_{t_j}\mathbf1_A-\mathbf1_A\|_\infty\longrightarrow0.
$$

The finite measure $\sum_j2^{-j}|\nu_j|$ dominates the sequence. By the Vitali–Hahn–Saks theorem, the measures are uniformly countably additive; in particular $\sup_j|\nu_j(C_k)|\to0$ for every disjoint sequence of measurable sets $C_k$.

Let $C_j$ be the atom containing $x_j$ of the sigma-field generated by the countably many sets $A_k$, obtained by intersecting the choices $A_k$ or $A_k^c$ containing $x_j$. It is measurable and contained in $A_j$, so $|\nu_j(C_j)|\ge\varepsilon$. These atoms are identical or disjoint. Infinitely many distinct atoms give a disjoint subsequence, contradicting uniform countable additivity. If only finitely many occur, one fixed atom repeats infinitely often, contradicting setwise convergence. Therefore $\epsilon_t=\|P_t-I\|\to0$.

For $g\ge0$ bounded measurable, apply the operator bound to the indicators $\mathbf1_{\{g\ge b\}}$ for $0<b<g(x)$, followed by $b\uparrow g(x)$, to obtain $P_tg(x)\ge(1-\epsilon_t)g(x)$. For sufficiently small $t$, the transform formula and $\lambda_0>0$ imply $Q_tf\ge(1-\epsilon_t)f$ for every bounded measurable $f\ge0$ on $E$. Since $Q_t$ is Markov, the positive operator $R_t=Q_t-(1-\epsilon_t)I$ has norm $\epsilon_t$, its value on the constant one. Hence

$$
\|Q_t-I\|\le2\epsilon_t\longrightarrow0.
$$

Both semigroups have bounded ordinary generators in this setting; differentiating the transform formula pointwise yields

$$
L_Qf=\lambda_0 f+\eta^{-1}L_P(\eta f).
$$

This agrees with the weak-generator identity in the source, Theorem 3.2.

## Related work

The transform formula and uniform survival asymptotic are from [Champagnat–Villemonais](https://doi.org/10.1007/s00440-014-0611-7). Their later [uniform convergence](https://arxiv.org/abs/1611.02473) and [general criteria](https://arxiv.org/abs/1712.08092) concern long-time behavior. The full-space companion uses the classical Vitali–Hahn–Saks theorem and is consistent with [Lotz (1985)](https://geodesic.mathdoc.fr/item/MZ_1985__190_173619/) and [van Neerven (1992), p. 525](https://doi.org/10.1090/S0002-9939-1992-1097355-X). No separate claim concerning Remark 2(2) is made.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.

[Bibliography](refs.bib)
