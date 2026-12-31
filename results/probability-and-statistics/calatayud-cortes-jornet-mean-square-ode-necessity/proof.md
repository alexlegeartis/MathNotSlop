# Unbounded coefficients in mean-square random differential equations (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A random linear differential equation can have a twice continuously mean-square differentiable solution for every square-integrable initial pair even when a coefficient is unbounded at an interior time. We construct such an equation with positive damping and an entire coefficient in every finite $L^p$ space. In contrast, if the data have square-integrable Taylor series, essential boundedness of the coefficient series is both necessary and sufficient for every square-integrable initial pair to have a mean-square analytic solution on the common Taylor disk. The necessity follows from uniform boundedness and compactness of normalized zero-free holomorphic Wronskians.

## Original question

On a complete probability space $(\Omega,\mathcal F,\mathbb P)$ consider the homogeneous random initial value problem

$$
 X''(t)+A(t)X'(t)+B(t)X(t)=0,\qquad
 X(t_0)=Y_0,\quad X'(t_0)=Y_1.
 \tag{1}
$$

Here $t\in I=(t_0-r,t_0+r)$, $r>0$, and $Y_0,Y_1\in L^2(\Omega)$. Mean-square derivatives are derivatives in the norm of $L^2(\Omega)$. The coefficients $A,B$ are stochastic processes with Taylor series about $t_0$. [Calatayud, Cortés and Jornet (2018)](https://arxiv.org/pdf/1811.07887v1#page=6) proved existence of a mean-square analytic solution when the coefficient series converge in $L^\infty(\Omega)$ and posed the following question.

> If there exists $t_1\in I$ such that $A(t_1)\notin L^\infty(\Omega)$ or $B(t_1)\notin L^\infty(\Omega)$, must there exist $Y_0,Y_1\in L^2(\Omega)$ such that (1) “has no mean square solution” on $I$?
>
> Calatayud–Cortés–Jornet, end of Section 2, p. 6 of the [arXiv version](https://arxiv.org/pdf/1811.07887v1#page=6); formulation paraphrased, with the solution type quoted verbatim. See also the [published article](https://doi.org/10.3390/mca23040076).

The distinction between mean-square and mean-square *analytic* solutions is essential here. We answer the stated question negatively. We also prove a converse to their sufficient theorem for solutions represented by a single mean-square Taylor series on the prescribed interval. Mere local real analyticity, with potentially changing centers and radii, is not the latter condition.

## A counterexample with positive damping

**Theorem 1.** There is a complete probability space and a positive stochastic process $A$ on $(-1,1)$, admitting an entire Taylor series in $L^p(\Omega)$ for every finite $p\ge1$, such that $A(1/2)\notin L^\infty(\Omega)$ but

$$
 X''(t)+A(t)X'(t)=0,\qquad X(0)=Y_0,\quad X'(0)=Y_1
$$

has a twice continuously mean-square differentiable solution for every $Y_0,Y_1\in L^2(\Omega)$. In particular the product $A(t)X'(t)$ is in $L^2(\Omega)$ for each $t\in(-1,1)$.

*Proof.* Put $a=1/2$. For each integer $n\ge1$ define on $[-1,1]$

$$
 g_n(t)=\sqrt{(t-a)^2+1/n}-(t-a),\qquad
 h_n(t)=\frac{1}{\sqrt{(t-a)^2+1/n}}.
$$

We have $0<g_n(t)<4$, $g_n(0)\ge1$, and $g'_n=-h_ng_n$, with $|g'_n|\le2$. By polynomial approximation choose a real polynomial $q_n$ with

$$
 \sup_{|t|\le1}|q_n(t)-h_n(t)|\le \frac14.
$$

Then $q_n(t)>0$ on $[-1,1]$ since $h_n(t)\ge 2/\sqrt{13}>1/2$, and $q_n(a)\ge\sqrt n-1/4$.

Take $\Omega=\{1,2,\ldots\}$ with all subsets measurable. Let

$$
 \begin{aligned}
 M_n&=1+\max_{|z|\le n}|q_n(z)|,\\
 Z&=\sum_{n\ge1}2^{-n}M_n^{-n},\\
 \mathbb P(\{n\})&=Z^{-1}2^{-n}M_n^{-n}.
 \end{aligned}
$$

This is a probability space with every atom of positive mass. Set $A(t,n)=q_n(t)$ and $B(t,n)=0$. Clearly $A(a)$ is not essentially bounded.

To check analyticity of the coefficient, fix arbitrary $R>0$ and $1\le p<\infty$. The quantity

$$
 C_{R,p}^p=\sum_{n\ge1}\mathbb P(\{n\})\max_{|z|\le R}|q_n(z)|^p
$$

is finite: for $n\ge\max(R,p)$ each term is at most $Z^{-1}2^{-n}$. Writing $q_n(z)=\sum_{k\ge0}a_k(n)z^k$ (with zero coefficients beyond the degree), Cauchy's estimate gives

$$
 \|a_k\|_p\le C_{R,p}R^{-k}.
$$

Thus the series for $A(z)$ converges absolutely in $L^p(\Omega)$ on $|z|<R$ and agrees with $q_n(z)$ on each atom. Since $R$ is arbitrary, $A$ is entire in every such $L^p$ space.

Now define

$$
 f_n(t)=\exp\left(-\int_0^t q_n(s)\,ds\right).
$$

Since $(\log g_n)'=-h_n$ and the approximation error is at most $1/4$, for $|t|\le1$,

$$
 e^{-1/4}\le\frac{f_n(t)}{g_n(t)/g_n(0)}\le e^{1/4}.
$$

In particular $0<f_n(t)\le 4e^{1/4}$, and

$$
 \begin{aligned}
 |f'_n(t)|=|q_n(t)f_n(t)|
 &\le e^{1/4}(h_n(t)+1/4)\frac{g_n(t)}{g_n(0)}\\
 &\le 3e^{1/4}.
 \end{aligned}
$$

Although $q_n(a)$ diverges, both the fundamental factor $f_n$ and its first derivative remain bounded uniformly in $n$ and $t$.

For arbitrary $Y_0,Y_1\in L^2(\Omega)$, including data dependent on $A$, put

$$
 X(t,n)=Y_0(n)+Y_1(n)\int_0^t f_n(s)\,ds .
$$

The pointwise derivatives are

$$
 X'(t,n)=Y_1(n)f_n(t),\qquad
 X''(t,n)=-Y_1(n)q_n(t)f_n(t).
$$

Both are genuine mean-square derivatives: by the mean value theorem the respective difference quotients are bounded by $4e^{1/4}|Y_1(n)|$ and $3e^{1/4}|Y_1(n)|$, independently of the increment. Pointwise convergence and dominated convergence applied to their squares yield convergence in $L^2$. The same bounds give continuity of the derivatives in $L^2$. All terms of the equation are in $L^2$, and the equation and initial conditions hold on every atom. Thus the original problem has a mean-square solution for every initial pair. Uniqueness on this probability space follows from scalar ordinary differential equation uniqueness, since evaluation at any positive-mass atom is continuous on $L^2$ and commutes with mean-square differentiation. ∎

## The exact analytic converse

Let $D_r=\{z\in\mathbb C:|z|<r\}$. By translation take $t_0=0$ in (1). A mean-square analytic solution on the prescribed interval will mean one Taylor series about 0 converging in $L^2$ for every real $|t|<r$.

**Theorem 2.** Suppose $A(t),B(t)$ are represented by Taylor series about 0 convergent in $L^2(\Omega)$ for every real $|t|<r$. Then the following are equivalent:

1. Every $Y_0,Y_1\in L^2(\Omega)$ admits a solution of (1) represented by a single $L^2$ Taylor series about 0 convergent for every real $|t|<r$.
2. The Taylor series of $A$ and $B$ converge in $L^\infty(\Omega)$ for every real $|t|<r$.

*Proof.* Sufficiency is the theorem of [Calatayud, Cortés and Jornet (Theorem 2.2, arXiv version)](https://arxiv.org/pdf/1811.07887v1#page=4). We prove necessity, then also give a short direct argument for sufficiency.

### Holomorphic sample solutions

For any $L^2$ power series $\sum_k c_k t^k$ converging for every real $|t|<r$, take $0<S<S'<r$. Convergence at $S'$ bounds the sequence $\|c_k\|_2(S')^k$, so $\sum_k\|c_k\|_2 S^k<\infty$. Since $\mathbb E|c_k|\le\|c_k\|_2$, Tonelli's theorem gives $\sum_k|c_k(\omega)|S^k<\infty$ almost surely. Taking countably many $S$ increasing to $r$, we obtain a samplewise holomorphic version on $D_r$. The series and its termwise first and second derivatives agree with the corresponding $L^2$ quantities at each fixed real point. Differentiation in norm follows from the same estimates on slightly larger disks.

Apply this to $A,B$ and restrict to their common full-measure set. Let $u(\omega,z),v(\omega,z)$ solve the sample equation on $D_r$ with normalized deterministic initial data $(1,0)$ and $(0,1)$, respectively. Their existence on the disk follows from the usual holomorphic linear ordinary differential equation theorem. Write

$$
 u(z)=\sum_{k\ge0}u_k z^k,\qquad
 v(z)=\sum_{k\ge0}v_k z^k.
$$

The coefficients are measurable, since the ordinary power-series recursion expresses each in terms of finitely many coefficients of $A,B$. The Wronskian

$$
 W=u v'-u'v
$$

is holomorphic, satisfies $W'=-AW$, and $W(0)=1$. It has no zeros on $D_r$.

Assume (1) of Theorem 2 and fix any initial pair $Y_0,Y_1$. Its mean-square Taylor solution $X$ has a sample holomorphic version by the preceding observation. At all rational real $t\in(-r,r)$, the equation in $L^2$ gives the corresponding sample equation almost surely, because the factors and their derivatives agree with the sample versions there. Restricting to a common full-measure set for these countably many identities and the initial conditions, the holomorphic function $X''+AX'+BX$ vanishes on a dense subset of the real interval. It vanishes throughout the disk by the identity theorem, giving

$$
 X(z)=Y_0u(z)+Y_1v(z)
$$

by uniqueness for the sample equation. In particular the $k$th Taylor coefficient of the $L^2$ solution is $u_kY_0+v_kY_1$ almost surely.

### Uniform estimates on complex subdisks

By taking $(Y,0)$ for arbitrary $Y\in L^2$, multiplication by $u_k$ defines an everywhere-defined linear operator on $L^2$. It has closed graph: from convergent input and output sequences take a common almost-sure convergent subsequence and use the pointwise multiplication identity. Hence it is bounded by the closed graph theorem. Its norm equals $\|u_k\|_\infty$, as can be seen by testing indicators of positive-measure sets on which $|u_k|$ exceeds a proposed smaller bound. Thus $u_k\in L^\infty$; the same reasoning for $(0,Y)$ gives $v_k\in L^\infty$. This multiplication argument also occurs in the earlier counterexamples of [Jornet et al., Examples 2.2–2.3](https://arxiv.org/pdf/1909.05907v1#page=5).

At every real $0<S<r$, convergence of the Taylor series for every pair $(Y,0)$ implies

$$
 \|S^k u_kY\|_2\longrightarrow 0.
$$

Apply the uniform boundedness principle to the sequence of multiplication operators $Y\mapsto S^ku_kY$. It yields

$$
 \sup_k S^k\|u_k\|_\infty<\infty,\qquad
 \sup_k S^k\|v_k\|_\infty<\infty,
$$

where the second assertion follows from $(0,Y)$. Intersecting the full-measure sets for countably many $S$ increasing to $r$ and all $k$, we obtain a single full-measure set $\Omega_*$. On this set, summation of the coefficient bounds shows that $u,v$ and their first and second derivatives are uniformly bounded in $\omega$ on each compact subdisk of $D_r$. In particular their Wronskians are uniformly bounded on compact subdisks.

For every $R<r$ we claim

$$
 \inf_{\omega\in\Omega_*,\,|z|\le R}|W(\omega,z)|>0.
 \tag{2}
$$

If not, choose $\omega_j\in\Omega_*$ and $|z_j|\le R$ with $W(\omega_j,z_j)\to0$. Pass to a subsequence with $z_j\to z_*$, and then use Montel's theorem to extract a further subsequence of Wronskians converging locally uniformly on $D_r$ to a holomorphic $W_*$. As $W_*(0)=1$ and each Wronskian is zero-free, Hurwitz's theorem implies $W_*$ is zero-free. Local uniform convergence on a compact disk containing the points $z_j$ contradicts this, since $W_*(z_*)=0$. This proves (2).

### Recovery of the coefficients

Solving the two fundamental equations for $A,B$ gives

$$
 A=\frac{u''v-v''u}{W},\qquad
 B=\frac{u'v''-v'u''}{W}.
$$

The numerators are uniformly bounded on every compact subdisk, and (2) gives a uniformly positive lower bound for $|W|$ there. Consequently $A$ and $B$ are bounded uniformly on $\Omega_*\times\{|z|\le R\}$ for every $R<r$. Their sample Taylor coefficients agree with their original $L^2$ Taylor coefficients, by construction. Cauchy's estimates show that if $A=\sum a_k z^k$ and $B=\sum b_k z^k$, then

$$
 \|a_k\|_\infty\le C_R R^{-k},\qquad
 \|b_k\|_\infty\le C_R R^{-k}
$$

for a finite $C_R$. Taking $|t|<R<r$, both series therefore converge absolutely in $L^\infty$ at $t$. This proves (2) of Theorem 2.

Conversely, from (2) of Theorem 2 we have uniform bounds on the complex sample coefficients on each smaller disk, by the same norm-series estimate and a countable full-measure intersection. In first-order form the sample system has coefficient matrix

$$
 \begin{pmatrix}0&1\\-B&-A\end{pmatrix}.
$$

The fundamental matrix is holomorphic; integrating along radial line segments and applying Gronwall's inequality bounds it uniformly over the full-measure sample set on each compact subdisk. Cauchy's estimates then bound the Taylor coefficients of $u,v$ by constants times $R^{-k}$. Their linear combination with any $L^2$ initial data thus has an $L^2$ Taylor series converging absolutely on every smaller disk, and termwise differentiation yields a solution of (1) in $L^2$. This gives (1) of Theorem 2. ∎

The theorem proves exactly the coefficient necessity appropriate to the common-radius analytic problem. It does not impose that necessity on the ordinary mean-square solutions constructed in Theorem 1.

## Related Work

[Calatayud et al. (2018), Theorem 3.3](https://doi.org/10.1186/s13662-018-1848-8) gave the antecedent sufficient conditions for random second-order analytic equations; the original question [Calatayud–Cortés–Jornet (2018), Theorem 2.2](https://arxiv.org/pdf/1811.07887v1#page=4) recast those hypotheses as convergence in $L^\infty$. [Strand (1970), pp. 541–542](https://doi.org/10.1016/0022-0396(70)90100-2), cited by those authors, treated the obstruction associated with an unbounded constant coefficient in the first-order problem. [Jornet, Calatayud, Le Maître and Cortés (2019/2020), Section 2 and Examples 2.2–2.3](https://arxiv.org/pdf/1909.05907v1#page=5) repeated the 2018 question and gave constant-coefficient examples of failure of mean-square solvability, using the multiplication closed graph argument. The same examples appear in [Jornet's thesis, Examples 3.6–3.7, pp. 32–34](https://riunet.upv.es/server/api/core/bitstreams/21f29b94-5674-410a-b5ee-c591d3c43e53/content#page=60). They show that dropping boundedness can lead to failure. Also, [Jornet, Lemma 7.3, pp. 142–143](https://riunet.upv.es/server/api/core/bitstreams/21f29b94-5674-410a-b5ee-c591d3c43e53/content#page=170) already used Liouville's formula to bound the Wronskian of the normalized real fundamental solutions from below on compact time intervals, assuming in advance that the coefficient $A$ has an $L^\infty$ power series. In contrast, the analytic converse here derives such a bound from universal mean-square analytic solvability, without assuming bounded coefficients, by combining uniform boundedness of the Taylor coefficients with Montel's and Hurwitz's theorems on the complex disk. Our nonconstant positive-damping counterexample establishes universal ordinary mean-square solvability despite an unbounded coefficient.

For particular equations, higher moments of the initial data can replace boundedness hypotheses on coefficient distributions, as in Jornet's work on the random Legendre equation in [2021](https://doi.org/10.1016/j.amc.2020.125638) and [2024](https://doi.org/10.1002/mma.9847). These are distinct from universal solvability for all $L^2$ initial data without independence assumptions. The abstract of [Zeghdoudi, Kerker and Boduroglu (2026)](https://doi.org/10.1016/j.cam.2026.117379) describes Frobenius expansions in the positive-damping case and numerical density estimation for Lindley-type laws. We could not inspect the full article, and make no claim about its contents beyond that scope.

## AI Usage

OpenAI Dot developed the positive-damping counterexample and the common-radius analytic necessity argument, and examined the original question and related literature.

## AI Reviewers

Two independent OpenAI Dot reviewers checked the source question, the counterexample, the common-radius analytic characterization and the related literature.

[References](refs.bib)
