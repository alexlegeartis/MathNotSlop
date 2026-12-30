# Equality of viscosity and canonical Hadamard subdifferentials (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every locally Lipschitz real-valued function on a separable real Hilbert space, the canonical Hadamard subdifferential agrees with the viscosity Hadamard subdifferential at every point. Every canonical subgradient is realized by a globally Lipschitz, concave, everywhere Hadamard-smooth local supporting function. The proof constructs a convex majorant of the negative remainder by conjugating a strictly convex penalty on a weakly compact dual ball. This answers the question posed by Borwein in 2008 and published in 2010.

## Original question and theorem
Borwein asked in his 2008 talks ([Borwein 2008a](https://carmamaths.org/resources/jon/Preprints/Talks/Variational%20Analysis/vanalysis.pdf#page=7); [Borwein 2008b](https://carmamaths.org/resources/jon/nz-vanalysis.pdf#page=6)) whether the canonical and viscosity Hadamard subdifferentials can differ for a Lipschitz function on the real Hilbert space $\ell^2$. His published survey ([Borwein 2010](https://carmamaths.net/resources/jon/vasurvey.pdf#page=12), Section 5.6, p. 106) formulates the question for locally Lipschitz functions. Borwein and Zhu ([Borwein–Zhu 1999](https://doi.org/10.1016/S0362-546X(98)00142-4), Section 14.3, p. 765) had earlier posed a related question for the directional-limit and viscosity Gâteaux subdifferentials on Hilbert space. We resolve that earlier question in the separable case also.

In a real Hilbert space $H$, a Hadamard derivative of $G$ at $z$ is a vector $y$ for which
$$
 \frac{G(z+tv)-G(z)}{t}\longrightarrow\langle y,v\rangle
$$
as $t\to0$, uniformly for $v$ in each norm-compact set $K\subseteq H$. We call $G$ Hadamard-smooth if it is Hadamard differentiable everywhere and its derivative is continuous for the seminorms $y\mapsto\sup_{v\in K}|\langle y,v\rangle|$ on the dual. This is the compact-bornology convention of ([Borwein–Zhu 1996](https://doi.org/10.1137/S0363012994268801)), not norm continuity of the derivative.

The canonical Hadamard subdifferential $\partial_H f(x)$ consists of the vectors $p$ satisfying, for every norm-compact $K$,
$$
 \liminf_{t\downarrow0}\inf_{v\in K}
 \left(\frac{f(x+tv)-f(x)}t-\langle p,v\rangle\right)\ge0.
\tag{1}
$$
Equivalently, the lower directional limit as $(t,w)\to(0^+,v)$ is at least $\langle p,v\rangle$ for every $v$; compactness gives the uniform formulation. The viscosity subdifferential $\partial_H^{\mathrm{vis}} f(x)$ consists of derivatives at $x$ of locally Lipschitz Hadamard-smooth supporting minorants $g$ with $g(x)=f(x)$ and $g\le f$ near $x$.

**Theorem.**
Let $H$ be a separable real Hilbert space and $f:H\to\mathbb R$ locally Lipschitz. Then
$$
 \partial_H^{\mathrm{vis}} f(x)=\partial_H f(x)\qquad(x\in H).
$$
In fact every $p\in\partial_H f(x)$ has a globally Lipschitz, globally concave, everywhere Hadamard-smooth supporting minorant $g$ with $g'(x)=p$.


## Finite-dimensional estimates
Fix $x$ and $p\in\partial_H f(x)$. Translate and subtract the affine part:
$$
 u(z)=f(x+z)-f(x)-\langle p,z\rangle,\qquad
 h(z)=\max\{-u(z),0\}.
$$
Thus $h(0)=0$ and $h$ is nonnegative and Lipschitz with some constant $L>0$ on a ball centered at zero. In every finite-dimensional subspace $E$, (1) on the compact unit sphere implies $h(w)=o(\|w\|)$ as $w\to0$ in $E$.

Choose an orthonormal basis $(e_j)$ of $H$, write $P_n$ for projection onto its first $n$ vectors and $Q_n=I-P_n$. In finite dimension put $P_n=I$ for all large $n$. Set $\varepsilon_n=L2^{-n}$. Choose radii $r_n>0$ decreasing to zero within the Lipschitz ball, with $r_{n+1}<r_n/2$, so that
$h(w)\le\varepsilon_n\|w\|$ whenever $w=P_nw$ and $\|w\|\le r_n$.
For $\|z\|\le r_n$ the Lipschitz bound gives
$$
 h(z)\le h(P_nz)+L\|Q_nz\|
 \le M_n(z):=\varepsilon_n\|z\|+L\|Q_nz\|.
\tag{2}
$$

## A convex majorant with a small dual penalty
Define the compact injective positive operator $Ae_j=2^{-j}e_j$. It satisfies $\|A\|\le1/2$, $\|AQ_n\|\le2^{-(n+1)}$. Put $q_n=2L2^{-n}$ and $b_n=\varepsilon_n r_{n+1}>0$. Define
$$
 a_k=2^{-k}\min\bigl(1,\min_{1\le j<k}b_j/q_j^2\bigr),\qquad
 \rho(t)=\sum_{k\ge1}a_k(t-q_k)_+^2\quad(t\ge0),
$$
omitting the inner minimum for $k=1$. The positive coefficients sum to at most one, so the series converges uniformly on bounded intervals. Consequently $\rho$ is continuous, convex and vanishes at zero. It is strictly increasing: for $0\le s<t$, choose $q_k<t$ and the $k$th summand increases strictly. It is strictly convex as well: for any $s<t$ and any strict convex combination $m=\theta s+(1-\theta)t$, choose $q_k<m$. If $s>q_k$, the $k$th term is strictly convex on the pair. Otherwise
$$
 (m-q_k)^2\le(1-\theta)^2(t-q_k)^2
 <(1-\theta)(t-q_k)^2,
$$
giving the strict convexity inequality. At $q_n$ only terms $k>n$ contribute, and their coefficients are at most $2^{-k}b_n/q_n^2$. Thus
$$
 \rho(q_n)\le b_n\sum_{k>n}2^{-k}\le b_n.
\tag{3}
$$

On the weakly compact ball $B=\{y:\|y\|\le4L\}$ set $\psi(y)=\rho(\|Ay\|)$ and
$$
 F(z)=\max_{y\in B}\{\langle z,y\rangle-\psi(y)\}.
\tag{4}
$$
The maximum exists because $A$ maps bounded weakly convergent nets to norm-convergent nets (approximate $A$ in operator norm by finite-rank operators). Hence $\psi$ is weakly continuous on $B$. The penalty is strictly convex: for distinct $y_1,y_2$, injectivity gives distinct images; unequal image norms give strictness from strict convexity of $\rho$ and the triangle inequality, whereas equal image norms give strictness from strict convexity of the Hilbert norm on its sphere and strict increase of $\rho$. There is therefore a unique maximizer $y(z)$. Since $\psi(y)=0$ only when $y=0$, we have $F(0)=0$ and $y(0)=0$. As a supremum of affine functions with slopes of norm at most $4L$, $F$ is globally convex and $4L$-Lipschitz.

For $0<\|z\|\le r_1$, take $n$ with $r_{n+1}\le\|z\|\le r_n$ and test (4) at
$$
 Y=2\varepsilon_n\frac{z}{\|z\|}
       +2L\frac{Q_nz}{\|Q_nz\|},
$$
where the second term is zero when $Q_nz=0$. We have $\|Y\|\le4L$, $\langle z,Y\rangle=2M_n(z)$, and
$$
 \|AY\|\le2\varepsilon_n\|A\|+2L\|AQ_n\|
 \le \varepsilon_n+L2^{-n}=q_n.
$$
Together with (3), and $b_n\le M_n(z)$, this gives
$$
 F(z)\ge 2M_n(z)-\rho(q_n)\ge M_n(z)\ge h(z).
$$
At zero equality holds. Thus $F$ majorizes $h$ throughout the closed $r_1$-ball.

## Hadamard smoothness and exact support
For norm convergence $z_i\to z$, the objectives in (4) converge uniformly on $B$ because their differences are bounded by $4L\|z_i-z\|$. Every weak subnet limit of $y(z_i)$ maximizes the limiting objective by weak continuity. Compactness and uniqueness hence give $y(z_i)\rightharpoonup y(z)$.

On any norm-compact set $K$ of directions, this convergence is uniform in the pairings: take a finite norm $\delta$-net of $K$, use weak convergence on the net, and note that $\|y(z_i)-y(z)\|\le8L$ bounds the approximation error by $8L\delta$. This proves continuity of the optimizer map for every compact-bornology seminorm.

The maximizing vectors at $z$ and $z+k$ bound the remainder:
$$
 0\le F(z+k)-F(z)-\langle k,y(z)\rangle
 \le\langle k,y(z+k)-y(z)\rangle.
\tag{5}
$$
Put $k=tv$, with $v$ in any fixed compact $K$. Dividing the absolute remainder by $|t|$ bounds it by
$\sup_{v\in K}|\langle v,y(z+tv)-y(z)\rangle|$.
Since $\|tv\|\le |t|\sup_{v\in K}\|v\|$, the seminorm continuity just proved makes this bound tend to zero for both signs of $t$. Thus $F$ is Hadamard-smooth with derivative $y(z)$ everywhere and derivative zero at the origin.

Define
$$
 g(x+z)=f(x)+\langle p,z\rangle-F(z).
$$
It is globally Lipschitz, concave and Hadamard-smooth. On $\|z\|\le r_1$, $F(z)\ge h(z)\ge-u(z)$ gives $g(x+z)\le f(x+z)$; at the origin there is equality and $g'(x)=p$. This establishes the formerly missing inclusion $\partial_H f(x)\subseteq\partial_H^{\mathrm{vis}}f(x)$. The reverse, already known in ([Borwein–Zhu 1996](https://doi.org/10.1137/S0363012994268801)), follows immediately by subtracting a supporting minorant in (1) and using its uniform directional differentiability.

For locally Lipschitz functions, the canonical Gâteaux lower directional inequality implies (1): if $t_j\downarrow0$ and $v_j\to v$, quotient differences at $v_j$ and $v$ after subtraction of the affine part are bounded by $L\|v_j-v\|$. Compactness then yields uniformity by a sequential contradiction. The converse follows by taking singleton direction sets. Our Hadamard-smooth minorant is Gâteaux-smooth and concave, so the earlier 1999 formulation also has equality in the separable case. This refers to the canonical directional-limit definition used in that paper, not the closure-based limiting subdifferential.

## Related results and scope
Borwein and Zhu ([Borwein–Zhu 1996](https://doi.org/10.1137/S0363012994268801)) established the direct viscosity-to-canonical inclusion and provided a non-Lipschitz counterexample (Example 2.5). Their later survey ([Borwein–Zhu 1999](https://doi.org/10.1016/S0362-546X(98)00142-4)) asks the related Hilbert-space question with concave test functions. Their monograph ([Borwein–Zhu 2005](https://doi.org/10.1007/0-387-28271-8)) discusses equality for Fréchet derivatives by a smooth concave support construction, and Ioffe ([Ioffe 2012](https://doi.org/10.1515/ana-2011-0003), Definition 7.4 and Propositions 7.5–7.6) presents the bornological inclusion and Fréchet equality. The directional-limit and viscosity Hadamard definitions are also distinguished in Penot's monograph ([Penot 2013](https://doi.org/10.1007/978-1-4614-4538-8_4)); we have not established the full scope of its relevant section.

Differentiability of convex conjugates and the role of uniqueness of maximizers are classical, including the perturbation approach of Borwein and Vanderwerff ([Borwein–Vanderwerff 2009](https://doi.org/10.68381/jca16042)). The substantive step here is to choose a weakly continuous strictly convex penalty with prescribed tiny values along the spectral tails, so that the resulting smooth convex conjugate majorizes the given remainder at the specified point. No novelty is claimed for conjugate differentiation itself. The 2008 and 2010 formulations and the separable part of the 1999 question are treated as one linked historical family. We make no assertion about nonseparable Hilbert spaces, norm-continuous derivatives, or non-Lipschitz functions.

## AI Usage
OpenAI Dot developed the proof and exposition.
## AI Reviewers
A separate OpenAI Dot research agent independently checked the original formulations, the mathematical proof, and related literature.
