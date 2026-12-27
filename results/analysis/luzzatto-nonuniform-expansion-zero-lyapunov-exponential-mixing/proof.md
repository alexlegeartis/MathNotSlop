::: slopquestion
If a nonuniformly expanding map has an absolutely continuous invariant measure, is exponential decay of correlations equivalent to total expansion (a uniform positive lower bound on every Lyapunov exponent of every invariant probability measure satisfying the stated integrability condition)?
:::

# Construction and statement

Write $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ with its flat metric and normalized Lebesgue measure $m$. Let $$B(s)=\tfrac12(\cos(2\pi s)+\cos(4\pi s)),\qquad
 G(t)=\frac{\sin(2\pi t)}{4\pi}+\frac{\sin(4\pi t)}{8\pi},
 \quad u_s(t)=\frac{t+B(s)G(t)}2.$$ We have $G'=B$. The functions $u_s$ are strictly increasing bijections of $\mathbb R$; write $w_s$ for their inverses. Define $F(s,v)=(4s,w_s(v))$ modulo $\mathbb Z^2$.

::: theorem
**Theorem 1**. *The map $F$ is a real analytic degree-eight covering preserving $m$. It satisfies the nonuniform expansion condition of [@luzzatto2006], and for every $0<\alpha\le1$ there are $C_\alpha<\infty$ and $\theta_\alpha<1$ such that $$\left|\int\varphi(\psi\circ F^n)\,dm-\int\varphi\,dm\int\psi\,dm\right|
 \le C_\alpha[\varphi]_\alpha\|\psi\|_\infty\theta_\alpha^n$$ for every $\alpha$-Hölder $\varphi$ and bounded measurable $\psi$. Its unique absolutely continuous invariant probability is $m$, and it is topologically mixing. Nevertheless $(0,0)$ is a fixed point with Lyapunov exponents $\log4$ and $0$.*
:::

# Inverse branches and invariant measure

Writing $c=\cos(2\pi s)$ gives $B(s)=c^2+c/2-1/2$, so $-9/16\le B\le1$, with $B\le0$ on $[1/4,3/4]$. Set $$a(s,t)=\partial_tu_s(t)=\frac{1+B(s)B(t)}2,\qquad
 b(s,t)=\partial_su_s(t)=\frac{B'(s)G(t)}2.$$ Then $7/32\le a\le1$, which proves strict increase, surjectivity (the perturbation of $t/2$ is bounded), and analyticity of the inverse by the analytic implicit function theorem. Since $u_{s+1}=u_s$ and $u_s(t+2)=u_s(t)+1$, the map descends to a nonsingular analytic torus covering. Its eight inverse branches in local lifts are $$H_{ij}(x,y)=((x+i)/4,u_{(x+i)/4}(y+j))\pmod1,
 \quad 0\le i<4,\ 0\le j<2 .$$ They are distinct because $u_s(y+1)=u_s(y)+1/2$. Their positive inverse Jacobian weights are $p_{ij}(x,y)=a((x+i)/4,y+j)/4\ge7/128$. Since $\sum_{i=0}^3B((x+i)/4)=0$ and $B$ is periodic, $\sum_{ij}p_{ij}=1$. The transfer operator $$Lf(z)=\sum_{ij}p_{ij}(z)f(H_{ij}(z))$$ is Markov, dual to composition by $F$ by change of variables, and preserves the integral against $m$. In particular $m$ is invariant. Different lifts merely permute the terms.

At $(0,0)$, $u_0(0)=0$, $a=1$, and $b=0$, so $DF(0,0)=\operatorname{diag}(4,1)$. The point mass there violates total expansion.

# Nonuniform expansion in the original metric

The inverse-branch derivative is $$M(s,t)=\begin{pmatrix}1/4&0\\ b(s,t)/4&a(s,t)\end{pmatrix}.$$ We prove $\|M\|\le1$ everywhere and $\|M\|\le q=4/5$ when $s\bmod1\in[1/4,3/4]$. The bound $|B''|\le10\pi^2$ and Taylor's inequality, evaluated at displacement $B'(s)/(10\pi^2)$, give $B'(s)^2\le20\pi^2(1-B(s))$. Since $|G|\le3/(8\pi)$, $$b^2\le\frac{45}{64}(1-B(s)),\qquad
 1-a\ge\frac7{32}(1-B(s)).$$ For the second inequality, if $B(s)\ge0$ use $B(t)\le1$; otherwise use $B(s)B(t)\le81/256$ and $1-B(s)\le25/16$. Thus $b^2\le(45/14)(1-a)\le15(1-a^2)$. The lower diagonal entry of $I-M^{\mathsf T}M$ is $1-a^2$, and its determinant is $(15(1-a^2)-b^2)/16$. These show positive semidefiniteness by the Schur complement for $a<1$, and the case $a=1$ has $b=0$. On the specified strip, $a\le337/512$ and $b^2\le1125/1024$. In particular $$\|M\|^2\le \|M\|_F^2\le
 \frac1{16}+\frac{1125}{16384}+\left(\frac{337}{512}\right)^2
 =\frac{147953}{262144}<q^2 .$$ These derivative bounds apply to $DF^{-1}$ at the corresponding preimages. For a.e. starting point, the first coordinate under $s\mapsto4s\bmod1$ visits the strip with frequency $1/2$ (ergodicity of the base-four shift). Every other inverse derivative has norm at most one. Hence the lower limit of the averaged $\log\|DF^{-1}\|^{-1}$ is at least $-\tfrac12\log q>0$, exactly the required norm-based nonuniform expansion condition. This is stronger than asserting positivity of exponents only almost everywhere.

# Direct exponential mixing

Let $d$ denote torus distance and $D=\sqrt2/2$ its diameter. For two points $z,z'$ choose coordinate lifts whose differences are in $[-1/2,1/2]$. Matching the same inverse-branch labels gives distance at most $d(z,z')$ by the derivative bound on the straight segment of lifts. There is also always a matched label giving at most $qd(z,z')$: if $v\le w$ are the first-coordinate lifts, pick an integer $I$ in $[1-v,3-w]$, which has length at least $3/2$. Then the first coordinate of the branch with $i=I\bmod4$ stays in the good strip throughout the segment (integer shifts do not change the estimates).

Couple the two finite backward kernels. The matched mass for label $(i,j)$ is $$\min(p_{ij}(z),p_{ij}(z')).$$ Distribute the remaining masses jointly, for example independently. The total unmatched mass is $$\delta=\tfrac12\sum_{ij}|p_{ij}(z)-p_{ij}(z')|\le Kd(z,z')$$ for a uniform $K$, since the lifted weights have bounded derivatives. A good matched label has probability at least $p_*=7/128$. Lifts can be selected measurably by deterministic nearest-lift tie-breaking; no continuous global indexing of the branches is needed.

For $0<\alpha\le1$ choose $\varepsilon\in(0,D)$ small enough that $K\varepsilon\le p_*(1-q^\alpha)/2$, and use cost $\rho(d)=\min(1,(d/\varepsilon)^\alpha)$. For $d\le\varepsilon$, the next cost satisfies $$\mathbb E\rho(d_{\rm next})\le (1-\delta)\rho(d)
   -p_*(1-q^\alpha)\rho(d)+\delta
 \le \eta\rho(d),\quad
 \eta=1-p_*(1-q^\alpha)/2<1 .$$ Indeed $\delta/\rho(d)\le K\varepsilon^\alpha d^{1-\alpha}\le K\varepsilon$ for $d>0$; for identical points use the identical transition. For $d>\varepsilon$ the cost is at most one. This proves nonexpansion in expectation globally.

Take $N$ with $q^ND\le\varepsilon/2$. From any pair, the probability of $N$ successive good matches is at least $p_*^N$, and on that event $d_N\le\varepsilon/2$. For pairs initially farther than $\varepsilon$ this gives $\mathbb E\rho(d_N)\le1-p_*^N(1-2^{-\alpha})$. For closer pairs, the first step gives $\eta\rho(d)$ and subsequent steps do not increase the expectation. Thus for all pairs $$\mathbb E\rho(d_N)\le\kappa\rho(d_0),\qquad
 \kappa=\max\{\eta,1-p_*^N(1-2^{-\alpha})\}<1.$$ Iteration and the nonexpansion for remaining steps give $\mathbb E\rho(d_n)\le\kappa^{\lfloor n/N\rfloor}\rho(d_0)$.

Since $|\varphi(z)-\varphi(z')|\le[\varphi]_\alpha D^\alpha\rho(d(z,z'))$, this coupling of backward laws proves $$|L^n\varphi(z)-L^n\varphi(z')|\le [\varphi]_\alpha D^\alpha
 \kappa^{\lfloor n/N\rfloor}.$$ Integrate in $z'$ against $m$, using preservation of the integral; transfer duality then gives the desired correlation bound. Positivity and integral preservation make $L$ an $L^1$ contraction. Approximation by Lipschitz functions extends $L^n g\to\int g\,dm$ to every $g\in L^1$. An invariant density must equal its limit, so $m$ is the unique ACIP. Finally take nonnegative continuous functions supported in any two nonempty open sets; the correlation limit is positive, implying topological mixing.

# Scope and related work

The example refutes the original total-expansion equivalence, not the variant requiring an orbit neutral in all directions. No general mixing theorem is new: known expansion-time tail results [@gouezel2006] also apply here by the exponential low-visit tail for the base-four shift. Backward coupling and related deformations with indifferent points are classical [@kloeckner2020; @castrovarandas2013]. Targeted literature and answer-archive searches located no exact earlier answer in the stated analytic conservative setting; exhaustive priority is not asserted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the explicit conservative map and the elementary coupling estimates, checked the historical formulation, and screened current literature and mathematical answer archives. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent mathematical review by the coordinating OpenAI Dot agent checked the inverse covering, Fourier cancellation and invariance, Euclidean matrix estimates, orbit visits, matched lifts and truncated-metric contraction, uniqueness and the fixed-point exponents. No human peer review or Lean formalization is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
