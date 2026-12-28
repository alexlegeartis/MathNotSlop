# The exact obstruction to order-monotone modular projections (2012)

## Problem and theorem

> **Paraphrase.** Are the lower and upper four-element properties necessary, as well as sufficient, for the two universal projection order properties? [Micherda (2012), Problem 3.8, p. 177](https://opuscula.agh.edu.pl/vol32/1/art/opuscula_math_3214.pdf#page=7).

In [Problem 3.8, p.177](https://opuscula.agh.edu.pl/vol32/1/art/opuscula_math_3214.pdf#page=7), Bartosz Micherda asks whether convexity is necessary as well as sufficient for universal isotonicity of projections and antiisotonicity of antiprojections onto sublattices, and asks the equivalent necessity question for the lower and upper four-element properties. His [2015 follow-up](https://journals.bg.agh.edu.pl/OPUSCULA/2015.35.2/OpMath.2015.35.2.191.pdf#page=3) gives an affirmative result under additional matching-profile hypotheses. We resolve the unrestricted modular formulation and give the precise exception to convexity in the original setting.

Let $\Phi(t,s)$, $s\ge0$, be finite, measurable in $t$, and continuous and nondecreasing in $s$, with $\Phi(t,0)=0$ and $\Phi(t,s)>0$ for $s>0$, on a positive measure space $(\Omega,\Sigma,\mu)$. Set
$$
\rho(f)=\int_\Omega\Phi(t,|f(t)|)\,d\mu(t),\qquad
L=L^\Phi=\{f:\lim_{\lambda\downarrow0}\rho(\lambda f)=0\}.
$$
Functions are identified almost everywhere. This is the real vector lattice of the source; it has the ideal property by monotonicity of $\Phi$.

For a nonempty sublattice $D\subset L$, let $P_D(x),P_D^a(x)$ be the minimizers and maximizers of the loss $\rho(x-d)$ over $d\in D$. Isotonicity means that for $x\ge y$ with both projection sets nonempty, some $w\in P_D(x)$, $z\in P_D(y)$ satisfy $w\ge z$; antiisotonicity of antiprojections requires instead $w\le z$ for a pair of maximizers. The lower and upper four-element properties are, for all $x\ge y$ and $w,z\in L$,
$$
\begin{aligned}
\rho(x-w)+\rho(y-z)&\ge\rho(x-(w\vee z))+\rho(y-(w\wedge z)),\quad\text{(L)}\\
\rho(x-w)+\rho(y-z)&\le\rho(x-(w\wedge z))+\rho(y-(w\vee z)).\quad\text{(U)}
\end{aligned}
$$
The meet and join here are pointwise minimum and maximum.

**Theorem.** For every such modular, (L) and (U) are equivalent. The following three conditions are equivalent:

1. All $P_D$ are isotonic.
2. All $P_D^a$ are antiisotonic.
3. Either $\dim_{\mathbb R}L\le1$ or (L) holds.

Under assumption (*) in the original 2012 article, the common condition is therefore precisely that $\dim L\le1$ or $\Phi(t,\cdot)$ is convex for every $t\in\Omega$, by the original Theorem 3.5. The modular theorem itself requires neither (*) nor any further assumption on the measure space.

## Proof

**Known sufficiency with extended costs.** Suppose (L) holds and $w\in P_D(x),z\in P_D(y)$ for $x\ge y$. For finite minimum costs, (L) implies $w\vee z$ minimizes at $x$ and $w\wedge z$ minimizes at $y$: their cost sum is at most the sum of the two minima and neither can be smaller than its respective minimum. If either minimum is infinite, every element of $D$ minimizes that cost, so select a common minimizer. For (U) and finite maxima, the meet maximizes at $x$ and the join at $y$, by the same reasoning with reversed inequalities. If at least one maximum is infinite, (U) forces at least one of the meet cost at $x$ or the join cost at $y$ to be infinite. If the meet maximizes at $x$, use it and the original maximizer at $y$; if the join maximizes at $y$, use the original maximizer at $x$ and the join. In either case these are ordered correctly, also when both original maxima are infinite. These implications are established antecedents (as recalled in the original source, p.176).

**Localization of a failure.** Suppose either (L) or (U) fails for $x,y,w,z\in L$, $x\ge y$. The corresponding scalar inequality must fail on a measurable set $E$ of positive measure, even if some of the integral costs are infinite. Otherwise the pointwise inequality would integrate to the stated one. On $E$ the profile is nonconvex: a convex nondecreasing $\Phi(t,\cdot)$ yields a convex even function $\tau(s)=\Phi(t,|s|)$, whose increments of a fixed nonnegative length are nondecreasing in the initial point. For instance, for $w\le z$ this gives $\tau(x-w)-\tau(x-z)\ge\tau(y-w)-\tau(y-z)$, the nontrivial comparison; exchanging $w,z$ gives the other case.

Continuity and failure of midpoint convexity give rational $0\le a<c$, $h>0$, and a positive rational $\eta$ for which
$$
\Phi(t,a+h)-\Phi(t,a)
\ge\Phi(t,c+h)-\Phi(t,c)+\eta
\tag{1}
$$
on a measurable subset $E'\subset E$ of positive measure: countably many such choices cover $E$. On $E$, $f=|x|+|y|+|w|+|z|$ is positive, and $f\in L$. Choose $\lambda>0$ such that $\rho(\lambda f)<\infty$. The sets $E'\cap\{\Phi(t,\lambda f(t))\ge1/m\}$, $m\in\mathbb N$, cover $E'$; one has positive measure, and all have finite measure bounded by $m\rho(\lambda f)$. On that set further intersect with $\{\Phi(t,c+h)\le M\}$ for a sufficiently large integer $M$, obtaining a measurable set $A$ of positive finite measure retaining (1).

The function $\psi_A(s)=\int_A\Phi(t,s)\,d\mu(t)$ is finite, continuous and nondecreasing on $[0,c+h]$, by dominated convergence, and it retains the strict reversed increment (1). The indicators of measurable subsets of $A$ belong to $L$ by the same dominated-convergence argument at small scales. Set $y'=(a+h)1_A,\ x'=(c+h)1_A,\ w'=0,\ z'=h1_A$. Then
$$
\rho(x'-w')+\rho(y'-z')
=\psi_A(c+h)+\psi_A(a)
<\psi_A(c)+\psi_A(a+h)
=\rho(x'-z')+\rho(y'-w').
$$
Since $w'\le z'$, this contradicts (L); swapping $w',z'$ contradicts (U). Thus failure of either implies failure of both, proving their equivalence without subtracting infinite integrals.

**A disjoint support.** Assume $\dim L\ge2$. If $A$ is not an atom, choose $A_1\subset A$ with both $A_1,A\setminus A_1$ of positive measure and take $g=1_{A\setminus A_1}$. If $A$ is an atom, put $A_1=A$. Every real measurable function is essentially constant on a finite-measure atom: its inverse images of rational half-lines have either zero or full measure, and these countably many sets determine its essential value. Since $1_A\in L$ and $\dim L\ge2$, take $f_0\in L$ not a real multiple of $1_A$ and put $g=|f_0|1_{\Omega\setminus A}$. The ideal property gives $g\in L$ and $g\ne0$ (otherwise $f_0$ would be constant on $A$ and zero elsewhere).

In either case $g\in L$, $g\ge0$, $g\ne0$, and its support is disjoint from $A_1$. The scalar $\psi(s)=\int_{A_1}\Phi(t,s)\,d\mu(t)$ retains the strict reversed increment. Choose $b_0>0$ with $\rho(b_0g)<\infty$. Then $G(b)=\rho(bg)$, $0\le b\le b_0$, is continuous and nondecreasing by dominated convergence, and $G(0)=0<G(b_0)$.

**Failure of both operators.** Subdivide $[a,a+h]$ and $[c,c+h]$ into $N$ equal intervals of length $\delta=h/N$. Their total increments are strictly reversed; some $j\in\{0,\ldots,N-1\}$ gives $u=a+j\delta$, $v=c+j\delta$ with
$$
d_1=\psi(u+\delta)-\psi(u)>\psi(v+\delta)-\psi(v)=d_2\ge0.
$$
By uniform continuity on the compact interval these increments tend uniformly to zero as $N\to\infty$. Choose $N$ large so that $d_1<G(b_0)$, and a $b\in(0,b_0)$ with $G(b)=(d_1+d_2)/2$. Put
$$
w_0=0,\quad z_0=\delta1_{A_1}+bg,\quad D=\{w_0,z_0\},\quad
x_0=(v+\delta)1_{A_1},\quad y_0=(u+\delta)1_{A_1}.
$$
The elements $w_0,z_0$ are distinct and comparable, so $D$ is a sublattice, and $x_0\ge y_0$. All four costs are finite. By disjointness of the supports,
$$
\rho(y_0-w_0)-\rho(y_0-z_0)=d_1-G(b)>0,\qquad
\rho(x_0-w_0)-\rho(x_0-z_0)=d_2-G(b)<0.
$$
Hence $P_D(y_0)=\{z_0\}$, $P_D(x_0)=\{w_0\}$; simultaneously $P_D^a(y_0)=\{w_0\}$, $P_D^a(x_0)=\{z_0\}$. Both order properties fail, witnessed by the same two-point sublattice.

**Dimension one.** Choose a nonzero positive generator of $L$. The resulting scalar line has its ordinary order, and the loss between real numbers $r,s$ is $F(|r-s|)$ for a nondecreasing $F:[0,\infty)\to[0,\infty]$. If $x\ge y$ and $w,z$ minimize at $x,y$, respectively, only $w<z$ requires attention. If $x\ge(w+z)/2$, then $z$ also minimizes at $x$; otherwise $y\le x<(w+z)/2$ and $w$ also minimizes at $y$. Thus a common minimizer can be used. For maximizers, the only problematic order is $w>z$; if $y\le(w+z)/2$, then $w$ also maximizes at $y$, and otherwise $x\ge y>(w+z)/2$ makes $z$ also maximizing at $x$. This uses only monotonicity, allowing plateaux, infinite costs and arbitrary nonempty subsets with attained optima. Dimension zero is trivial. A single atom of measure one with $\Phi(t,s)=\sqrt{s}$ satisfies (*) and is nonconvex, while the two universal order properties hold; the necessary condition therefore fails literally in dimension one. This completes the proof.

## Related Work and exact scope

Micherda's 2015 Theorem 3.4 uses new assumption (**) requiring two disjoint sets of equal positive finite measure on which four prescribed profile values approximate those of the same profile. Remark 3.5 localizes that paired-profile condition. For sequence spaces his Theorem 3.6 gives a sufficient pair of cross-increment inequalities (3.2) with common $a,h,c$. Those results are credited as prior answers under additional hypotheses.

To see the distinction, take counting measure on $\mathbb N$, $\Phi(1,s)=s+\varepsilon(1-e^{-s})$ for $0<\varepsilon\le1$, and $\Phi(i,s)=s^2$ for $i\ge2$. Assumption (*) holds by singletons, while (**) fails at the distinct profile at index 1. No pair satisfies (3.2): two quadratic profiles have increasing increments; for the distinct pair, write $I_i(t)=\Phi(i,t+h)-\Phi(i,t)$. For $c>a>0$, $h>0$, the conditions (3.2) would imply $I_1(a)/I_1(c)>I_2(c)/I_2(a)$, whereas
$$
\frac{I_1(a)}{I_1(c)}
\le1+\varepsilon(c-a)e^{-a}\frac{1-e^{-h}}h
<1+\frac{2(c-a)}{2a+h}
=\frac{I_2(c)}{I_2(a)},
$$
using $\varepsilon e^{-a}(1-e^{-h})(2a+h)/h\le e^{-a}(2a+1)<2$. Yet both operator properties fail by the theorem. The residual general classification is the result, not a new count for dimension one or for the earlier conditional positive theorem.

AI Usage: OpenAI Dot derived the classification and proof. AI Reviewers: a different OpenAI Dot agent independently checked the primary sources, proof and scoped priority. No human or formal verification is claimed.

