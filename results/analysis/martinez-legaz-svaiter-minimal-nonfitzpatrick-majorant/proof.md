::: slopquestion
Must a pointwise-minimal proper convex majorant of the duality product on a nonreflexive Banach space be the Fitzpatrick function of a maximal monotone operator?
:::

::: theorem
**Theorem 1**. *There is a norm-closed subspace $L\subset c_0\times\ell^1$ such that its indicator $h=\iota_L$ is a pointwise-minimal proper convex function above $q(u,v)=\langle u,v\rangle$, yet $\{h=q\}=\{(0,0)\}$.*
:::

# Construction

All spaces and pairings are real. Choose distinct $t_n$ enumerating the rational numbers in $[0,1]$, and put $w_k=4^{-k-1}$ for $k\ge0$. Define $$(Sa)_k=\sqrt{w_k}\sum_n t_n^k a_n,\qquad
K(s,t)=\sum_{k\ge0}w_k s^kt^k=(4-st)^{-1}.$$ The bounded map $S:\ell^1\to\ell^2$ is injective: if $Sa=0$, the finite signed measure $\sum a_n\delta_{t_n}$ annihilates all polynomials and thus all continuous functions by polynomial approximation. Its adjoint satisfies $$(S^*b)_n=F_b(t_n),\qquad F_b(t)=\sum_{k\ge0}\sqrt{w_k}b_k t^k.$$ This series converges uniformly on $[0,1]$ by Cauchy--Schwarz. Every tail of $(t_n)$ is dense, so if $S^*b\in c_0$, the continuous function $F_b$ vanishes everywhere. Hence $\operatorname{ran}S^*\cap c_0=\{0\}$.

Define $A:\ell^1\to c_0$ by $$(Aa)_n=-K(t_n,t_n)a_n-2\sum_{j>n}K(t_n,t_j)a_j .$$ The bound $|(Aa)_n|\le(2/3)\sum_{j\ge n}|a_j|$ proves boundedness and membership in $c_0$. Absolute convergence of the double sums gives, as an identity into $\ell^\infty$, $$A+A^*=-2S^*S,\qquad \langle Aa,a\rangle=-\|Sa\|_2^2.$$ The reversed graph $L=\{(Aa,a):a\in\ell^1\}$ is closed in norm. Its indicator is proper, convex and above $q$.

# Minimality

Suppose $q\le g\le h$ with $g$ proper convex. Its restriction to each line in $L$ is finite and bounded above by zero, hence constant; $g(0)=0$ yields $g|_L=0$. Let $z=(u,v)\in\operatorname{dom}g$. Applying the majorization and midpoint convexity to $z$ and $(Aa,a)$ gives $$\langle u+A^*v,a\rangle-\|Sa\|^2\le C_z,
 \quad C_z=2g(z)-q(z).$$ Here $C_z\ge0$ by $a=0$. Scaling $a$ by arbitrary real numbers and optimizing gives $$|\langle u+A^*v,a\rangle|\le2\sqrt{C_z}\|Sa\|.$$ This bounded functional on $\operatorname{ran}S$ extends to the Hilbert space $\ell^2$, hence $u+A^*v=S^*b$ for some $b$. Consequently $u-Av=S^*(b+2Sv)$. The left side lies in $c_0$, the right in $\operatorname{ran}S^*$, so both vanish. Thus $z\in L$, $\operatorname{dom}g=L$, and $g=h$. The conclusion applies even without a lower semicontinuity assumption on $g$.

By injectivity, the equality set of $h$ is the singleton $(0,0)$. The equality set of a Fitzpatrick function of a maximal monotone operator is its graph [@fitzpatrick]. The singleton is not maximal monotone (it extends to $c_0\times\{0\}$), proving the claim.

# Scope

The annihilator of $L$ for the symmetric pairing is trivial: $u+A^*v=0$ implies $u-Av=2S^*Sv=0$ by the same transversality, then $Sv=0$ and $v=u=0$. Hence $L$ is dense in the strong times weak-star topology. The indicator is norm-lower-semicontinuous but not strong times weak-star lower semicontinuous. This is compatible with the 2010 partial affirmative theorem [@as]: the domain projection $A(\ell^1)$ is not closed, since otherwise $\ell^1$ would be isomorphic to a closed subspace of $c_0$, whose dual is separable. The issue was still discussed explicitly in the 2023 work of Eberhard and Wenczel [@ew].

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the moment-kernel construction and screened the historical question and related literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the operator identities, dual-space domains, Hilbert factorization and minimality argument, and revisited the source and priority records.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
