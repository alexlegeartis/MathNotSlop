# A mixed-error Wright decomposition on arbitrary intervals (2001)

We prove a quantitative refinement of the affirmative answer to Páles's 2001 question on mixed-error Wright convexity. A two-point convexity inequality with errors $4\delta$ and $4\varepsilon t(1-t)|x-y|$ implies a decomposition into additive, convex, bounded and Lipschitz terms, with separate bounds $2\delta$ and $4\varepsilon$ on the last two terms. The bounds hold on arbitrary open intervals without measurability assumptions. A rotation argument preserves the mixed error when passing to an ordinary approximate convexity inequality.

Let $I$ be an open real interval, let $\delta,\varepsilon\ge0$, and let $f:I\to\mathbb R$. Suppose, for all $x,y\in I$ and $t\in[0,1]$, that
$$
 f((1-t)x+ty)+f(tx+(1-t)y)
 \le f(x)+f(y)+4\delta+4\varepsilon t(1-t)|x-y|.\tag{1}
$$
Páles asked the following question in 2001 and credited Mrowiec for the case $\varepsilon=0$.

> Does (1) imply a decomposition $f=A+g+h+l$ with $A$ additive, $g$ convex, $h$ bounded and $l$ Lipschitz?
>
> [Páles, Problem 4, p. 21 (2001 meeting report)](https://icfei.uken.krakow.pl/08ICFEI/report.pdf#page=21) and [p. 83 (2002 printed report)](https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/5707/AF013--06--Report-of-Meeting.pdf?isAllowed=y&sequence=1#page=21) (paraphrased).

The qualitative question on arbitrary open intervals was answered in [Note 600](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/pales-approximate-wright/note.pdf) (22 December 2026), which obtained an ordinary approximate convexity inequality with distance-error coefficient $8\varepsilon$. We retain the rotation method but sharpen this coefficient to $4\varepsilon$.

**Theorem 1.** Under (1), there exist an additive map $A:\mathbb R\to\mathbb R$, a convex function $g:I\to\mathbb R$, and functions $h,l:I\to\mathbb R$ such that
$$
 f=A+g+h+l,\qquad \|h\|_\infty\le2\delta,\qquad |l(x)-l(y)|\le4\varepsilon|x-y|\quad(x,y\in I).
$$

*Proof.* The main point is to remove a single additive map without any global bound on the defect, then to pass from the two-point inequality to a one-point chord estimate. If the interval is empty the result is vacuous; otherwise fix $p\in I$.

For $R>|p|$ let $J_R=I\cap(-R,R)$. On this bounded open interval the error in (1) is bounded by $4\delta+2\varepsilon R$, since $t(1-t)\le1/4$. Mrowiec's [uniform stability theorem](https://doi.org/10.1007/s000100300010) gives an exact Wright-convex function at bounded distance from $f$ on $J_R$ (use dimension one and constant defect $B=4\delta+2\varepsilon R+1$, with the theorem's error parameter $B/2$). Ng's exact decomposition theorem (1987, Corollary 5), also stated and proved by [Páles (2020), p.143](https://arxiv.org/pdf/1912.13126v1#page=2), then gives $f=A_R+g_R+b_R$ there, with $A_R$ globally additive, $g_R$ convex on $J_R$ and $b_R$ bounded.

Normalize each $A_R$ by subtracting $A_R(1)x$ and absorbing this linear function into $g_R$. Each normalized additive map vanishes at $1$. Two windows overlap on an open interval about $p$. On any compact subinterval of positive length of the overlap, the difference of the two normalized additive maps is bounded, because finite convex functions are continuous in the interior and the bounded terms are bounded there. An additive real function bounded on an interval of positive length is continuous at zero by translation and integer amplification, and is linear by rational density. Here its value at $1$ is zero, so the normalized maps all agree. Denote the common map by $A$. Every compact subinterval of $I$ is contained in some $J_R$, hence the residual $u=f-A$ is bounded on every such subinterval and is locally bounded. The additive contributions to the two sides of (1) cancel, because the two inner arguments sum to $x+y$. Thus $u$ satisfies (1).

For $h,k>0$ with $a,a+h+k\in I$, write $\Delta_hu(a)=u(a+h)-u(a)$. Applying (1) to the two outer endpoints gives
$$
 \Delta_hu(a)-\Delta_hu(a+k)\le E(h,k),\qquad E(h,k)=4\delta+4\varepsilon\frac{hk}{h+k}.\tag{2}
$$
The error is nonnegative, symmetric and nondecreasing in each argument, because $hk/(h+k)$ has these properties on the positive quadrant.

We show that whenever a locally bounded $u$ satisfies the difference inequality in (2) for any such error $E$, its value at $a+h$ exceeds the chord between $a$ and $a+h+k$ by at most $E(h,k)$. Put $L=h+k$ and subtract the chord after translating $a$ to zero:
$$
 U(s)=u(a+s)-(1-s/L)u(a)-(s/L)u(a+L),\quad 0\le s\le L.
$$
The function $U$ is bounded on $[0,L]$, has $U(0)=U(L)=0$, and satisfies the same difference inequality on this interval (affine functions have constant increments).

Rotate $[0,L)$ by $h$, namely set $R_h(s)=s+h$ for $s<k$ and $R_h(s)=s-k$ for $k\le s<L$. The choice of step makes the difference of successive values at least $U(h)-E(h,k)$, as follows. If $0<s<k$, compare the increments of length $h$ at $0$ and $s$; their separation is $s\le k$, so
$$
 U(h)-\big(U(s+h)-U(s)\big)\le E(h,s)\le E(h,k).
$$
At $s=0$ the same conclusion follows from $E(h,k)\ge0$. If $k\le s<L$, compare the increments of length $k$ at $s-k$ and $h$, whose separation is $L-s\in(0,h]$. Using $U(L)-U(h)=-U(h)$, symmetry and monotonicity of $E$ give
$$
 U(s)-U(s-k)+U(h)\le E(k,L-s)\le E(h,k).
$$
In all cases,
$$
 U(R_h(s))-U(s)\ge U(h)-E(h,k).
$$
Iterate the rotation from $s=0$ and sum this inequality over $N$ steps. The left side telescopes to $U(R_h^N(0))$, bounded above independently of $N$. Dividing by $N$ and letting $N\to\infty$ proves $U(h)\le E(h,k)$. No rationality of $h/L$ is needed.

Now for $x<y$ and $0<t<1$ put $h=t(y-x)$ and $k=(1-t)(y-x)$. Our chord estimate for the actual error in (2) gives
$$
 u((1-t)x+ty)\le (1-t)u(x)+tu(y)+4\delta+4\varepsilon t(1-t)|x-y|.\tag{3}
$$
Reversing the endpoints replaces $t$ by $1-t$; $x=y$ and $t=0,1$ are immediate. Thus (3) holds on the whole interval. [Páles's one-sided decomposition theorem (2003), Corollary 4, pp.251–252](https://doi.org/10.1090/S0002-9939-02-06552-8) applies to an ordinary chord inequality with error $D+Et(1-t)|x-y|$ for $D,E\ge0$. It gives $u=g+h+l$ with $g$ convex, $\|h\|_\infty\le D/2$ and $\operatorname{Lip}(l)\le E$. Take $D=4\delta$ and $E=4\varepsilon$ and restore $A$ to obtain the stated decomposition. $\square$

## Related work and scope

On bounded intervals Mrowiec's theorem already gives the qualitative decomposition, but a bound on the entire error grows with the interval length. Normalizing additive parts and gluing across overlaps is a familiar device; see [Maksa and Páles (2009), Lemma 4](https://doi.org/10.1016/j.jmaa.2009.05.047) for higher-order exact Wright convexity and [Olbryś (2023), Lemma 2](https://doi.org/10.1007/s00010-023-01024-2) for locally bounded-variation residuals. The latter paper's Section 3 concerns Páles's different 2004 question about cross-increments of two functions. [Olbryś (2026), Definition 1](https://doi.org/10.1007/s00010-026-01316-3) subsequently studies $\gamma$-convex functions through a prescribed one-sided error. Our argument uses local uniform-defect stability and the rotation estimate to recover a single global one-sided inequality with the original mixed error. The separate constants are not asserted to be optimal. This note refines Note 600; it does not count as a second answer to the historical question.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0f16f53a0b9e97dc33fd4249dadc1205aa63b929/results/analysis-and-dynamical-systems/pales-mixed-wright-stability/lean) verifies the general chord-rotation lemma, the common normalized additive correction, the conversion to (3), and the full quantitative theorem, including zero error parameters and the unbounded real line. It uses three established results as explicit typed inputs: Mrowiec's uniform-defect stability theorem, Ng's exact decomposition (also proved by Páles 2020), and Páles's ordinary one-sided decomposition (2003, Corollary 4). The proof above explains the hypotheses and exact constants at each application. The formalization does not reprove these three literature theorems.

## AI Usage

OpenAI Dot developed the common additive correction and the refined rotation estimate, checked the historical formulation and constants, prepared the note, and formalized its reduction to the three stated results.

## AI Reviewers

Separate OpenAI Dot researchers checked the original question, local normalization, both rotation cases and the applications of the three known theorems. An independent formalization reviewer replayed all five exact Lean modules and confirmed the statement correspondence and explicit external inputs.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis-and-dynamical-systems/pales-mixed-wright-stability/note.pdf) gave the same quantitative bounds. This revision follows the checked bounded-window and rotation argument, supplies the precise source versions and prior-work comparisons, and records the formalization's three external theorem inputs. The mathematical conclusions are unchanged.

## References

Maksa, Gyula and Zsolt Páles. Decomposition of higher-order Wright-convex functions. *Journal of Mathematical Analysis and Applications* 359(2):439–443, 2009. [DOI](https://doi.org/10.1016/j.jmaa.2009.05.047).

Mrowiec, Jacek. On the stability of Wright-convex functions. *Aequationes Mathematicae* 65(1–2):158–164, 2003. [DOI](https://doi.org/10.1007/s000100300010).

Ng, C. T. Functions generating Schur-convex sums. In Wolfgang Walter, editor, *General Inequalities 5*, International Series of Numerical Mathematics 80, pp.433–438. Birkhäuser, 1987.

Olbryś, Andrzej. Remarks on Wright-convex functions. *Aequationes Mathematicae* 97:1157–1171, 2023. [DOI](https://doi.org/10.1007/s00010-023-01024-2).

Olbryś, Andrzej. On some generalization of Wright-convex functions. *Aequationes Mathematicae* 100(4):72, 2026. [DOI](https://doi.org/10.1007/s00010-026-01316-3).

Páles, Zsolt. On $(\varepsilon,\delta)$-Wright-convex functions. *Annales Academiae Paedagogicae Cracoviensis, Studia Mathematica II*, Folia 13, p.83, 2002. [Printed report](https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/5707/AF013--06--Report-of-Meeting.pdf?isAllowed=y&sequence=1#page=21).

Páles, Zsolt. On approximately convex functions. *Proceedings of the American Mathematical Society* 131(1):243–252, 2003. [DOI](https://doi.org/10.1090/S0002-9939-02-06552-8).

Páles, Zsolt. An elementary proof for the decomposition theorem of Wright convex functions. *Annales Mathematicae Silesianae* 34(1):142–150, 2020. [DOI](https://doi.org/10.2478/amsil-2020-0010), [arXiv:1912.13126v1](https://arxiv.org/abs/1912.13126v1).
