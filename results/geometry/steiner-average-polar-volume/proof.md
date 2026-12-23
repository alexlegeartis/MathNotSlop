#### The question.

[Problem 4](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=1) of the 2010 AIM workshop *Mahler’s conjecture and duality in convex geometry* (American Institute of Mathematics 2010) asks for an average version of the preceding polar-volume comparison. With probability surface measure $\sigma$ on $S^{n-1}$, it asks for an absolute $C$ such that $$\int_{S^{n-1}}\operatorname{vol}_n((S_uK)^*)\,d\sigma(u)\le C\operatorname{vol}_n(K^*)$$ for origin-symmetric convex bodies $K$. Here $K^*$ is the polar about the origin and $S_uK$ centers each fiber parallel to $u$ on $u^\perp$. Problem 3, about the existence of one suitable direction, is separate. We take the word *average* literally, and below also address the unnormalized convention for the source’s $du$.



**Theorem 1**. *Let $B_1^n=\{x:\sum_i|x_i|\le1\}$, $n\ge2$. For all $u\in S^{n-1}$, $$\frac{\|u\|_1}{3}
 \le \frac{\operatorname{vol}_n((S_uB_1^n)^*)}{\operatorname{vol}_n((B_1^n)^*)}
 \le \sqrt{2}\,\|u\|_1.$$ In particular, the normalized average of this ratio is of order $\sqrt n$.*





*Proof.* Write each nonempty $u$-fiber of $K$ as $x+[m(x)-\ell(x),m(x)+\ell(x)]u$, $x\in u^\perp$. If $y_++tu,y_--tu\in K^*$ with $t\ge0$, $y_\pm\in u^\perp$, evaluate the first polar inequality at the upper endpoint of the fiber and the second at the lower endpoint. Averaging gives $$x\cdot\frac{y_++y_-}{2}+t\ell(x)\le1$$ for every such $x$. Thus $(y_++y_-)/2+tu\in(S_uK)^*$. This is the classical polar-slice inclusion in the Steiner proof of the Blaschke–Santaló inequality; see Fradelizi, Meyer and Zvavitch (Fradelizi, Meyer, and Zvavitch 2023, sec. 2.1) for the Meyer–Pajor argument.

Now set $K=B_1^n$, so $K^*=Q=[-1,1]^n$, and put $A=Q\cap u^\perp$. For $y\in A$, let $$g(y)=\sum_{i=1}^n |u_i|(1-|y_i|).$$ For $0\le t\le g(y)$, choose $c$ in the box $|c_i|\le1-|y_i|$ with $c\cdot u=t$. Both $y+c$ and $y-c$ are in $Q$, at levels $t$ and $-t$. Their horizontal projections have midpoint $y$, so the inclusion above gives $y+tu\in(S_uK)^*$, and reflection gives $y-tu$ as well. It follows that $$\operatorname{vol}_n((S_uK)^*)\ge 2\int_A g(y)\,dy
 \ge \operatorname{vol}_{n-1}(A)\|u\|_1.$$ For the last inequality, the $i$th coordinate of a uniform point in $A$ is either constant zero or has an even density nonincreasing on $[0,1]$, by Brunn–Minkowski for sections of $A$. Its mean absolute value is at most $1/2$, since the density of its absolute value is nonincreasing on $[0,1]$.

If $X$ is uniform in $Q$, $X\cdot u$ has variance $1/3$ and a density maximized at zero by Brunn–Minkowski and symmetry. Its density there is $\operatorname{vol}_{n-1}(A)/2^n$. Chebyshev’s inequality puts probability at least $2/3$ in $[-1,1]$, hence that density is at least $1/3$. This proves the lower bound.

For the upper bound, $(S_uK)^*$ has central section $A$ because Steiner symmetrization preserves the projection onto $u^\perp$. Its half-height is $h_{K^*}(u)=\|u\|_1$: the axial fiber of this $K$ is already centered, and the support of the polar in direction $u$ is the reciprocal of the axial radius. Since $(S_uK)^*$ has reflection symmetry through $u^\perp$, it lies in the cylinder over $A$ of height $2\|u\|_1$. Ball’s cube-slicing theorem (Ball 1986) gives $\operatorname{vol}_{n-1}(A)\le 2^{n-1}\sqrt2$.

For $U$ uniform on the sphere, $\mathbb E U_1^2=1/n$, $\mathbb E U_1^4=3/[n(n+2)]$, and Hölder gives $\mathbb E|U_1|\ge (\mathbb E U_1^2)^{3/2}/(\mathbb E U_1^4)^{1/2}$. Thus $\mathbb E\|U\|_1\ge\sqrt{(n+2)/3}$; the upper bound $\|U\|_1\le\sqrt n$ is immediate. ◻



#### Unnormalized surface measure.

For any convex body with $0$ in its interior, the ratio is at most $n$. Indeed, suppose the axial fiber of $K$ runs from $-a u$ to $b u$. The total height of $K^*$ is $1/a+1/b$, and the total height of $(S_uK)^*$ is $4/(a+b)\le1/a+1/b$. Both polars have the same central section, namely the polar within $u^\perp$ of the common orthogonal projection. The original polar contains the two cones from that section to its upper and lower support points. The Steiner polar lies in the cylinder over that section because it is reflection-symmetric through $u^\perp$. The cone and cylinder volume formulas give the factor $n$. Since $\sup_{n\ge2}n|S^{n-1}|<\infty$ for the unnormalized area $|S^{n-1}|=2\pi^{n/2}/\Gamma(n/2)$, the literal unnormalized integral does have an absolute bound.

# AI Usage

OpenAI Dot found the regular cross-polytope counterexample using the coordinate slack in central cube sections, derived the directional and average estimates, checked the problem’s normalization, and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the original average question, polar-slice inclusion, cube-section probability estimate, directional upper bound, and distinction between normalized and unnormalized surface measure.





American Institute of Mathematics. 2010. “Problems from the Workshop: Mahler’s Conjecture and Duality in Convex Geometry.” <https://aimath.org/WWN/mahlerduality/mahlerduality.pdf>.





Ball, Keith. 1986. “Cube Slicing in $\mathbb R^n$.” *Proceedings of the American Mathematical Society* 97 (3): 465–73. <https://doi.org/10.1090/S0002-9939-1986-0840631-0>.





Fradelizi, Matthieu, Mathieu Meyer, and Artem Zvavitch. 2023. “Volume Product.” In *Harmonic Analysis and Convexity*, edited by Alexander Koldobsky and Alexander Volberg, 163–222. De Gruyter. <https://doi.org/10.1515/9783110775389-005>.




