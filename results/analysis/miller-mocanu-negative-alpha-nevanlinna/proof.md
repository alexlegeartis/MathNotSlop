# Negative alpha-convex functions with derivatives outside the Nevanlinna class (1975)

## Original question

For normalized analytic $f$ on the unit disk $\mathbb D$ with $f(z)f'(z)\ne0$ for $z\ne0$, write $$J_\alpha=(1-\alpha)zf'/f+\alpha(1+zf''/f').$$ The class $M_\alpha$ is defined by $\operatorname{Re}J_\alpha>0$. The Nevanlinna class $N$ consists of analytic $g$ with bounded radial integrals of $\log^+|g|$. Following Theorem 5 in (Miller and Mocanu 1975), p. 39, Remark (i) asks:

> “The problem of proving the theorem for $\alpha<0$ remains an open question.”

We give an affirmative construction, simultaneously for any $|\alpha|\le A<\infty$.

## A small integrated lacunary series

Let $N_j=2^{2^j}$, $a_j=2^{-j-1}$, $g(z)=\sum_{j\ge1}a_jz^{N_j}$. The series converges uniformly on $\overline{\mathbb D}$ and $\|g\|_\infty\le1/2$. For fixed $m\ge1$ and $r_j=e^{-1/N_j}$, the $j$th differentiated term dominates uniformly on $|z|=r_j$: its magnitude is at least $e^{-1}a_j(N_j/2)^m$ for large $j$. Earlier terms sum to at most $N_j^{m/2}/2$; later terms sum to at most $$e^{m/N_j}N_j^m a_j\sup_{x\ge N_j}x^me^{-x}.$$ Both are little-oh of $a_jN_j^m$. Hence $\inf_{|z|=r_j}|g^{(m)}(z)|\to\infty$ and every such derivative is outside $N$.

Define $f''=\delta(1+g)$, $f(0)=0$, $f'(0)=1$. Integrating along radii gives $|f'-1|\le3\delta/2$ and $|f/z-1|\le3\delta/4$. Also $|f'-f/z|\le3\delta/4$. For $0<\delta\le1/4$, neither $f'$ nor $f/z$ vanishes, and $$|zf'/f-1|\le\delta,\qquad |zf''/f'|\le3\delta.$$ Thus $|J_\alpha-1|\le(1+4A)\delta$ for $|\alpha|\le A$. Small $\delta$ gives $\operatorname{Re}J_\alpha>1/2$, while $f^{(m+2)}=\delta g^{(m)}\notin N$. The $C^2$ distance tends to zero.

## Sharp modulus threshold

Let $\omega:[0,2]\to[0,\infty)$ be increasing concave, continuous, with $\omega(0)=0$. If $\omega(t)/t$ stays bounded near zero, $f''$ with this modulus is Lipschitz so $f'''$ is bounded and in $N$.

Conversely suppose $\omega(t)/t\to\infty$. Set $c=\min(1,1/\omega(1))$ and choose large increasing integers $N_j$ with $a_j=c2^{-j-1}\omega(1/N_j)$ such that $$a_jN_j\ge j^2(1+\sum_{k<j}a_kN_k),\qquad
 a_jN_j^m e^{-N_j/N_i}\le2^{-j}$$ for every $i<j$, $1\le m\le j$. These finitely many requirements are compatible by divergence of $N\omega(1/N)$ and exponential decay. The series is bounded by $1/2$. Telescoping powers gives $|z^N-w^N|\le\min(2,N|z-w|)$; concavity and monotonicity imply $|g(z)-g(w)|\le c\omega(|z-w|)$ after summing. On $r_j$, earlier differentiated terms now sum to at most $a_jN_j^m/j^2$ and later ones at most $e^{m/N_j}2^{-j}$ for fixed $m$ and $j\ge m$. The same uniform blow-up follows. Integrating as before gives the prescribed modulus, with arbitrarily small coefficient.

## Related Work

Lohwater–Piranian–Rudin (Lohwater, Piranian, and Rudin 1955) already provided bounded analytic functions with derivatives lacking finite radial limits, and the original authors use this classical ingredient. The small integrated perturbation could also be made from that seed. Our explicit estimates give simultaneous bounded-interval alpha-convexity, all higher derivatives and the exact concave-modulus threshold; the earlier existence of bad seeds is not new. Searches through December 2026 found no exact negative-alpha answer or modulus threshold; not a priority claim.

## AI Usage

OpenAI Dot developed the lacunary perturbation and sharp modulus construction. Root review checked uniform estimates and the original question.

## AI Reviewers

The mathematical and source review was performed by OpenAI Dot; no human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-lpr" class="csl-entry">

Lohwater, Arthur J., George Piranian, and Walter Rudin. 1955. “<span class="nocase">The derivative of a Schlichtfunction</span>.” *Mathematica Scandinavica* 3: 103–6. <https://doi.org/10.7146/math.scand.a-10430>.

</div>

<div id="ref-original" class="csl-entry">

Miller, Sanford S., and Petru T. Mocanu. 1975. “<span class="nocase">Alpha-convex functions and derivatives in the Nevanlinna class</span>.” <https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/old_issues/subbmath_1975_20_01.pdf#page=40>.

</div>

</div>
