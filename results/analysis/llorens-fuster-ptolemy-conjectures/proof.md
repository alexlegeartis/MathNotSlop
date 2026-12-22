# The questions

The Ptolemy constant $C_P(X)$ of a real normed space is the supremum, over four distinct points $A,B,C,D$, of the product of the diagonal lengths divided by the sum of the two opposite-side products. In Example 5 of (Llorens-Fuster, Mazcuñán-Navarro, and Reich 2010), the authors ask whether $C_P(X)=C_P(X^*)$ for all normed spaces. They conjecture $C_P(\ell_2-\ell_1)=\sqrt2$ and prove $C_P((\ell_2-\ell_1)^*)=3/2$. In §5 they also conjecture that $C_P(X)=2$ implies $\varepsilon_0(X)=2$, where $\varepsilon_0(X)=\sup\{\varepsilon\in[0,2]:\delta_X(\varepsilon)=0\}$ and $\delta_X$ is the modulus of convexity.

# Non-self-duality

Let $H$ be a real Hilbert space of dimension at least two, $\ell$ a norm-one functional, and $1\le c\le\sqrt2$. Then the norm $$N(v)=\max\{\|v\|_H,c|\ell(v)|\}$$ has Ptolemy constant $c$. If both diagonals use the same branch, apply Hilbert or real-line Ptolemy (allowing coincident images by continuity); the side lengths in $N$ dominate that branch. If the two diagonals use different branches, their product is at most $c$ times the Hilbert diagonal product, giving the desired bound by Hilbert Ptolemy. To attain it, use $\pm u,\pm v$ as diagonal endpoints, where $u$ represents $\ell$ and $v$ is a perpendicular unit vector. The diagonals have lengths $2c,2$ and all sides have length $\sqrt2$.

By definition the norm on $\ell_2-\ell_1$ is Euclidean when $xy\ge0$ and $|x|+|y|$ when $xy<0$. In the orthogonal coordinates $a=(x+y)/\sqrt2$, $b=(x-y)/\sqrt2$, it becomes $\max\{\sqrt{a^2+b^2},\sqrt2|b|\}$. The formula above gives $\sqrt2$. Thus the dual value $3/2$ computed in (Llorens-Fuster, Mazcuñán-Navarro, and Reich 2010, Example 5) answers the self-duality question negatively.

# The maximal value

Suppose $C_P(X)=2$. In a sequence of ratios approaching $2$, cyclically relabel each quadruple so that $a=|AB|$ is the shortest side, and write $b,c,d$ for the remaining sides in order, and $e=|AC|$, $f=|BD|$. Normalize each quadruple by its diameter and pass to a subsequence on which all six lengths converge.

If the denominator $ac+bd$ tends to zero, one edge from each opposite pair vanishes in the limit. They share a vertex, so three points coalesce in the limiting pseudometric. The fourth remains at distance one by the diameter normalization. After rotating the indices so that $A,B,C$ coalesce, we have $$\frac{ef}{ac+bd}\le \frac{f}{\min(c,d)}\longrightarrow1,$$ by $e\le a+b$. This is a contradiction.

For the limiting lengths we therefore have equality throughout $$ef\le(a+b)(a+d)
=2(ac+bd)-2a(c-a)-(b-a)(d-a)
\le 2(ac+bd).$$ If $a=0$, the nonzero denominator gives $bd>0$, contradicting equality. Thus $a>0$, $c=a$, and either $b=a$ or $d=a$. In the former case $f=a+d\le b+c=2a$ forces $d=a$; in the latter $e=a+b\le c+d=2a$ forces $b=a$. All four limiting sides equal a common value $s>0$ and both diagonals equal $2s$.

Returning to the actual quadruples, put $u_n=(B-A)/|AB|$ and $v_n=(D-A)/|AD|$. A norm-one functional norming $C-A$ takes values on $B-A$ and $D-A$ tending to $s$: each deficit from the side length is bounded by the triangle deficit for the corresponding two-edge path from $A$ to $C$. Thus $\|u_n+v_n\|\to2$. Also $u_n-v_n=(B-D)/s+o(1)$ in norm, so $\|u_n-v_n\|\to2$. For each $\varepsilon<2$ this shows $\delta_X(\varepsilon)=0$ directly from its unit-ball definition, and hence $\varepsilon_0(X)=2$.

Conversely, $\varepsilon_0(X)=2$ supplies unit-ball vectors with both $\|u_n+v_n\|$ and $\|u_n-v_n\|$ tending to $2$. Their norms tend to one by the triangle inequality. The parallelogram of side vectors $u_n,v_n$ has ratio tending to $2$; the shortest-side inequality above gives the upper bound $2$.

#### Related work.

Zuo (Zuo 2012, Example 2.7) computes a different norm clipping both coordinate directions, and re-asks self-duality in (Zuo 2018, Remark 2).

# AI Usage

OpenAI Dot developed and wrote both proofs and searched related work.

# AI Reviewers

An independent agent checked both original questions and the norm and quadrilateral arguments.





Llorens-Fuster, Enrique, Eva M. Mazcuñán-Navarro, and Simeon Reich. 2010. “The Ptolemy and Zbăganu Constants of Normed Spaces.” *Nonlinear Analysis: Theory, Methods & Applications* 72 (11): 3984–93. <https://doi.org/10.1016/j.na.2010.01.030>.





Zuo, Zhan-Fei. 2012. “The Ptolemy Constant of Absolute Normalized Norms on $\mathbb R^2$.” *Journal of Inequalities and Applications* 2012. <https://doi.org/10.1186/1029-242X-2012-107>.





———. 2018. “On the Ptolemy Constant of Lorentz Sequence Spaces and Their Duals.” *ScienceAsia* 44: 340–45. <https://scienceasia.org/2018.44.n5/scias44_340.pdf>.




