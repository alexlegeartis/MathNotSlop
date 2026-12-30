# Two counterexamples to Granville’s quadratic-twist orbit conjecture (2007)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Abstract

Let $C_d$ be the smooth projective curve with affine model $dY^2=f(X)$, where $f\in\mathbb Z[X]$ has no repeated roots and $d$ is squarefree. For every genus $g\ge2$ we give a fixed monic $f$ for which infinitely many positive $d$ give at least two geometric automorphism orbits of nontrivial integral points, and another fixed monic $f$ for which infinitely many positive $d$ give at least three such orbits of nontrivial rational points. Both high-genus negative answers follow from earlier work: Granville’s geometric-root and Pell observations and Petersen’s 2006 squareclass construction. We retain explicit constructions in every genus. The integral construction uses a Pell sequence on the geometric-root family already considered by Granville. The rational construction uses a split fiber of $X^3-3X$, and its infinitude proof can be made elementary.

## 1. Original question and statement

In *Rational and Integral Points on Quadratic Twists of a Given Hyperelliptic Curve*, Int. Math. Res. Not. 2007, no. 8, article rnm027, 24 pp., [DOI](https://doi.org/10.1093/imrn/rnm027), Granville considers nontrivial points on each quadratic twist modulo the action of automorphisms. Here a nontrivial point means an affine point with nonzero $Y$. Write $c_d(\mathbb Z)$ and $c_d(\mathbb Q)$ for the numbers of orbits of nontrivial integral and rational points, respectively. For any fixed $f$ of sufficiently high genus, [Conjecture 2 in the author copy, p. 3](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=3) predicts:

> (i) There are only finitely many squarefree integers $d$ for which $c_d(\mathbb Z)>1$.
>
> (ii) There are only finitely many squarefree integers $d$ for which $c_d(\mathbb Q)>2$.

The [zbMATH review, Zbl 1129.11028](https://portal.mardi4nfdi.de/wiki/Item:Q5428080) records both clauses, and de la Bretèche, Wang and Xu ([arXiv:2607.06398v1, p. 8](https://arxiv.org/pdf/2607.06398v1#page=8)) cite the integral clause as journal Conjecture 1.5(i).

**Theorem.** For every integer $g\ge2$ both of the following hold.

1. For the fixed monic squarefree polynomial $f_g^{\mathrm{int}}(X)=\prod_{i=1}^{2g+1}(X-2^i)$, infinitely many positive squarefree integers $d$ give two integral points with nonzero ordinates on $dY^2=f_g^{\mathrm{int}}(X)$ that lie in distinct orbits even under the full geometric automorphism group.
2. There is a fixed monic squarefree polynomial $f_g^{\mathrm{rat}}\in\mathbb Z[X]$ of degree $2g+1$ or $2g+2$, given in §3, for which infinitely many positive squarefree $d$ give three rational points with nonzero ordinates on $dY^2=f_g^{\mathrm{rat}}(X)$ that lie in pairwise distinct orbits even under the full geometric automorphism group.

The two polynomials need not be the same. Separation under geometric automorphisms implies separation under the smaller groups of rational or integral-coordinate automorphisms in Granville’s formulation. The conjecture about the total number of twists having at least one nontrivial point is a different question.

### A criterion for orbit separation

Write $B_f$ for the branch set of the degree-two map $X:C_d\to\mathbb P^1$, namely the roots of $f$ and, for odd degree, $\infty$. This set is independent of $d$. Every geometric automorphism of $C_d$ acts on its $X$-coordinate by a Möbius transformation in
$$
G_f=\{M\in\operatorname{PGL}_2(\overline{\mathbb Q}):M(B_f)=B_f\}.
$$
Indeed, the hyperelliptic degree-two map on a curve of genus at least two is unique up to automorphisms of its target. For a direct proof, two distinct degree-two subfields of $\overline{\mathbb Q}(C_d)$ generate the whole function field, since each has index two. Their joint map to $\mathbb P^1\times\mathbb P^1$ would then be birational to an integral curve of bidegree $(2,2)$, whose normalization has genus at most its arithmetic genus $1$. Thus an automorphism preserves the hyperelliptic subfield and must preserve its branch set. The group $G_f$ is finite because a Möbius transformation is determined by the images of three distinct points. Hence to separate two geometric orbits it suffices to rule out $X_2=M(X_1)$ for all $M\in G_f$.

## 2. Integral counterexamples: a Pell sequence

Fix $g\ge2$ and set $r=2g+1$, $A=2^r$, $B=A-1$, and $f(X)=\prod_{i=1}^r(X-2^i)$. For $x>A$ one has
$$
\frac{f(2x)}{f(x)}=2^r\frac{x-1}{x-A}. \tag{1}
$$
This is obtained by writing $f(2x)=2^r\prod_{i=0}^{r-1}(x-2^i)$ and cancelling the common factors. Define positive integers $U_j,V_j$ by
$$
U_j+V_j\sqrt2=B(3+2\sqrt2)^j,\qquad j\ge1.
$$
Since $3+2\sqrt2$ has norm one, $U_j^2-2V_j^2=B^2$. The integer $U_j$ is odd, and $U_j$ increases from a value larger than $B$. Therefore
$$
x_j=\frac{U_j+A+1}{2}
$$
is an increasing sequence of integers larger than $A$. The norm equation gives
$$
2(x_j-1)(x_j-A)=V_j^2,\qquad
\frac{f(2x_j)}{f(x_j)}
=\left(\frac{2^{(r-1)/2}V_j}{x_j-A}\right)^2.
$$
Both $f(x_j)$ and $f(2x_j)$ are positive integers. A positive integer has a unique positive squarefree part; two positive integers in the same rational squareclass have the same squarefree part. Taking $d_j$ to be this common part produces points at $x_j$ and $2x_j$ with nonzero integer ordinates on $d_jY^2=f(X)$.

Since $\deg f$ is odd, its branch set is $\{2,4,\dots,2^r,\infty\}$. Doubling does not preserve that set. For each $M\in G_f$, the equality $M(x)=2x$ holds for only finitely many $x$, since the two rational functions are not identical. As $G_f$ is finite, all but finitely many indices $j$ thus give two distinct geometric orbits. Finally, a fixed $d$ can occur only finitely often: its smooth projective genus-$g$ curve has finitely many rational points by [Faltings’s theorem](https://doi.org/10.1007/BF01388432), while the $x_j$ are distinct. Hence infinitely many different $d_j$ survive the finite orbit exclusions.

## 3. Rational counterexamples: a split cubic fiber

Put $\phi(X)=X^3-3X$. For each $m\ge1$ define the following three possibilities:
$$
\begin{array}{c|c|c}
g& f_g^{\mathrm{rat}}(X)&\deg f_g^{\mathrm{rat}}\\
3m-1 & 1+\phi(X)^{2m} &6m\\
3m   & (X+2)(1+\phi(X)^{2m})&6m+1\\
3m+1 & (\phi(X)+3)(1+\phi(X)^{2m})&6m+3.
\end{array}
$$
This covers all $g\ge2$. The only finite critical values of $\phi$ are $\pm2$. These are not zeros of $1+T^{2m}$ or $T+3$; those polynomials are squarefree and have disjoint roots. Also $X=-2$ is not a root of $1+\phi(X)^{2m}$. The polynomials in the table are thus monic and squarefree. Their indicated genera follow from $g=\lfloor(\deg f-1)/2\rfloor$.

The conic
$$
x^2+xy+y^2=3,\qquad z=-x-y \tag{2}
$$
has infinitely many rational points. In fact, for any integer $t$, set
$$
Q=t^2+t+1,\qquad
x=2-\frac3Q,\qquad y=-1-\frac{3t}Q,\qquad z=-1+\frac{3(t+1)}Q. \tag{3}
$$
These are obtained by taking the second intersection of the line of slope $t$ through $(2,-1)$ with (2). The pairs $(x,y)$, $(y,z)$, $(z,x)$ each satisfy the same conic equation. For all these pairs one has
$$
\phi(x)-\phi(y)=(x-y)(x^2+xy+y^2-3)=0, \tag{4}
$$
and similarly for the other two. All the coordinates of a real triple in (2) lie in $[-2,2]$, since $x^2+xy+y^2\ge 3x^2/4$ and the same argument applies to the other pairs. Discard parameters where a coordinate is $-2$ or $1$; there are only finitely many because each of the three coordinate functions is nonconstant. All values of the three polynomial models in the table are then positive. For the first and third models they agree at $x,y,z$. For the middle model they have a common squareclass because
$$
\phi(X)+2=(X+2)(X-1)^2,
$$
so the values at $x,y,z$, multiplied by their respective squares $(X-1)^2$, agree by (4). In every case the common squareclass gives three nontrivial rational points of a single positive twist.

The projective closure of (2) is a smooth conic. Over $\overline{\mathbb Q}$ its function field has degree two over $\overline{\mathbb Q}(x)$: the quadratic in $y$ has discriminant $12-3x^2$, not a square of a rational function. Therefore the conic is not the graph of any Möbius transformation $y=M(x)$. It meets every such graph in only finitely many points. Cyclically permuting $(x,y,z)$ induces a linear automorphism of the conic, so the same holds for the other pairs. Formula (3) is injective on its parameter domain, recovered by $t=(y+1)/(x-2)$. It follows from the finiteness of $G_f$ that only finitely many parameters give a pair of the three points in the same geometric orbit.

Faltings’s theorem shows that infinitely many twists occur, because the abscissas $x$ in (3) assume infinitely many values. The appendix gives an elementary alternative for this step.

## 4. Related work and exact scope

The general high-genus integral answer follows from Granville’s own geometric-root and Pell observations: the equation $2(x-1)(x-2^r)=v^2$ has the nonzero seed $x=2^{r+1}-1$, $v=2(2^r-1)$, and his Pell assertion yields arbitrarily large integer solutions. The finite branch-stabilizer argument and fixed-twist finiteness then give the counterexample.

[Petersen (2006), Lemmas 8.2–8.3 and Theorem 8.4](https://www.numdam.org/item/10.5802/jtnb.564.pdf#page=20) already gives the ingredients for the negative high-genus rational answer. In his construction with $\lambda=-2$, a monic polynomial has the special roots $0,1,-2$ and any number of full six-point rational orbits of the action of $S_3$ on the finite roots. The transformations $\sigma(T)=(4T-4)/(-5T-4)$ and $\eta(T)=(-T-2)/(1-4T)$ yield three values of the same squareclass whenever $30T+24=A^2$ and $-12T+3=B^2$. The equation $2A^2+5B^2=63$ has rational point $(3,3)$, hence infinitely many rational specializations. Choosing the generic root orbits disjoint from the orbit of infinity, the three pairwise comparison transformations send infinity to finite nonroots; they are not geometric branch-stabilizer transformations. Apart from finitely many specializations the three points therefore lie in distinct orbits. Clearing root denominators once and applying the fixed-twist finiteness argument yields infinitely many squarefree twist parameters. The genus of this family is unbounded. This is a consequence of Petersen’s earlier construction, not a claim that he explicitly formulated Granville’s later conjecture. Our split-cubic proof supplies explicit models in every genus with positive twist parameters.


- Granville’s [author copy §7, p. 13, second bullet](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=13) already infers rational pairs with abscissas $u,2u$ from the geometric-root polynomial $\prod_{i=0}^{r-1}(X-2^i)$. Our integral model is $2^r$ times that polynomial at $X/2$. Granville also explicitly uses Pell solutions in [§2, pp. 6–7](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=6) for the sharpness of a height bound. The integral conclusion here comes by combining the geometric-root identity with the nonsplit Pell conic in odd degree, keeping both coordinates integral in a fixed model, and separating orbits. It is not a claim to have originated the geometric-root family or its rational relation. It also does not conflict with Granville’s finite-curve parameterization under Bombieri–Lang: these counterexample families are themselves supported on conics.
- The last two proposed projects in [Granville’s §7, p. 13](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=13) discuss polynomial parametrizations of pairs and rational-function parametrizations of triples, respectively. The Pell pair does not disprove the narrower suggestion about polynomial parametrizations: using $s=V/(U+B)$ gives $U=B(1+2s^2)/(1-2s^2)$ and $V=2Bs/(1-2s^2)$, so the two abscissas are rational functions with two poles, evaluated at Pell specializations. By contrast, the split cubic directly contradicts the expectation for rational-function triples: for $f=1+\phi^{2m}$ the three points in (3), with common ordinate $Q^{-3m}$, lie on $F(t)Y^2=f(X)$ over $\mathbb Q(t)$, with $F$ as in the appendix. No two abscissas are related by a Möbius transformation, and the genera $3m-1$ are unbounded.
- Granville’s [corrigendum](https://dms.umontreal.ca/~andrew/PDF/hyperellCorr.pdf) corrects the vanishing-subsum cases of journal Theorems 8.1 and 8.3, following an example of Maciej Ulas. It does not withdraw or correct the orbit conjecture. The corrected statements have separate hypotheses on $f-h$ and are not the target here.
- The [2015 MathOverflow proposed counterexample](https://mathoverflow.net/questions/213005/possible-counterexample-to-a-conjecture-of-granville-about-automorphisms-of-twis) uses a different two-point construction and leaves the orbit conclusion unproved; Jeremy Rouse explicitly distinguishes automorphisms from their orbits. It does not give the present integral Pell construction or the three split-fiber orbits.
- Banwait and Derickx, [*Torsion Subgroups of Elliptic Curves over Quadratic Fields and a Conjecture of Granville*, §5, Conjecture 5.1](https://antsmath.org/ANTSXVI/papers/BanwaitDerickx.pdf#page=13), study the different asymptotic for the total number of twists with at least one nontrivial rational point (Granville’s journal Conjecture 1.3(ii)). Clark and Watson, [*ABC and the Hasse principle for quadratic twists of hyperelliptic curves* (2018)](https://www.numdam.org/item/10.1016/j.crma.2018.07.007.pdf#page=1), use the same squareclass-to-fiber dictionary but study local solubility without rational points. Ulas, [*Rational points on certain hyperelliptic curves over finite fields* (2007), arXiv:0706.1448v1](https://arxiv.org/pdf/0706.1448#page=1), uses a square product of several values, which is not the same as requiring all values to belong to one squareclass.
- De la Bretèche, Wang and Xu, [arXiv:2607.06398v1, Lemma 3.3 and the following remark](https://arxiv.org/pdf/2607.06398v1#page=8), prove an integral-point bound depending on the prime divisors of the twist parameter and cite part (i) as a conjectural route to a uniform bound. Two orbits do not preclude a uniform bound on the number of points. Pouly, [Hexagon 2611.01197v1, Theorem 1.1 and §5](https://hexagonmath.org/pdf/2611.01197v1), counts squareclass collisions for two split quartics; that fixed-degree counting result does not decide the orbit conjecture.
- Searches across arXiv, Hexagon, MathOverflow and current MathNotSlop through 2026-12-16 found no preexisting statement giving these two exact full refutations. This is a bounded literature screen, not an assertion of priority. No new abc, Vojta or Bombieri–Lang input is used; the main proof invokes Faltings for infinitely many twists, and the appendix gives an elementary alternative in the rational case.

## Appendix. An elementary infinitude proof for the rational examples

This also shows that the twist parameters use infinitely many distinct primes. Write
$$
P=2Q^3-27(Q-1)^2,\quad
F=Q^{6m}+P^{2m},\quad
w=\phi(x)=P/Q^3.
$$
The three twist families are the positive squarefree parts of the respective integer polynomial values
$$
F(t),\qquad (QF)(t),\qquad \bigl(Q(P+3Q^3)F\bigr)(t). \tag{5}
$$
For the middle case use $P+2Q^3=(4Q-3)(Q-3)^2=((2t+1)(Q-3))^2$ and $\phi(x)+2=(x+2)(x-1)^2$. The rational denominators in the first case are squares; in the other two cases the common denominator after removing square factors has squareclass $Q$. 

Each polynomial in (5) is nonconstant and squarefree over $\mathbb Q$. Namely, $Q$ is squarefree and $P\equiv-27\bmod Q$. A zero of $F$ or of $P+3Q^3$ therefore has $Q\ne0$. At such a point it suffices to show $w'\ne0$. Direct differentiation gives
$$
w'=-27\frac{(Q-1)(3-Q)(2t+1)}{Q^4}.
$$
At $Q=1$, $Q=3$, and $t=-1/2$ its respective critical values are $2,-2,-2$. They are neither a root of $1+w^{2m}$ nor $-3$. This proves simplicity, and the zero sets of $F$ and $P+3Q^3$ are disjoint because $1+(-3)^{2m}\ne0$.

For a nonconstant squarefree polynomial $G(t)\in\mathbb Z[t]$, infinitely many primes divide some nonzero value $G(t)$. To see this, choose $a$ with $A_0=G(a)\ne0$ and use the nonconstant integer polynomial $G(a+A_0u)/A_0$, whose constant term is $1$. If its prime divisors were confined to a finite set, large $u$ divisible by all of them would give a value of absolute value greater than $1$ coprime to all of them. Outside a finite set of primes given by a nonzero Bézout relation for $G$ and $G'$, each such prime $p$ has a simple root $t_0$ modulo $p$. Only one of the $p$ lifts $t_0+pk$ modulo $p^2$ is again a root; choose another and arbitrarily large integral representatives to ensure $v_p(G(t))=1$. The finitely many excluded orbit parameters do not matter. Thus infinitely many primes occur in the squarefree parts in (5), which proves that infinitely many different $d$ give three distinct geometric orbits.


AI Usage: OpenAI Dot (Astra 6.3, Max reasoning) developed the derivations and drafted this note.

**AI Reviewers.** A separate OpenAI Dot pass checked the exact source statement, orbit separation and both infinitude arguments. The proof has not been formalized in Lean.
