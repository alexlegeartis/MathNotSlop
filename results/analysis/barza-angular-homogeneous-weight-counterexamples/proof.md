# Failure of the angular criterion for planar homogeneous weights (2005)

Note 2221 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 29 December 2026; revised 1 January 2027.

## Abstract

We prove that the angular criterion proposed by Bârză (2005) is not uniformly comparable to the rectangle test for planar homogeneous weights. For every fixed $0<p\le q<\infty$, we construct weights of fixed homogeneity degrees with bounded embedding constants and arbitrarily large finite angular tests. At $p=q=1$, one strictly positive degree-zero pair even has an infinite angular test. The valid rectangle criterion follows instead from earlier quasi-concave theory.

Let $u,v$ be positive locally integrable weights on $\mathbb R_+^2$, homogeneous of degrees $\alpha,\beta>-2$. Here positivity of weights is understood almost everywhere, and local integrability includes neighborhoods of the axes. Fix $0<p\le q<\infty$ with $(\alpha+2)/q=(\beta+2)/p$. For a measurable decreasing set $D$ (its indicator is nonincreasing separately in both coordinates), write

$$C_2=\sup_D\frac{(\int_Du)^{1/q}}{(\int_Dv)^{1/p}},\qquad
A_2=\sup_{x,y>0}\frac{(\int_{[0,x]\times[0,y]}u)^{1/q}}{(\int_{[0,x]\times[0,y]}v)^{1/p}}.$$

Take bounded nonnull sets in $C_2$. Exhausting an arbitrary decreasing set by its intersections with increasing squares and applying monotone convergence gives the corresponding norm inequality on every decreasing set, including when its integrals are infinite. Null sets give zero on both sides. By the characterization of Bârză, Persson and Soria [3, Theorem 2.2], recalled by Bârză [2, p. 74, Eq. (2)], this is the best constant in $\|f\|_{L^q(u)}\le C_2\|f\|_{L^p(v)}$ for nonnegative separately nonincreasing $f$. Axes have planar measure zero. For a bounded decreasing set $D$ in the open quadrant let $E$ be the union of its strictly lower open rectangles, one below each point of $D$. Then $E$ is open and decreasing, $E\subset D$, and $D\subset cE$ for every $c>1$: divide a point of $D$ by $c$ to put it in its own strictly lower rectangle. Hence $|E|\le |D|\le c^2|E|$, so $|D\setminus E|=0$ on letting $c\downarrow1$. Exhaustion gives a Borel decreasing representative modulo null sets also for unbounded domains.

Set $U(t)=\int_0^t u(1,y)\,dy$, $V(t)=\int_0^t v(1,y)\,dy$. Theorem 3 of [2, p. 77] uses the angular expression

$$A=\sup_{t>0}\left(t^{\beta-\alpha}\frac{U(t)}{V(t)}\right)^{1/q}
\left(\int_t^\infty V(s)s^{-\beta-3}\,ds\right)^{1/q-1/p}.$$

Bârză’s Remark [2, p. 81] asks whether the angular expression and the rectangle test are comparable in general, with a factor independent of the weights (see p. 75). The answer is negative even with the exponents and homogeneity degrees fixed.

**Theorem 1.**
 For every fixed $0<p\le q<\infty$, there are positive locally integrable homogeneous weights of degrees $\alpha=2(q/p-1)$ and $\beta=0$ for which $A_2\le C_2$ are bounded by a constant depending only on $p,q$, but $A$ is finite and arbitrarily large. Furthermore, for $p=q=1$, there is a fixed pair of strictly positive finite-valued degree-zero weights with $A=\infty$ and $A_2\le C_2\le2$. 

**Proof.**
The horizontal contraction $T(x,y)=(x/2,y)$ sends every decreasing set $D$ into itself. Its determinant is $1/2$. It transports angular-sector mass within $D$, which makes the domain ratios bounded despite the large discrepancy of the angular primitives.

First prove the assertion for every pair of exponents. Put $r=q/p\ge1$, let $S_1=\{(x,y):0<x<y<2x\}$, $S_2=\{(x,y):0<2x<y<4x\}$, and for $M\ge1$ set, on the positive quadrant,

$$u_M(x,y)=(xy)^{r-1}(1+M^r\mathbf1_{S_1}(x,y)),\qquad v_M(x,y)=1+M\mathbf1_{S_2}(x,y).$$

They are homogeneous of degrees $2(r-1),0$ with the required scaling relation. Extend $v_M$ by 1 on the axes, and $u_M$ by 0 if $r>1$ and by 1 if $r=1$. Both are finite, positive in the open quadrant and locally integrable up to the axes since $r-1\ge0$.

Let $D$ be a bounded nonnull decreasing set and put $d=|D|$ and $B=|D\cap S_2|$. Each $(x,y)\in D$ in the open quadrant contains the full open rectangle $(0,x)\times(0,y)$ below it, so $xy\le d$. Also $T(D\cap S_1)\subset D\cap S_2$, whence $|D\cap S_1|\le2B$. For $(x,y)\in D\cap S_1$, the rectangle

$$(x/5,x/4)\times(x/2,3x/4)\subset D\cap S_2$$

has area $x^2/80$: its points lie strictly below $(x,y)$ and their second coordinate is strictly between twice and four times their first. Since $y<2x$, this gives $xy\le160B$. Therefore $K_r=2\cdot160^{r-1}\ge1$ satisfies

$$\int_D u_M\le d^r+K_r M^rB^r\le K_r(d+MB)^r=K_r\left(\int_Dv_M\right)^r.$$

For the middle inequality, $x^r+y^r\le(x+y)^r$ for nonnegative $x,y$ and $r\ge1$. Indeed bound each $(r-1)$st power by $(x+y)^{r-1}$, multiply by $x$ or $y$, and add. This also covers zero masses and $r=1$. The preceding estimate gives $A_2\le C_2\le K_r^{1/q}$ independent of $M$.

To calculate $A$, put $J(t)=\int_t^\infty V(s)s^{-3}\,ds$. For $t>0$,

$$U(t)\le(1+M^r)t^r,\qquad t\le V(t)\le(1+M)t,\qquad 1/t\le J(t)\le(1+M)/t.$$

The first follows by bounding $y^{r-1}$ on $(0,t)$ by $t^{r-1}$; the other two follow from the bounds on $v_M(1,y)$ and integration of $s^{-2}$. In particular the primitives and positive tail are finite. The $q$th power of the angular term is exactly

$$t^{-2(r-1)}\frac{U(t)}{V(t)}J(t)^{1-r}.$$

As $1-r\le0$, the preceding bounds imply it is at most $1+M^r$, since the powers of $t$ cancel. So $A$ is finite. At $t=2$, $U(2)\ge M^r$ by the interval $(1,2)$, where $y^{r-1}\ge1$, and $V(2)=2$. Also $J(2)\le(1+M)/2\le M$. Hence

$$A^q\ge 2^{-2(r-1)}\frac{M^r}{2}M^{1-r}=\frac{2^{-2(r-1)}}2M.$$

Taking $M$ arbitrarily large proves the first assertion for all real $0<p\le q$.

For the stronger fixed counterexample take $p=q=1$. Set $H_n=2^{n^2}$, $c_n=H_n^2$ for $n\ge0$, and

$$\phi(s)=1+\sup_{n\ge0}\bigl(H_n\mathbf1_{(c_n,\infty)}(s)\bigr).$$

Each step contributes at most $\sqrt{s}$ for $s>0$; thus $1\le\phi(s)\le1+\sqrt{s}$, and $\phi$ is finite and measurable. On the open quadrant set $u(x,y)=\phi(y/x)$ and $v(x,y)=\phi(y/(2x))$. Set both weights to 1 on the axes. They are strictly positive and homogeneous of degree zero. On every square $(0,R)^2$, both are bounded above by $1+x^{-1/2}y^{1/2}$, which is integrable. This checks integrability up to the axes as well.

For all decreasing domains, $v(T(x,y))=u(x,y)$ in the open quadrant. Therefore $\int_D u=2\int_{T(D)}v\le2\int_Dv$. Hence $A_2\le C_2\le2$. The primitives obey $V(t)=2U(t/2)$ and $V(s)\le s(1+\sqrt s)$, so $J(t)\le\int_t^\infty(s^{-2}+s^{-3/2})\,ds<\infty$, while $J(t)\ge1/t>0$. Thus $A=\sup_{t>0}U(t)/V(t)$.

At $X=c_{n+1}$, $\phi(s)\le1+H_n$ for $0<s\le X$, while $\phi(s)\ge H_{n+1}$ for $s>X$. Hence

$$U(X)\le(1+H_n)X,\qquad U(2X)\ge H_{n+1}X,$$

and

$$\frac{U(2X)}{V(2X)}\ge\frac{H_{n+1}}{2(1+H_n)}\ge2^{n-1}.$$

The last inequality follows from $1+H_n\le2H_n$ and $H_{n+1}/H_n=2^{2n+1}\ge2^{n+1}$. These bounds diverge with $n$, giving the claimed fixed pair. This proves failure of the source’s finiteness equivalence.
$\square$

## A rectangle criterion from earlier theory

The angular criterion fails, but a valid uniform rectangle criterion follows from Maligranda [5, Theorem 3], as restated by Sinnamon [6, Proposition 2.8]. We include the reduction to this earlier result.

**Proposition 2.**
Under the homogeneity, local integrability, positivity and scaling assumptions above,
$$A_2\le C_2\le2^{1/p}A_2.$$
The height-one expression $\widetilde A$ in Bârză’s Remark equals $A_2$.


**Proof.** We may work with Borel homogeneous representatives without restricting the locally integrable weights. Indeed, for any such weight $w$ of degree $\gamma$, choose a Borel representative $w_0$ up to a planar null set. Fubini gives some $x_0>0$ for which $w_0(x_0,y)=w(x_0,y)>0$ for almost every $y>0$. By homogeneity, $g(t)=w_0(x_0,tx_0)/x_0^\gamma$ equals $w(1,t)$ almost everywhere; patch its nonpositive values to 1. Then $w_*(x,y)=x^\gamma g(y/x)$ on the positive quadrant is Borel, positive and homogeneous. For every $x>0$ it agrees with $w(x,y)$ for almost every $y$, hence agrees with $w$ almost everywhere by Fubini (both are Lebesgue measurable). Its angular primitive is exactly that of $w$, since $g=w(1,\cdot)$ a.e. Thus replacement by $w_*$ preserves all the ratios, the slice primitives, and the original local integrability.

Write $a=\alpha+2>0$, $b=\beta+2>0$, $r=a/b=q/p$. For a bounded nonnull decreasing set $D$ define

$$\rho(t)=\sup\{x>0:(x,tx)\in D\},\qquad t>0.$$

Every positive ray intersects $D$ in a nonempty interval, since any point of $D$ in the open quadrant contains a smaller point on that ray. The interval is bounded, with possible inclusion of its upper endpoint. Decreasing the second coordinate shows that $\rho(t)$ is nonincreasing. Given $s\le t$, replacing $(x,sx)$ by $(sx/t,sx)$ proves $s\rho(s)\le t\rho(t)$, so $t\rho(t)$ is nondecreasing. Thus under the substitution $z=t^{-b}$, the function $h(z)=\rho(z^{-1/b})^b$ is nondecreasing and $h(z)/z=(z^{-1/b}\rho(z^{-1/b}))^b$ is nonincreasing. These two monotonicity conditions define the usual quasi-concave cone on $(0,\infty)$.

Using Tonelli, first substitute $y=tx$ (Jacobian $x$), then integrate in $0<x<\rho(t)$ using homogeneity. The endpoint of each ray has no effect on the inner integral. We obtain

$$\int_Du=\int_0^\infty \frac{u(1,t)}a\rho(t)^a\,dt,$$

and the analogous formula for $v$ with $b$. The substitution $t=z^{-1/b}$ now gives

$$\int_Du=\int_0^\infty h(z)^r W(z)\,dz,\qquad\int_Dv=\int_0^\infty h(z)V_*(z)\,dz,$$

where

$$W(z)=\frac{u(1,z^{-1/b})}{ab}z^{-1/b-1},\qquad V_*(z)=\frac{v(1,z^{-1/b})}{b^2}z^{-1/b-1}.$$

For a rectangle $(0,x_0)\times(0,y_0)$ the radial function is $\rho(t)=\min(x_0,y_0/t)$, so

$$h(z)=\min(x_0^b,y_0^b z).$$

In particular every kernel $k_s(z)=\min(1,z/s)$, $s>0$, is exactly realized by $x_0=1$, $y_0=s^{-1/b}$. Suppose $A_2$ is finite (otherwise the upper bound is automatic). Each such kernel satisfies

$$\left(\int k_s^r W\right)^{1/r}\le A_2^p\int k_s V_*,$$

because the rectangle ratio raised to the $p$th power is the displayed ratio. Sinnamon’s Proposition 2.8 [6, p. 498] (also [author manuscript, p. 10](https://www.math.uwo.ca/faculty/sinnamon/pdf/lorentz.pdf#page=10)), with its exponents $1,r$ and cone parameters $0,1$, states that if the displayed kernel upper bound has constant $B$, it holds for every nonnegative quasi-concave $h$ with constant $2B$. The functions $W,V_*$ are nonnegative measurable on the positive line, and the monotonicity and nonnegativity of the transformed $h$ have been established. Applying the theorem with $B=A_2^p$ gives

$$\left(\int_Du\right)^{p/q}\le 2A_2^p\int_Dv.$$

The bounded nonnull denominator is finite and positive by the local integrability and positivity hypotheses. Taking the $p$th root of the ratio and then the supremum yields $C_2\le2^{1/p}A_2$. Since rectangles are decreasing domains the opposite inequality is immediate.

Finally Bârză's height-one expression $\widetilde A$ in the Remark is exactly $A_2$: homogeneity and the substitution $y=tx$ give

$$\int_{[0,x_0]\times[0,1]}u=\int_0^{x_0}x^{a-1}U(1/x)\,dx,$$

and similarly for $v$. The line primitives are finite because in the radial formula for the unit square the factor $\rho(t)^a/a=\min(1,1/t)^a/a$ is bounded below by a positive constant on every bounded positive interval. Dilation sends an arbitrary positive rectangle $(x_0,y_0)$ to the height-one rectangle $(x_0/y_0,1)$, multiplying the two masses by $y_0^a,y_0^b$, whose powers cancel in the ratio by $a/q=b/p$. Taking suprema proves the equality.
$\square$

## Related work

Bârză’s 1999 thesis [1, Theorem 2.6, pp. 19–20] already gives the upper estimate for homogeneous weights; the 2005 paper asks about the reverse comparison. Bârză’s printed Theorem 3 [2, p. 77] gives the inconsistent pair of bounds $A\le C_2\le(p/q)^{1/q}A$ for $p<q$. These bounds are incompatible for finite positive $A$; our counterexamples do not depend on how they might be corrected. There is also a finite diagnostic for the printed Eq. (6) on p. 79. Take the constant weight $u\equiv1$, $\alpha=0$, $t=1$ and the increasing sequence $a_k=1-2^{-(k-1)}$. At $n=5$ its left-hand integral is $a_5=15/16$, whereas the printed final lower bound is $0^3+(1/2)^3+(3/4)^3+(7/8)^3>15/16$. This diagnostic is independent of the main result.

The product-weight rectangle equality is due to Bârză, Persson and Soria [3, Theorem 2.5]; see also [4, Eq. (7), p. 304]. Bârză, Persson and Stepanov [4, Example 3.2, pp. 310–311] showed that the all-domain and rectangle tests need not be uniformly comparable for general nonhomogeneous weights; their example involving weights of the form $u(xy),v(xy)$ is distinct from the present angular counterexamples with homogeneity. The positive rectangle comparison is a consequence of earlier quasi-concave theory, as explained above.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/ad14e4d0af65e5e82ee8e3ed3b7edc63a1633cb7/results/analysis/barza-angular-homogeneous-weight-counterexamples/lean) verifies the angular counterexamples, actual integral bounds, local integrability up to the axes and finite positive angular data without external theorem premises. It also checks the representative and exhaustion steps, variable transformations, height-one equality and finite diagnostic of (6). Two established inputs remain explicit: the all-domain characterization of the embedding [3, Theorem 2.2] (as recalled in [2, Eq. (2)]), and the quasi-concave comparison [6, Proposition 2.8] used in Proposition 2. The layer-cake identity is already formalized in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Layercake.lean#L498), but is not by itself the first input. All twenty-five modules were independently replayed; the twenty-one reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the angular-weight counterexamples, the reductions and estimates, and the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source, proof, established inputs, formal coverage and prior results. This is not human peer review.

## Revision history

A single staircase replaces the separated angular bumps, with simpler finite-family estimates and explicit completed-measure reductions. The conclusions are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/d21266355370995eda74ee08542b9975ec077997/results/analysis/barza-angular-homogeneous-weight-counterexamples/note.pdf).

## References

**[1]** Sorina Bârză. [Weighted multidimensional integral inequalities and applications](https://www.diva-portal.org/smash/get/diva2%3A999095/FULLTEXT01.pdf). PhD thesis, Luleå University of Technology, 1999:30, 1999.

**[2]** Sorina Bârză. [Multidimensional integral inequalities with homogeneous weights](https://generalmathematics.ro/wp-content/uploads/2020/03/sbarza.pdf). *General Mathematics*, 13(1):73–82, 2005.

**[3]** Sorina Bârză, Lars-Erik Persson and Javier Soria. Sharp weighted multidimensional integral inequalities for monotone functions. *Mathematische Nachrichten*, 210:43–58, 2000. [doi:10.1002/(SICI)1522-2616(200002)210:1<43::AID-MANA43>3.0.CO;2-E](https://doi.org/10.1002/%28SICI%291522-2616%28200002%29210%3A1%3C43%3A%3AAID-MANA43%3E3.0.CO%3B2-E).

**[4]** Sorina Bârză, Lars-Erik Persson and Vladimir D. Stepanov. On weighted multidimensional embeddings for monotone functions. *Mathematica Scandinavica*, 88(2):303–319, 2001. [doi:10.7146/math.scand.a-14328](https://doi.org/10.7146/math.scand.a-14328).

**[5]** Lech Maligranda. [Weighted inequalities for monotone functions](https://documat.unirioja.es/servlet/articulo?codigo=5402). *Collectanea Mathematica*, 48(4–6):687–700, 1997.

**[6]** Gord Sinnamon. Embeddings of concave functions and duals of Lorentz spaces. *Publicacions Matemàtiques*, 46(2):489–515, 2002. [doi:10.5565/PUBLMAT_46202_10](https://doi.org/10.5565/PUBLMAT_46202_10).
