# Failure of the angular criterion for planar homogeneous weights (2005)

## The question

Sorina Bârza, [*Multidimensional Integral Inequalities with Homogeneous Weights*](https://generalmathematics.ro/wp-content/uploads/2020/03/sbarza.pdf), General Mathematics 13(1) (2005), 73–82, studies separately decreasing nonnegative functions with positive locally integrable weights \(u,v\) homogeneous of degrees \(\alpha,\beta>-2\). Let \(0<p\le q<\infty\) and assume \((\alpha+2)/q=(\beta+2)/p\).

Let \(D\) range over decreasing domains, meaning that its indicator is separately nonincreasing. Define
\[
 C_2=\sup_D\frac{(\int_D u)^{1/q}}{(\int_D v)^{1/p}},\qquad
 A_2=\sup_{a,b>0}\frac{(\int_{[0,a]\times[0,b]}u)^{1/q}}
 {(\int_{[0,a]\times[0,b]}v)^{1/p}}.
\]
It suffices to test bounded nonnull domains by exhaustion. With \(U(t)=\int_0^t u(1,y)\,dy\) and \(V(t)=\int_0^t v(1,y)\,dy\), Bârza's Theorem 3, p. 77, uses
\[
 A=\sup_{t>0}
 \left(t^{\beta-\alpha}\frac{U(t)}{V(t)}\right)^{1/q}
 \left(\int_t^\infty V(s)s^{-\beta-3}\,ds\right)^{1/q-1/p}.
\]

Her [Remark, p. 81](https://generalmathematics.ro/wp-content/uploads/2020/03/sbarza.pdf#page=9) discusses the finiteness of \(A\) and \(A_2\) and asks whether they are generally comparable, with a factor independent of the weights.

**Theorem.** For every fixed \(0<p\le q<\infty\) there are weights of degrees \(\alpha=2(q/p-1)\) and \(\beta=0\) for which \(C_2\) is uniformly bounded, but \(A\) is finite and arbitrarily large. For \(p=q=1\) there is one pair of strictly positive finite-valued locally integrable degree-zero weights with \(A=\infty\) and \(A_2\le C_2\le2\).

## 1. Degree-zero counterexample

Let \(\phi:(0,\infty)\to[1,\infty)\) be finite-valued, measurable, and satisfy
\[
 \int_0^\infty\phi(s)\min(1,s^{-2})\,ds<\infty.
\]
Define \(u(x,y)=\phi(y/x)\), \(v(x,y)=\phi(y/(2x))\) off the axes, and \(u=v=1\) on the axes including the origin. Both are strictly positive and homogeneous of degree zero. The change of variables \(y=sx\) gives
\[
 \int_{[0,R]^2}u=\frac{R^2}{2}\int_0^\infty\phi(s)\min(1,s^{-2})\,ds;
\]
the same formula with \(\phi(s/2)\) shows local integrability of \(v\). Also \(V(t)=2U(t/2)\).

For every decreasing domain \(D\), the map \(T(x,y)=(x/2,y)\) sends \(D\) into itself and \(v(T(x,y))=u(x,y)\) off the axes. Its Jacobian is \(1/2\), so \(\int_D u=2\int_{T(D)}v\le2\int_Dv\). For \(p=q=1\), this gives \(C_2\le2\) and \(A=\sup_t U(t)/V(t)\). The integral with exponent zero in the definition of \(A\) is finite and positive, since
\[
 \int_t^\infty V(s)s^{-3}\,ds=
 \frac{V(t)}{2t^2}+\frac12\int_t^\infty\phi(y/2)y^{-2}\,dy.
\]

Taking \(\phi(s)=1+M\mathbf 1_{(1,2)}(s)\), \(M\ge1\), gives \(1+M/2=U(2)/V(2)\le A\le1+M\). Thus the finite quantities are not uniformly comparable.

For a single pair with infinite \(A\), let \(s_j=2^{j^2}\) and \(\phi(s)=1+\sum_{j\ge1}s_j^{1/2}\mathbf1_{(s_j,2s_j)}(s)\). Its bumps are locally finite and each contributes at most \(s_j^{-1/2}\) to the weighted angular integral; these contributions are summable. At \(t=2s_j\),
\[
 U(2s_j)\ge s_j^{3/2},\quad
 V(2s_j)=2U(s_j)\le2(s_j+(j-1)s_{j-1}^{3/2})\quad(j\ge2).
\]
The ratio of the right-hand bound for \(V\) to \(s_j^{3/2}\) tends to zero, proving \(A=\infty\). This contradicts Bârza's claimed equality \(A=C_2\) for \(p=q\) and the finiteness equivalence in the Remark. The printed Eq. (6), p. 79, also fails for \(u\equiv1\), \(\alpha=0\): the left-hand side is \(a_nt\), whereas the last right-hand side is \(t^2\sum_{k=2}^n a_{k-1}^3\), which diverges as \(a_k\to1\).

## 2. Every fixed pair of exponents

Let \(r=q/p\ge1\), \(S_1=\{x<y<2x\}\), \(S_2=\{2x<y<4x\}\), and \(M\ge1\). On the positive quadrant define
\[
 u_M=(xy)^{r-1}(1+M^r\mathbf1_{S_1}),\qquad v_M=1+M\mathbf1_{S_2}.
\]
These weights are positive a.e., locally integrable, and homogeneous of degrees \(2(r-1),0\), respectively, with the necessary scaling. For \(r>1\) extend \(u_M\) homogeneously along the nonzero axes, with value zero at the origin as required by positive degree. The previous degree-zero example meets literal pointwise positivity even there.

Put \(d=|D|\), \(B=|D\cap S_2|\) for a bounded decreasing domain \(D\). Each positive point of \(D\) satisfies \(xy\le d\). The map \(T(x,y)=(x/2,y)\) sends \(D\cap S_1\) into \(D\cap S_2\), so \(|D\cap S_1|\le2B\). For \((x,y)\in D\cap S_1\), the rectangle \((x/5,x/4)\times(x/2,3x/4)\) lies in \(D\cap S_2\) and has area \(x^2/80\). Thus \(xy\le160B\). Taking \(K_r=2\cdot160^{r-1}\) gives
\[
 \int_D u_M\le d^r+K_r M^rB^r\le K_r(d+MB)^r
 =K_r(\int_Dv_M)^r.
\]
Hence \(C_2\le K_r^{1/q}\) independently of \(M\).

At \(t=2\), \(U(2)\ge c_rM^r\), \(c_r=\int_1^2y^{r-1}dy>0\), \(V(2)=2\), and \(J(2)=\int_2^\infty V(s)s^{-3}ds\le 1/2+M/4\le3M/4\). Since \(1-r\le0\), substitution into \(A^q\) yields \(A^q\ge c'_r M\) with \(c'_r>0\). For every \(t>0\), \(U(t)\le(1+M^r)t^r/r,\; V(t)\ge t,\; J(t)\ge1/t\). The powers of \(t\) cancel in \(A^q\), giving \(A^q\le (1+M^r)/r\). Thus \(A\) is finite and tends to infinity as asserted.

## 3. Rectangle criterion from known theory

The homogeneous rectangle criterion
\[
 A_2\le C_2\le2^{1/p}A_2
\]
is an application of Maligranda's theorem (*Weighted inequalities for monotone functions*, Collectanea Mathematica 48 (1997), 687–700, Theorem 3), as restated by Gord Sinnamon, [*Embeddings of concave functions and duals of Lorentz spaces*](https://doi.org/10.5565/PUBLMAT_46202_10), Publ. Mat. 46(2) (2002), 489–515, [Proposition 2.8, author manuscript p. 10](https://www.math.uwo.ca/faculty/sinnamon/pdf/lorentz.pdf#page=10). This is not a new positive comparison theorem.

For a bounded nonnull decreasing domain, define \(\rho(t)=\sup\{x:(x,tx)\in D\}\), \(a=\alpha+2,b=\beta+2,r=a/b=q/p\). By decreasing one coordinate, \(\rho\) is nonincreasing and \(t\rho(t)\) is nondecreasing. Hence \(h(z)=\rho(z^{-1/b})^b\) is nondecreasing with \(h(z)/z\) nonincreasing, i.e. quasi-concave in the interpolation-theory sense. The two substitutions \(y=tx,\ z=t^{-b}\) produce
\[
 \int_D u=\int_0^\infty h(z)^r w(z)\,dz,\qquad
 \int_D v=\int_0^\infty h(z)v_*(z)\,dz
\]
with \(w(z)=u(1,z^{-1/b})z^{-1/b-1}/(ab)\) and \(v_*(z)=v(1,z^{-1/b})z^{-1/b-1}/b^2\). A rectangle corresponds to \(h(z)=\min(x_0^b,y_0^b z)\), a positive multiple of \(\min(1,z/s)\) with \(s=(x_0/y_0)^b\).

Thus the weighted domain ratio raised to the \(p\)-th power is \(\|h\|_{L^r(w)}/\|h\|_{L^1(v_*)}\), and the supremum over the minimum kernels equals \(A_2^p\). Sinnamon's Proposition 2.8 with exponents \(1,r\) and parameters \(0,1\) gives the upper bound \(2A_2^p\) for every quasi-concave \(h\). Take \(p\)-th roots and exhaust arbitrary domains; the lower bound is immediate. The same estimate follows by the classical concave-majorant result of Bennett and Sharpley (*Interpolation of Operators*, 1988, Chapter II, Proposition 5.10): the majorant is at most \(2h\), a bounded concave majorant vanishing at zero is a positive integral of \(\min(z,s)\), and Minkowski and the rectangle tests give the inequality. The height-one expression \(\widetilde A\) in the 2005 Remark equals \(A_2\) by homogeneity and scaling.

## Related Work

Bârza–Persson–Soria, [*Sharp Weighted Multidimensional Integral Inequalities for Monotone Functions*](https://doi.org/10.1002/(SICI)1522-2616(200002)210:1%3C43::AID-MANA43%3E3.0.CO;2-E), Math. Nachr. 210 (2000), 43–58, established rectangle equality for product weights. Bârza–Persson–Stepanov, [*On Weighted Multidimensional Embeddings for Monotone Functions*](https://doi.org/10.7146/math.scand.a-14328), Math. Scand. 88 (2001), 303–319, showed no general uniform all-domain/rectangle comparison for arbitrary nonhomogeneous weights. Their weights \(u(xy),v(xy)\) differ from this angular criterion. The positive rectangle criterion here is entirely a prior theorem application. The original new contribution is the failure of comparability and finiteness equivalence for \(A\). The full 1997 Maligranda and 2000 papers were not recovered; the relevant earlier statements are given in directly available later primary sources.

## AI Usage

OpenAI Dot developed the counterexamples and estimates and prepared the exposition.

## AI Reviewers

Two separate OpenAI researchers independently checked the original question and mathematical counterexamples, one as a blind control. The first review located the earlier quasi-concave embedding theorem; the blind reviewer checked that attribution after the independent verdict. No human peer review or proof-assistant verification is claimed.
