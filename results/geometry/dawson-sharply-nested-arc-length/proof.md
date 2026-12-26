# Proof

We resolve [Dawson, 2009, Observation 4.6, p. 98](https://www.impan.pl/shop/en/publication/transaction/download/product/86578#page=10). The question explicitly requests optimal arc-length bounds in terms of endpoint Hausdorff distance. The source's upper-bound argument assumes every difference body contains zero; its preceding Definition 3.11 does not literally require this, so both versions are addressed.

## The optimal constant

Write \(h_K\) for the support function and \(b(D)=2\int h_D\,d\sigma\) for mean width, with sphere probability measure \(\sigma\). Hausdorff distance is the uniform norm of support-function difference. Set
\[
\beta_d=\int |u_1|\,d\sigma=\frac{\Gamma(d/2)}{\sqrt\pi\,\Gamma((d+1)/2)}.
\]
For each origin-containing Minkowski increment \(D\) let \(R(D)=\max_{x\in D}|x|\). It contains a segment \([0,v]\) with \(|v|=R(D)\), so \(b(D)\ge \beta_d R(D)\). If \(A_t=A_s+D_{s,t}\), widths telescope and each step distance is \(R(D_{s,t})\). Thus
\[
L\le b(D_{0,1})/\beta_d\le 2\rho_H(A_0,A_1)/\beta_d .
\]
This is Dawson's upper-bound argument. The exact segment mean width follows from the polar-coordinate density proportional to \(\sin^{d-2}\theta\); the source used exponent \(d-1\), giving the incorrect planar value \(1/\pi\) in place of \(2/\pi\).

## A measurable orientation allocation

For any compact metric probability \(\nu\), there exists a measurable map \(v:[0,1]\to \operatorname{supp}\nu\) with law \(\nu\) such that every nonempty open time interval gives positive mass to every open target set of positive \(\nu\)-measure. Enumerate countable basis pairs \((I_n,U_n)\) with \(\nu(U_n)>0\). Choose disjoint positive-measure compact nowhere dense \(E_n\subset I_n\) of mass \(a_n\le 2^{-n-2}\nu(U_n)\), using a sufficiently small fat Cantor set in the open remainder after earlier finite choices. Map normalized Lebesgue measure on \(E_n\) to \(\nu|_{U_n}/\nu(U_n)\). The sum of assigned image measures is at most \(\nu/4\). Map the residual time mass to the normalized residual target measure. Such maps exist by atomlessness of Lebesgue measure and measurable representation of any compact metric probability by a uniform random variable. The required local positivity follows from the enumerated basis pairs.

## Exact attainment between ball endpoints

Use this lemma with uniform sphere law. For \(s<t\), define
\[
h_{D_{s,t}}(u)=\int_s^t (v(a)\cdot u)_+\,da.
\]
These continuous sublinear functions define compact convex sets. They are positive on every unit vector because the positive cap receives positive time mass, hence their minimum on the sphere is positive and zero belongs to each interior. Overall uniformity implies that every great sphere has a null preimage. Thus differentiation under the integral at every nonzero \(u\) gives the support point
\[
p(u)=\int_s^t \mathbf1_{v(a)\cdot u>0}v(a)\,da.
\]
Every supporting face is a singleton. For distinct unit \(u,w\), the open wedge \(z\cdot u>0,z\cdot w<0\) is nonempty and receives positive time mass. The integrand in \(u\cdot(p(u)-p(w))\) is nonnegative everywhere, strictly positive on that wedge, hence \(p(u)\ne p(w)\). Thus every boundary point has a unique supporting normal and the body is smooth. All positive-length increments are smooth and strictly convex.

Define \(A_t=A_0+D_{0,t}\). The increments hold by additivity; the path is injective by strict nesting and is continuous by the support-function integral. Its endpoint difference is \((\beta_d/2)B\). For \(f_a(u)=(v(a)\cdot u)_+\) on the sphere, \(\|f_a\|_\infty=1\). The length of the indefinite integral in \(C(S^{d-1})\) is \(\int\|f_a\|_\infty\,da=1\). To see the lower bound without any differentiability principle, approximate \(f\) in Bochner \(L^1\) by a step function \(g\) on finitely many intervals (approximate by simple functions, then approximate measurable sets by finite unions of intervals). For this partition,
\[
\sum_J\left\|\int_J f\right\|_\infty\ge
\sum_J\left\|\int_J g\right\|_\infty-\|f-g\|_{L^1}
=\int\|g\|_\infty-\|f-g\|_{L^1}\ge1-2\|f-g\|_{L^1}.
\]
Together with the triangle inequality this proves length one. The ratio is therefore exactly \(2/\beta_d\), even though no finite partition attains its upper estimate. Scaling the increments gives any fixed concentric ball endpoints, and equality in the universal bound forces a ball difference because \(h_D\le R(D)\) with equal mean only for a constant support function.

## Fixed smooth zonoid endpoints

More generally, let the endpoint difference \(D\) be a smooth zonoid containing zero in its interior. Write \(D=c+Z\) with \(Z\) centered and \(h_Z(u)=\int |u\cdot v|\,d\mu(v)\) for a finite even positive sphere measure \(\mu\), the classical zonoid representation. The set of integrals \(\int a(v)v\,d\mu(v)\), \(|a|\le1\), is compact convex by weak-* compactness and has support function \(h_Z\). Because \(c\in\operatorname{int}Z\), choose an odd \(a\) with \(|a|\le r<1\) and \(\int a(v)v\,d\mu(v)=c\), by scaling and oddizing. Then
\[
d\nu(v)=2(1+a(v))\,d\mu(v),\qquad h_D(u)=\int(u\cdot v)_+\,d\nu(v),\qquad
M=\nu(S^{d-1})=b(D)/\beta_d.
\]
Use the allocation lemma for \(\nu/M\) and define increments with support \(M\int_s^t (u\cdot v(a))_+\,da\). The endpoint is \(D\), every increment contains zero in its interior by local positive mass, and all are smooth by the following criterion.

For a body with support \(\int(u\cdot v)_+\,d\eta(v)\), smoothness is equivalent to positive \(\eta\)-mass of the union of the two strict sign-conflict wedges for every pair of distinct unit normals \(u,w\). Indeed, all points of this body have form \(\int q(v)v\,d\eta(v)\) with \(0\le q\le1\), by weak-* compactness and equality of support functions. A common support point for \(u,w\) requires \(q=1\) where either dot product is positive and \(q=0\) where either is negative, which is possible exactly when strict conflicts have zero mass. Endpoint smoothness therefore forces positive mass in the open conflict sets, and this persists in each time interval by the allocation lemma. No strict convexity of the general zonoid is required.

The same length computation, with integrand norm \(M\), gives length \(M=b(D)/\beta_d\), the optimal fixed-endpoint bound in this class.

## Literal definition without normalization

For \(A_t=(r+\delta t)B+g(t)e_1\), with \(r,\delta>0\), \(g\) continuous and \(g(0)=g(1)=0\), all differences are smooth balls translated by \((g(t)-g(s))e_1\). The arc is injective because its radii are strictly increasing. Hausdorff distances are \(\delta(t-s)+|g(t)-g(s)|\). Thus length is \(\delta+\operatorname{Var}(g)\), with endpoint distance \(\delta\); variation may be arbitrarily large or infinite. This is why the normalized nesting hypothesis used in the original upper-bound proof matters.

## Prior and verification

Dawson's mean-width estimate and the ellipse example in Observation 4.5 are credited. Observation 4.6 is a separate explicitly posed sharp endpoint question. We did not find an exact later answer in the examined literature and open-problem catalogs. The use of support functions, standard zonoid representation, and atomless probability parameterization is classical. Research led by OpenAI Dot; a separate research review checked the exact primary and proof.
