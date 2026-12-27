# An Optimal Degree-Eight Algebraic Trefoil Tube (1994)

The minimum degree of a real polynomial whose entire real zero locus is the boundary of a tubular neighbourhood of a trefoil knot is eight. We give an explicit polynomial with rational coefficients and prove that its entire zero level is a smooth compact trefoil tube, attaining Kuperberg's established lower bound.

## Original question and scope

> What is the lowest possible degree of a polynomial surface in $\mathbb R^3$ which is the boundary of the tubular neighborhood of a trefoil knot?

Greg Kuperberg, *Quadrisecants of Knots and Links* (1994) [@kuperberg1994quadri], §6, Question 22, p. 49, asks for the least degree of a polynomial surface bounding a tubular neighbourhood of a trefoil. The same question appears as Question 6.5 in the revised 2002 arXiv version [@kuperberg2002quadri]. His Corollary 4 (revised Corollary 1.4) already proves the lower bound eight for any nonzero polynomial whose zero set contains the boundary of a knotted solid torus. Thus it suffices to attain eight.

Kuperberg's own 8 July 1992 posting offered $100 for the minimum degree of a polynomial with a knotted torus as its entire real zero set [@kuperberg1992prize]. The revised arXiv version distinguishes tori knotted on the outside as a separate lower-bound conjecture (Conjecture 6.3) [@kuperberg2002quadri]. We settle the explicit trefoil-tube question and the minimum among boundaries of knotted solid tori; we do not claim the outside-knotted conjecture or unconditional resolution, eligibility, acceptance, or payment of the broadly worded historical prize.

Klaus [@klaus2010trefoil] gave an explicit degree-fourteen polynomial. His later report [@klaus2014degrees, pp. 32–33] improves the bound to twelve using the trefoil's six-stick representation.

## Construction and proof

Let
\[
D=1+x^2+y^2+z^2,\quad R=x^2+y^2,\quad Q=4R-\tfrac34D^2.
\]
Define
\[
P=5Q^2+\tfrac12RD^3-3RDQ
-\operatorname{Re}\!\left[4(x+iy)^2(2z-i(D-2))^3\right]
-\tfrac1{4096}D^4.
\]
All coefficients are rational. Each term has total degree at most eight, and on the \(z\)-axis the polynomial equals \((45/16-1/4096)(1+z^2)^4\), so its degree is exactly eight.

Under inverse stereographic projection set
\[
U=\frac{2(x+iy)}D,\qquad V=\frac{2z+i(D-2)}D.
\]
Then \((U,V)\in S^3\subset\mathbf C^2\), the omitted point is \((0,i)\), and \(D=2/(1-\operatorname{Im} V)\). Write \(u=|U|^2\), \(q=u-\tfrac34\), \(s=\sqrt{1-u}=|V|\), and where both coordinates are nonzero let \(\theta=2\arg U-3\arg V\) modulo \(2\pi\). With \(\varepsilon=1/4096\), direct substitution gives
\[
P/D^4=G-\varepsilon,\qquad
G=5q^2+Du(1/8-3q/4-s^3\cos\theta).
\]
The product \(u s^3\cos\theta\) is interpreted continuously as zero when either coordinate vanishes.

The identity
\[
s^3-(1/8-3q/4)=(s-1/2)^2(s+1/4)=q^2 M(s),\quad
M(s)=\frac{s+1/4}{(s+1/2)^2}
\]
holds since \(q=1/4-s^2\). For \(0\le s\le1\), \(0<M(s)\le1\). Also \(Du=4R/D\le4\). Consequently
\[
G=Bq^2+A(1-\cos\theta),\qquad B=5-DuM(s)\ge1,\quad A=Du s^3\ge0.
\]
In particular \(G\ge q^2\), and its zero set is exactly the circle
\[
(U,V)=((\sqrt3/2)e^{3it},(1/2)e^{2it}),\qquad t\in\mathbb R/2\pi\mathbb Z.
\]
This is the standard \((3,2)\) torus knot, a trefoil. It avoids the omitted point of stereographic projection.

We now verify the entire sublevel \(G\le\varepsilon\) is a smooth disk tube about that core. First \(|q|\le1/64\). On the slightly larger neighbourhood \(|q|\le1/32\) we have \(u\ge1/2\), \(2/5\le s\le3/5\), and \(D\ge1\). Thus \(A\ge4/125\), and \(G\le\varepsilon\) implies \(1-\cos\theta<1\). There is a unique representative \(|\theta|<\pi/2\).

Use coordinates \(t\in\mathbb R/2\pi\mathbb Z\), \(|q|<1/32\), \(|\theta|<\pi/2\) by setting
\[
\arg V=2t,\qquad \arg U=3t+\theta/2.
\]
These are smooth invertible angular coordinates on the specified neighbourhood: of the two lifts of \(\arg V/2\), exactly one gives the prescribed \(\arg U\); equivalently equality of the two angles with the same \(\theta\) forces \(t-t'\) to be a multiple of \(2\pi\). In these coordinates \(A,B\) depend on \(q,t\) only.

For fixed \(t\), denote differentiation in \(u\) by a prime. On \(|q|\le1/32\),
\[
D\le5,\quad |D'|\le125/8,\quad |M'(u)|\le4.
\]
Indeed \(D=2/(1-s\sin(2t))\), \(s'= -1/(2s)\), and \(dM/du=1/[2(s+1/2)^3]\). Therefore
\[
|B'|\le5+125/8+16<37,\qquad 2B+qB'>0.
\]
Define
\[
w=q\sqrt B,\qquad h=\sqrt{2A}\sin(\theta/2).
\]
At fixed \(t\), \(w\) is a strictly increasing smooth function of \(q\) with positive derivative. At \(q=\pm1/32\) its magnitude is at least \(1/32\). At fixed \(q,t\), \(h\) is a strictly increasing function of \(\theta\) with positive derivative; at \(\theta=\pm\pi/2\) its magnitude is at least \(\sqrt{4/125}\). Both bounds exceed \(1/64\).

Thus every \((t,w,h)\) in \(S^1\times\{w^2+h^2\le1/4096\}\) has a unique smooth inverse obtained first by solving for \(q\) and then for \(\theta\). The inverse remains strictly within the larger coordinate neighbourhood. Conversely every point of the sublevel lies in that neighbourhood and satisfies exactly
\[
G=w^2+h^2.
\]
The full sublevel is therefore a smooth embedded disk bundle, with core the trefoil. The coordinate map extends to a larger disk by the strict margins, so it is a tubular neighbourhood. Its boundary is a single smooth torus; \(dP=D^4dG\ne0\) on \(P=0\) because \(w^2+h^2=\varepsilon>0\). There are no additional zero components. The sublevel is compact; alternatively \(u\to0\) at infinity and \(G\ge q^2\to9/16>\varepsilon\).

Kuperberg's lower bound now gives the exact minimum eight. Clearing denominators by 4096 yields integer coefficients.

## Related Work

The construction is independently derived. Closest located earlier bounds are the explicit degree fourteen of Klaus (2010) and his later degree-twelve bound (2014). No same-scope degree-eight proof was located in the current repository or fresh complete Left to Solve search (97,622 entries), or in targeted literature and archive searches. External index access is incomplete, and Klaus's 2025 conference lecture itself was not reviewed; this is not a guarantee of absolute priority.

## AI Usage

OpenAI Dot developed the construction and proof and searched for earlier results.

## AI Reviewers

Independent OpenAI Dot reviews checked the polynomial identities, explicit neighbourhood parametrization, regularity, and source scope. No human peer review or Lean formalization is claimed.
