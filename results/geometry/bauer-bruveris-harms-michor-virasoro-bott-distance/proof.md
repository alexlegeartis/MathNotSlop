# The sharp Sobolev distance threshold on the Virasoro–Bott group (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

31 December 2026

## Abstract

The right-invariant metric with squared norm $\|u\|_{H^s}^2+a^2$ at identity on the smooth Virasoro–Bott group has identically zero distance for $0\le s\le1/2$ and separates all points precisely for $s\ge3/2$. In the intermediate range $1/2<s<3/2$, the distance is exactly the pullback of the genuine distance on the diffeomorphism group: all and only pairs in the same central fiber have distance zero. A critical Fourier transport estimate controls the log derivative of a diffeomorphism along any finite-length path and thus the central displacement. The classification holds for the circle and for compactly supported or Schwartz-displacement diffeomorphisms of the line, with real or circle center.

## Original question

Bauer, Bruveris, Harms and Michor [1] established the sharp threshold for point separation by fractional right-invariant Sobolev metrics on the circle diffeomorphism group. In the final discussion of the second preprint version (23 September 2011) they ask:

> Another interesting question is, wether this result carries on to the Virasoro-Bott group.

Source: [Bauer, Bruveris, Harms and Michor, arXiv:1105.0327v2, p. 14](https://arxiv.org/pdf/1105.0327v2#page=14); repeated in [v3, p. 15](https://arxiv.org/pdf/1105.0327v3#page=15) and the [authors' journal version, p. 15](https://www.mat.univie.ac.at/~michor/vanishing-hs.pdf#page=15).

The obstacle identified in that discussion is the control of the central cocycle along the flow of a vector field. In the later survey, Bauer, Bruveris and Michor [2], §7.4, Remark 7.11 and the following question ask about the interval $0<s<1$ in particular.

## Main result

The Bott extension of a smooth diffeomorphism group has elements $(\varphi,\alpha)$, where $\varphi$ is a base diffeomorphism and $\alpha$ the central coordinate. We use the standard inhomogeneous right-invariant metric whose squared norm at identity is
$$
 \|(u,a)\|_s^2=\|u\|_{H^s}^2+a^2 .
$$
Here $u$ is a smooth vector field and $a$ the central velocity. Write $d_s^V$ for the induced path distance on the extension and $d_s^D$ for that on the base, with the same base norm.

**Theorem.** For the orientation-preserving smooth circle diffeomorphism group and its Bott extension, the following statements hold.

1. For $0\le s\le1/2$, the distance $d_s^V$ is identically zero.
2. For $1/2<s<3/2$, $d_s^V((\varphi,\alpha),(\psi,\beta))=d_s^D(\varphi,\psi)$. The base distance separates points, but the center does not: precisely the pairs with equal base diffeomorphisms have zero distance.
3. For $s\ge3/2$, $d_s^V$ separates all distinct extension elements.

The same assertions hold for the compactly supported and Schwartz-displacement smooth diffeomorphisms of the real line, and for either a real or a circle center. In particular at the critical order $s=3/2$, arbitrarily short paths cannot produce a fixed nonzero central displacement. This is a result about path distance on smooth groups, not about geodesic completeness or the universal cover of the base.

## The group and horizontal lift

Let $D$ denote one of the groups: $D=\operatorname{Diff}_+^\infty(S^1)$, $D=\operatorname{Diff}_c^\infty(\mathbb R)$, or $D=\operatorname{Diff}_{\mathcal S}^\infty(\mathbb R)$ (smooth diffeomorphisms whose displacement from identity is Schwartz). The compact-support group on the line is orientation-preserving automatically. The Schwartz group here is its orientation-preserving counterpart; its derivative tends to 1 at infinity. Work with smooth or piecewise smooth curves in the corresponding smooth group. On the circle write $x$ modulo $2\pi$, using increasing lifts to calculate periodic derivatives. The real Bott extension $V=D\times_c\mathbb R$, with elements denoted $(\varphi,\alpha)$, has multiplication
$$
\begin{aligned}
 (\varphi,\alpha)(\psi,\beta)&=(\varphi\circ\psi,\alpha+\beta+c(\varphi,\psi)),\\
 c(\varphi,\psi)&=\frac12\int \log(\varphi'\circ\psi)\,(\log\psi')'\,dx .
\end{aligned}
$$
This is the Bott normalization in §7.2 of [2] and §2.1 of [3]; the integral runs over a period or the real line as appropriate. All line derivatives and integrands in use decay, and the coordinate formula is independent of the chosen circle lift. Since $c(\varphi,\varphi^{-1})=c(\mathrm{id},\varphi)=c(\varphi,\mathrm{id})=0$, inverses are $(\varphi^{-1},-\alpha)$ and shifts $(\mathrm{id},a)$ are central.

For a path $(\varphi(t),\alpha(t))$ set
$$
u=\dot\varphi\circ\varphi^{-1},\quad h=\log\varphi',
 \qquad a=\dot\alpha-\frac12\int h_t h_x\,dx .
$$
These are the right-trivial velocity coordinates: differentiate $c(\varphi(t+\tau),\varphi(t)^{-1})$ at $\tau=0$ and change variables $x=\varphi(t,y)$, obtaining $-\tfrac12\int \varphi_{tx}\varphi_{xx}/\varphi_x^2\,dy$. Thus the length is
$$
L_s=\int_0^T \sqrt{\|u(t)\|_{H^s}^2+|a(t)|^2}\,dt . \tag{1}
$$
On $S^1$, use the norm $\|u\|_{H^s}^2=\sum_{k\in\mathbb Z}(1+k^2)^s|\widehat u_k|^2$, with Fourier coefficients normalized by $1/(2\pi)$; on $\mathbb R$ use the Fourier-transform norm with multiplier $(1+\xi^2)^s$. Choice of equivalent Sobolev norm does not affect the threshold, and the quantitative constants below may depend on the normalization. The conventional central metric coefficient is one. The base distance $d_s^D$ uses the same base norm, not just an equivalent one, for the exact equality below. The extension distance $d_s^V$ is the infimum of (1).

If a base curve is prescribed, starting at an arbitrary point with center coordinate $\alpha_0$, define $\alpha(t)=\alpha_0+\tfrac12\int_0^t\int h_r h_x\,dx\,dr$. It has $a=0$, hence equal length to the base curve. This is the horizontal lift formula in [3], §§2.3–2.4; the group calculation is independent of $s$. Every path projects to a base curve of length at most (1); hence
$$
d_s^V((\varphi,\alpha),(\psi,\beta))\ge d_s^D(\varphi,\psi). \tag{2}
$$
What remains is to determine separately whether a path of arbitrarily small length can move in the center.

## Vanishing center cost below the critical index

Bauer, Bruveris, Harms and Michor [3], §3.3 already construct loops in the base with arbitrary prescribed central displacement for the horizontal lift, using compact support on the line. A spatial dilation of a fixed compact-support loop preserves its Bott holonomy and makes its $H^s$ length small when $s<3/2$. This is an elementary consequence of their construction. We give a short fixed-loop construction and then a dilation argument on all three groups.

Take a nonzero smooth compact-support real function $f$ on $\mathbb R$, and set $g=f'$. Let $A(t)=1-\cos(2\pi t)$, $B(t)=\sin(2\pi t)$ for $0\le t\le1$. These functions vanish at both endpoints and their planar loop has $\int_0^1 (A'B-B'A)dt=2\pi\ne0$. For $|\lambda|$ sufficiently small, define
$$
\varphi_\lambda(t,x)=x+\lambda (A(t)f(x)+B(t)g(x)).
$$
Because the derivative in $x$ is uniformly close to 1, each $\varphi_\lambda$ is a compact-support orientation-preserving diffeomorphism. It is the identity at $t=0,1$. Write $H_\lambda(t,x)=\log\varphi_\lambda'(t,x)$. Its horizontal lift from central coordinate zero ends at $(\mathrm{id},b(\lambda))$, where
$$
\begin{aligned}
 b(\lambda)&=\frac12\int_0^1\int (H_\lambda)_t (H_\lambda)_x\,dx\,dt\\
 &=\frac{\lambda^2}{2}\left[\int_0^1 (A'B-B'A)\,dt\right]
 \left[\int f'g''\,dx\right]+O(|\lambda|^3).
\end{aligned}\tag{3}
$$
The expansion follows by differentiating $\log(1+\lambda (Af'+Bg'))$; both derivatives have uniformly bounded compact support and Taylor remainder $O(\lambda^2)$. The same-function cross integrals $\int f'f''$ and $\int g'g''$ vanish; $\int g'f''=-\int f'g''$ by integration by parts. Since $g=f'$, $\int f'g''=\int f'f'''=-\int (f'')^2\ne0$. Thus for a fixed sufficiently small $\lambda_0$, $b(\lambda_0)\ne0$. The function $b$ is continuous and $b(0)=0$, hence its range contains the interval from 0 to $b(\lambda_0)$. Reversing the loop changes the sign. Concatenating finitely many suitable copies realizes any prescribed real central shift $b$ exactly: choose an integer $N$ with $|b|/N\le |b(\lambda_0)|$, choose the matching $\lambda$ by the intermediate value theorem and orientation, and repeat $N$ times. A smooth monotone reparametrization flat at each endpoint can be used to smooth the concatenation without changing length or holonomy. For each prescribed $b$ we now have one fixed smooth compact-support base loop $\varphi(t,x)$ of finite length, with exact horizontal endpoint $b$.

Let $\epsilon>0$. On the line conjugate this fixed base loop by dilation $x\mapsto x_0+\epsilon x$, defining
$$
\varphi_\epsilon(t,x)=x_0+\epsilon\varphi(t,(x-x_0)/\epsilon).
$$
Its support in $x$ for all $t$ lies in a fixed bounded interval scaled by $\epsilon$. On the circle choose that scaled interval inside a coordinate arc of length less than $2\pi$ and extend by identity outside the arc; since the original loop is exactly identity on a neighborhood of the cut, the result is a smooth circle diffeomorphism, and images stay in the same interval. One may use the same scaled compact-support formula in either line group. Let $u(t,x)$ denote the Eulerian velocity of the original loop on the line. Direct inversion of the scaled map gives
$$
u_\epsilon(t,x)=\epsilon u(t,(x-x_0)/\epsilon),\quad
 h_\epsilon(t,x)=h(t,(x-x_0)/\epsilon).
$$
On the circle these formulas hold inside the arc and the functions vanish outside their scaled support. Changing variables in the horizontal derivative integral shows exactly
$$
\int (h_\epsilon)_t(h_\epsilon)_x\,dx=\int h_t h_x\,dy
$$
for each $t$, so the horizontal lift of the scaled loop still has exact endpoint $(\mathrm{id},b)$.

For $j=0,1,2$, on either line or circle
$$
\|\partial_x^j u_\epsilon(t)\|_{L^2}
   \le C\epsilon^{3/2-j}\|\partial_x^j u(t)\|_{L^2(\mathbb R)}.
$$
The constant only depends on the Fourier normalization; equality holds for the usual integral normalization. Consequently for $\epsilon\le1$, $\|u_\epsilon\|_{L^2}\le C(t)\epsilon^{3/2}$ and $\|u_\epsilon\|_{H^2}\le C(t)\epsilon^{-1/2}$ with a single bounded integrable $C(t)$ because the fixed starting loop is smooth and compactly supported. The exact Fourier Hölder interpolation inequality
$$
\|v\|_{H^s}\le\|v\|_{L^2}^{1-s/2}\|v\|_{H^2}^{s/2}
 \quad(0\le s\le2)
$$
gives $\|u_\epsilon(t)\|_{H^s}\le C(t)\epsilon^{3/2-s}$. By horizontality its lift has length at most $C_b\epsilon^{3/2-s}\to0$ for any fixed $s<3/2$. Thus every central displacement has zero extension distance to identity in that range.

Now lift any base curve from $\varphi$ to $\psi$ horizontally from $(\varphi,\alpha)$, obtaining some endpoint $(\psi,\gamma)$. Append an arbitrarily short central path with the exact difference $\beta-\gamma$, right-translated to start at that endpoint. Central multiplication commutes with the endpoint, so it ends at $(\psi,\beta)$ and preserves its length. Taking infima and using (2) proves the stronger exact identity for every pair:
$$
d_s^V((\varphi,\alpha),(\psi,\beta))=d_s^D(\varphi,\psi)
       \quad(0\le s<3/2). \tag{4}
$$
This yields center collapse rather than merely the existence of some vanishing-distance pairs.

## A critical transport estimate

The key upper regularity threshold follows by estimating the pullback of a scalar function along an arbitrary short path, not restricting to paths with a uniformly bounded $C^1$ norm. On $S^1$ set
$$
[v]_{1/2}^2=\sum_{k\in\mathbb Z}|k||\widehat v_k|^2,\qquad
 [u]_{3/2}^2=\sum_{k\in\mathbb Z}|k|^3|\widehat u_k|^2.
$$
Write $v_k=\widehat v_k$ and $u_k=\widehat u_k$ for their Fourier coefficients. For a smooth real scalar $v$ and real vector field $u$, suppose $v_t+u v_x=0$. With the above normalized Fourier coefficients,
$$
\begin{aligned}
 \frac{d}{dt}[v]_{1/2}^2
  &=-2\,\operatorname{Re}\left(i\sum_{k,l\in\mathbb Z}
       |k|\,l\,\overline{v_k}u_{k-l}v_l\right)\\
  &=-i\sum_{k,l\in\mathbb Z} (|k|l-|l|k)\overline{v_k}u_{k-l}v_l.
\end{aligned}\tag{5}
$$
For the last equality conjugate the sum and interchange $k,l$, using $u_{-j}=\overline{u_j}$. All terms with $kl\ge0$ vanish, including zero indices. For $k>0,l=-m<0$, the absolute coefficient is $2km$; the opposite case is the complex conjugate in modulus. Therefore
$$
\left|\frac{d}{dt}[v]_{1/2}^2\right|
 \le 4\sum_{k,m\ge1}km\,|u_{k+m}|\,|v_k|\,|v_{-m}|.
$$
Define nonnegative vectors $x_k=\sqrt{k}|v_k|$, $y_m=\sqrt m|v_{-m}|$ and matrix $M_{km}=\sqrt{km}|u_{k+m}|$. Its Hilbert–Schmidt norm satisfies
$$
\begin{aligned}
 \|M\|_{HS}^2&=\sum_{n\ge2}|u_n|^2\sum_{k=1}^{n-1}k(n-k)\\
 &=\frac16\sum_{n\ge2}(n^3-n)|u_n|^2
 \le \frac16 [u]_{3/2}^2.
\end{aligned}\tag{6}
$$
Cauchy–Schwarz gives the bound by $4\|M\|_{HS}\|x\|_2\|y\|_2\le2\|M\|_{HS}[v]_{1/2}^2$. Thus for an absolute constant $C$
$$
\left|\frac{d}{dt}[v]_{1/2}^2\right|\le C[u]_{3/2}[v]_{1/2}^2. \tag{7}
$$
For smooth periodic functions differentiation and symmetrization are justified by absolute summability of their rapidly decaying Fourier coefficients; in particular this is an estimate on arbitrary smooth curves, enough for the path-length metric. There is no assumption of a uniform bound on the derivative of the diffeomorphisms.

For the real line set $[v]_{1/2}^2=\int |\xi||\widehat v(\xi)|^2\,d\xi$ and $[u]_{3/2}^2=\int |\xi|^3|\widehat u(\xi)|^2\,d\xi$, using the unitary Fourier transform. For Schwartz functions (5) holds with the double sum replaced by an integral and the fixed convolution factor $(2\pi)^{-1/2}$. The same-sign terms vanish exactly. The positive-half-line kernel $M(r,m)=\sqrt{rm}|\widehat u(r+m)|$, $r,m>0$, has squared Hilbert–Schmidt norm
$$
\begin{aligned}
 &\int_0^\infty\int_0^\infty rm\,|\widehat u(r+m)|^2\,dr\,dm\\
 &\quad=\int_0^\infty|\widehat u(\nu)|^2\int_0^\nu r(\nu-r)\,dr\,d\nu\\
 &\quad=\frac16\int_0^\infty\nu^3|\widehat u(\nu)|^2\,d\nu .
\end{aligned}
$$
Hence (7) holds there as well with a fixed constant. Compactly supported smooth functions are included; compositions with compactly supported or Schwartz-displacement smooth diffeomorphisms remain in the respective smooth class.

Let $\varphi(t)$ be any smooth base path from identity with Eulerian velocity $u$. For a smooth test function $f$ (periodic or Schwartz as needed) take $v(t)=f\circ\varphi(t)^{-1}$. It solves the scalar transport equation because differentiation of $\varphi(t)\circ\varphi(t)^{-1}=\mathrm{id}$ gives $\partial_t\varphi^{-1}(t,x)=-(\partial_x\varphi^{-1})(t,x)u(t,x)$. Gronwall in (7) implies, writing $U(t)=\int_0^t [u(r)]_{3/2}\,dr$ and increasing $C$ if needed,
$$
[f\circ\varphi(t)^{-1}]_{1/2}\le e^{C U(t)}[f]_{1/2}. \tag{8}
$$
The corresponding *forward* pullback estimate does not require estimating the velocity of the inverse path $\varphi(r)^{-1}$. Fix $t$ and use $\psi(r)=\varphi(t-r)\circ\varphi(t)^{-1}$ on $0\le r\le t$. It starts at identity, ends at $\varphi(t)^{-1}$, and its Eulerian velocity is exactly $-u(t-r)$, by right-translation invariance of the right logarithmic derivative. Apply (8) to $\psi$ at endpoint $t$ to obtain
$$
[f\circ\varphi(t)]_{1/2}\le e^{C U(t)}[f]_{1/2}. \tag{9}
$$
This establishes both estimates without estimating the velocity of an inverse path. The matrix coefficients in (6) occur in Nag's differential of the universal period map [4], §7, Eq. (52), p. 392. Here the cancellation of same-sign modes gives control in terms of integrated path length.

## Genuine separation at and above the critical index

Let $(\varphi(t),\alpha(t))$ be any smooth path from $(\mathrm{id},0)$ of length $L=L_s$ with $s\ge3/2$. Since $\partial_t\varphi'=u_x(\varphi)\varphi'$, the log derivative satisfies
$$
h(0)=0,\qquad h_t=u_x\circ\varphi .
$$
Consequently by (9), for each $t$,
$$
[h_t]_{1/2}\le e^{C U(t)}[u_x]_{1/2}
             =e^{C U(t)}[u]_{3/2}.
$$
The equality of the seminorms follows directly from the Fourier multiplier for differentiation. Both sides are finite for smooth paths, and no constant mode contributes to the pairing below. Because $[u]_{3/2}\le\|u\|_{H^s}\le\sqrt{\|u\|_{H^s}^2+|a|^2}$, we have $U(T)\le L$. Integration in the seminorm gives
$$
\int_0^T [h_t]_{1/2}dt \le Le^{CL},\qquad
 \sup_{0\le t\le T}[h(t)]_{1/2}\le Le^{CL}. \tag{10}
$$
The bilinear pairing $\int h_t h_x\,dx$ obeys by Plancherel/Cauchy–Schwarz
$$
\left|\int h_t h_x\,dx\right|\le C_0 [h_t]_{1/2}[h]_{1/2} . \tag{11}
$$
On the circle $C_0=2\pi$ in the normalization stated above; on the line $C_0=1$ for the unitary Fourier transform. There is no missing constant-mode contribution since the derivative has zero mean. For real-line Schwartz displacement, smooth $h$ and its temporal derivative are Schwartz (derivatives are rapidly decreasing and $\varphi'$ is bounded away from zero), so all calculations and integrals are justified there too. Using the central velocity identity and $\int |a|\le L$ yields for every such path
$$
|\alpha(T)|\le L+C_1 L^2e^{C_2 L}. \tag{12}
$$
One may use $C_1=C_0/2,C_2=2C$ in these normalized estimates; no optimal constants asserted. The estimate is global over paths, not just a local chart estimate. Piecewise smooth paths satisfy the same inequalities by applying (7) on each piece and integrating, so the path distance infimum is covered.

In particular, for $b\ne0$, every curve from $(\mathrm{id},0)$ to $(\mathrm{id},b)$ has length bounded away from zero by (12), since its right side tends to zero as $L\to0$. If two extension points have the same base and different center coordinates, right-translate to the identity and use this observation, since $c(\varphi,\varphi^{-1})=0$. If their base coordinates differ, (2) already separates them for all $s>1/2$, since the inhomogeneous $\|u\|_{H^s}$ controls sup-norm velocity by the one-dimensional Sobolev embedding. Indeed the length in the underlying manifold of the trajectory of any $x$ is at most $\int_0^T\|u\|_\infty\,dt\le C_sL_s$; choose some $x$ with different endpoints (using circle geodesic distance rather than lift difference). This proves genuine separation for every $s\ge3/2$ in all three smooth groups. A vertical straight path has length $|b|$, and (12) also gives the asymptotic $d_s^V((\mathrm{id},0),(\mathrm{id},b))/|b|\to1$ as $b\to0$, for the fixed central coefficient one. To justify this if the infimum is not attained, apply (12) to a sequence of lengths approaching the distance and use continuity. From $d\le|b|$ it follows $|b|\le d+C_1d^2e^{C_2d}$, so $d/|b|\ge (1+C_1|b|e^{C_2|b|})^{-1}$.

## Base-group classification and variants

For the circle, Bauer, Bruveris, Harms and Michor [1] show that the base distance vanishes identically for $0\le s\le1/2$ and is positive for $s>1/2$. Bauer, Harms and Preston [5], Theorem 2 establish the missing real-line critical case $s=1/2$; Jerrard and Maor [6], Theorems 1.4 and 1.5 give the corresponding result for compact-support groups on manifolds of bounded geometry, including the line. Their $W^{s,2}$ and our $H^s$ norms are equivalent, which preserves zero or positive distance. All compactly supported orientation-preserving line diffeomorphisms lie in the identity component by the straight interpolation between id and the map (convex combination of positive derivatives). The same interpolation of increasing circle lifts establishes connectedness for the oriented base, where the lift difference may include a constant rotation. Thus in both cases base distance is zero for every pair in the stated group when $s\le1/2$, not merely for a subgroup.

For the Schwartz-displacement group $D_{\mathcal S}$, the vanishing for $s\le1/2$ follows without using a theorem about noncompactly supported paths. Given $\varphi(x)=x+w(x)$ with $w$ Schwartz, put $\varphi_R(x)=x+\chi(x/R)w(x)$ with a smooth compact cutoff $\chi$ equal to one on [-1,1] and zero outside [-2,2], $0\le\chi\le1$. Since $\varphi'>0$ and tends to 1 at infinity, it has a uniform positive lower bound. For large $R$, $\varphi_R'$ is bounded below by a common positive constant and bounded above: its difference from $\varphi'$ is $-[(1-\chi(x/R))w]'$, uniformly tending to zero. The straight interpolation $\varphi_{R,t}=\varphi_R+t(\varphi-\varphi_R)$ is a Schwartz-displacement diffeomorphism for all $t$ with uniform upper/lower bounds on its first derivative. Its Eulerian velocity is $(w-\chi(\cdot/R)w)\circ\varphi_{R,t}^{-1}$, whose $H^1$ norm is bounded by a fixed constant times $\|(1-\chi(\cdot/R))w\|_{H^1}\to0$, by substitution and one differentiation. Its $H^s$ length tends to zero for $0\le s\le1/2$. Compact-support paths for $\varphi_R$ are also paths in the Schwartz group, so the zero base distance to $\varphi_R$ and the interpolation prove that the zero base distance holds to $\varphi$ itself. For $s>1/2$ the sup-norm embedding argument in §5 proves genuine base distance on the Schwartz group directly.

Combining the three base facts with (4) and (12) proves the classification.

With center circle rather than real line, use the quotient by the discrete subgroup $2\pi\mathbb Z$ of the real center, as in [3], §2.1. The metric descends locally with the same length formula, and any path in that quotient lifts to a real-center path starting at a prescribed lift (the center coordinate is an ordinary circle coordinate). For $s<3/2$ all real center shifts have zero distance, so the proof of (4) still holds. At and above criticality, a pure central element of nonzero angular class has all real representatives of absolute value bounded below by its positive angular distance from zero; (12) excludes arbitrarily short lifts. Genuine positive separation follows as before.

## Related Work

The $L^2$ horizontal-lift formula and arbitrarily short horizontal central paths were established by Bauer, Bruveris, Harms and Michor [3], §§2.3–2.4 and 3.3, Lemma 3.3. The fixed-loop dilation above yields subcritical center collapse directly from their construction. In particular the narrow interval $0<s<1$ in the 2013 survey is covered by this consequence. The critical positive result addresses the broader fractional-order question posed in 2011. The base-group thresholds are the established results of [1], [5] and [6], not new claims about those groups.

The critical order has important antecedents in universal Teichmüller theory. Nag and Verjovsky [7] relate the circle diffeomorphism group and the Weil–Petersson metric; Nag [4], §6, Eq. (49), and §7, Eq. (52) computes the $k^3-k$ weights and the weighted Hankel differential of the universal period map. Nag and Sullivan [8], Theorem 3.1 prove boundedness of the $H^{1/2}$ pullback by quasisymmetric homeomorphisms. Reimann [9] gives quasiconformal-flow estimates; these provide another route to composition control. Shen and Tang [10], Theorems 1.1–1.3, Eq. (1.4), and Proposition 5.1 develop the critical log-derivative and flow regularity theory on the circle and line. The proof here uses the elementary Fourier-energy cancellation to control the central cocycle by the length of arbitrary smooth paths, including at the critical exponent, rather than a new period-map formula or a new regularity theory for the flow.

Bauer, Kolev and Preston [11] prove critical-order geodesic completeness for the base circle group. Grong, Markina and Vasil'ev [12], §4 study left-translated horizontal distributions on the universal covering groups and sub-Riemannian geodesics. Alekseev, Shatashvili and Takhtajan [13], §§2–5 relate the Bott cocycle to restricted symplectic representations, conformal welding and an energy identity. Carpi, Del Vecchio, Iovieno and Tanimoto [14], Propositions 3.3, 3.14 and Corollary 3.6 study projective unitary representations on Sobolev diffeomorphism groups, in higher regularity. These works concern different geometric or representation-theoretic properties, not the distance classification above.

The quantitative central estimate (12), together with subcritical collapse, gives the two distinct thresholds for projection to the base and separation on the extension. No assertion of priority is made for the known horizontal paths, the Hankel coefficients, the pullback representation, or the established base-space results.


Bauer, Bruveris and Michor [15, p. 1] anticipated vanishing distance for $s<1/2$ on the Virasoro groups. Figalli [16, Theorem 0.1] studied regularity of circle flows at order $3/2$. Here we need quantitative control of central displacement along every short path.

## AI Usage

OpenAI Dot developed the proof of the critical central-displacement estimate and the complete distance classification, and examined the original problem and related literature.

## AI Reviewers

An independent OpenAI Dot reviewer checked the source questions, the critical transport estimate, the central displacement bound and the scope of the earlier results.

## References

1. Martin Bauer, Martins Bruveris, Philipp Harms, and Peter W. Michor. *Geodesic distance for right invariant Sobolev metrics of fractional order on the diffeomorphism group*. Annals of Global Analysis and Geometry 44 (2013), 5–21. [doi:10.1007/s10455-012-9353-x](https://doi.org/10.1007/s10455-012-9353-x). [arXiv:1105.0327v2](https://arxiv.org/abs/1105.0327v2).

2. Martin Bauer, Martins Bruveris, and Peter W. Michor. *Overview of the geometries of shape spaces and diffeomorphism groups*. Journal of Mathematical Imaging and Vision 50 (2014), 60–97. [doi:10.1007/s10851-013-0490-z](https://doi.org/10.1007/s10851-013-0490-z). [arXiv:1305.1150v3](https://arxiv.org/abs/1305.1150v3).

3. Martin Bauer, Martins Bruveris, Philipp Harms, and Peter W. Michor. *Vanishing geodesic distance for the Riemannian metric with geodesic equation the KdV-equation*. Annals of Global Analysis and Geometry 41 (2012), 461–472. [doi:10.1007/s10455-011-9294-9](https://doi.org/10.1007/s10455-011-9294-9). [arXiv:1102.0236v3](https://arxiv.org/abs/1102.0236v3).

4. Subhashis Nag. *On the tangent space to the universal Teichmüller space*. Annales Academiae Scientiarum Fennicae, Series A I Mathematica 18 (1993), 377–393. [Article](https://www.acadsci.fi/mathematica/Vol18/nag.pdf).

5. Martin Bauer, Philipp Harms, and Stephen C. Preston. *Vanishing distance phenomena and the geometric approach to SQG*. Archive for Rational Mechanics and Analysis 235 (2020). [doi:10.1007/s00205-019-01449-7](https://doi.org/10.1007/s00205-019-01449-7). [arXiv:1805.04401](https://arxiv.org/abs/1805.04401).

6. Robert L. Jerrard and Cy Maor. *Geodesic distance for right-invariant metrics on diffeomorphism groups: critical Sobolev exponents*. Annals of Global Analysis and Geometry 56 (2019), 351–360. [doi:10.1007/s10455-019-09670-z](https://doi.org/10.1007/s10455-019-09670-z). [arXiv:1901.04121v2](https://arxiv.org/abs/1901.04121v2).

7. Subhashis Nag and Alberto Verjovsky. *$\mathrm{Diff}(S^1)$ and the Teichmüller spaces*. Communications in Mathematical Physics 130 (1990), 123–138. [doi:10.1007/BF02099878](https://doi.org/10.1007/BF02099878).

8. Subhashis Nag and Dennis Sullivan. *Teichmüller theory and the universal period mapping via quantum calculus and the $H^{1/2}$ space on the circle*. Osaka Journal of Mathematics 32 (1995), 1–34. [doi:10.18910/8848](https://doi.org/10.18910/8848). [arXiv:alg-geom/9310005](https://arxiv.org/abs/alg-geom/9310005).

9. Hans M. Reimann. *Ordinary differential equations and quasiconformal mappings*. Inventiones Mathematicae 33 (1976), 247–270. [doi:10.1007/BF01404205](https://doi.org/10.1007/BF01404205).

10. Yuliang Shen and Shuan Tang. *Weil-Petersson Teichmüller space II: Smoothness of flow curves of $H^{3/2}$-vector fields*. Advances in Mathematics 359 (2020), 106891. [doi:10.1016/j.aim.2019.106891](https://doi.org/10.1016/j.aim.2019.106891). [arXiv:1801.10361v3](https://arxiv.org/abs/1801.10361v3).

11. Martin Bauer, Boris Kolev, and Stephen C. Preston. *Geodesic completeness of the $H^{3/2}$ metric on $\mathrm{Diff}(S^1)$*. Monatshefte für Mathematik 193 (2020), 233–245. [doi:10.1007/s00605-020-01405-8](https://doi.org/10.1007/s00605-020-01405-8). [arXiv:1904.12523](https://arxiv.org/abs/1904.12523).

12. Erlend Grong, Irina Markina, and Alexander Vasil'ev. *Sub-Riemannian structures corresponding to Kählerian metrics on the universal Teichmüller space and curve*. Preprint (2012). [arXiv:1202.6135](https://arxiv.org/abs/1202.6135).

13. Anton Alekseev, Samson Shatashvili, and Leon Takhtajan. *Berezin quantization, conformal welding and the Bott–Virasoro group*. Annales Henri Poincaré 25 (2024), 35–64. [doi:10.1007/s00023-023-01324-y](https://doi.org/10.1007/s00023-023-01324-y). [arXiv:2212.04822](https://arxiv.org/abs/2212.04822).

14. Sebastiano Carpi, Simone Del Vecchio, Stefano Iovieno, and Yoh Tanimoto. *Positive energy representations of Sobolev diffeomorphism groups of the circle*. Analysis and Mathematical Physics 11 (2021), article 12. [doi:10.1007/s13324-020-00429-5](https://doi.org/10.1007/s13324-020-00429-5). [arXiv:1808.02384](https://arxiv.org/abs/1808.02384).

15. Martin Bauer, Martins Bruveris and Peter W. Michor. [Geodesic distance for right invariant Sobolev metrics of fractional order on the diffeomorphism group. II](https://arxiv.org/abs/1211.7254v1), 2012.

16. Alessio Figalli. [On flows of H³ᐟ²-vector fields on the circle](https://doi.org/10.1007/s00208-009-0426-5). Mathematische Annalen 347 (2010), 43–57.
