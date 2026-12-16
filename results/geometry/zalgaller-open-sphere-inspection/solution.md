# A shorter open inspection curve for the sphere (1992)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

Zalgaller [asked for the shortest open curve](https://www.mathnet.ru/eng/znsl1034) outside the open unit ball from which every point of the sphere is visible. The question and the numerical trajectory are attributed to his 1992 manuscript by [Finch, §8.11](https://lib.ysu.am/disciplines_bk/8d6a1692e567ede24330d574ac30044b.pdf#page=535); we use the geometry of the published 2003 version. Zalgaller proposed a symmetric curve with two visibility caps that touch at their boundaries. We show that allowing the caps to overlap shortens his curve.

**Theorem.** There is an open inspection curve of length less than \(9.57635\). Moreover, Zalgaller's proposed curve has a strict length-decreasing perturbation through open inspection curves.

We do not determine the optimal length. The [companion lower bound](lower.pdf) is 8.4. The length \(4\pi\) for [closed inspection curves](https://ghomi.math.gatech.edu/Papers/sphere.pdf) pertains to a different problem.

## 1. A coverage condition

Let \(a\ge1\), \(b>1\), \(R=\sqrt{a^2+b^2}\), \(m=\sqrt{R^2-1}\), and \(E_\pm=(a,0,\pm b)\). A point \(P\) outside the open ball sees the unit vector \(n\) precisely when \(P\cdot n\ge1\). Write
\[
 u=E_-/R,\qquad e_0=(b,0,a)/R,\qquad e_1=(0,1,0),\qquad
 e(\psi)=e_0\cos\psi+e_1\sin\psi.
\]
The cap boundary of \(E_-\) is \(n(\psi)=(u+m e(\psi))/R\). The ray from \(E_-\) toward \(n(\psi)\) has unit direction \(d(\psi)=(-mu+e(\psi))/R\). Put
\[
 \psi_m=\arccos\frac{b}{am},\qquad
 \phi_m=\psi_m/R,\qquad q=\pi/R,\qquad
 D(\phi)=bm+a\cos(R\phi),\qquad \lambda(\phi)=\frac{bR^2}{D(\phi)}.
\]
For the parameters below \(D>0\). The angular range \(\psi_m\le\psi\le\pi\) traces the part of the cap boundary with \(n_y\ge0,n_z\le0\); on its ray the point at radius \(\lambda(\psi/R)\) has \(z=0\).

Suppose a half-curve from \(E_+\) contains a point \(P=E_-+\ell d(\psi)\), with \(\ell\ge\lambda(\psi/R)\), for every \(\psi\) in that range. Together with the endpoint caps, which will both be included in the completed curve, it sees all sphere points with \(y\ge0\). Indeed, fix a longitude \(\theta\in[0,\pi]\), so its points have coordinates
\[
 n(z)=(\sqrt{1-z^2}\cos\theta,\sqrt{1-z^2}\sin\theta,z).
\]
The caps cover the points with \(a\cos\theta\sqrt{1-z^2}+b|z|\ge1\). If \(a\cos\theta\ge1\), this is the whole longitude by concavity on each half. Otherwise their uncovered part is \(|z|<z_*\) for some \(z_*\in(0,1)\): for \(\cos\theta\ge0\) use concavity and \(b>1\), and for \(\cos\theta<0\) use monotonicity on \(z\ge0\). Now \(n(-z_*)=n(\psi)\) for an allowed \(\psi\). The chosen \(P\) satisfies \(P\cdot n(-z_*)=1\) and \(P_z\ge0\); it therefore sees both \(n(-z_*)\) and \(n(z_*)\). Its horizontal coefficient in this longitude is positive, since \(P\cdot n(-z_*)=1\). Thus \(P\cdot n(z)\) is concave on \([-z_*,z_*]\) and is at least one throughout. A half-turn about the \(x\)-axis gives coverage for \(y\le0\).

## 2. Constructing the curve

Develop the cone rays into the plane by \((\phi,\ell)=(\psi/R,\ell)\). This preserves length because \(d\) is unit, \(d\cdot d'=0\), and \(|d'|=1/R\), where the derivative is in \(\psi\). The common tangent plane at \(n(\psi_m)\) contains \(E_\pm\). In that plane the components of \(E_+-E_-\) along \(d(\psi_m)\) and \(-e_0\sin\psi_m+e_1\cos\psi_m\) are \(2b^2/m\) and \(-2ab\sin\psi_m/R\). Its development, attached along the ray at \(\phi_m\), places \(E_+\) at polar coordinates
\[
 (2b,\alpha), \qquad \alpha=\phi_m-\arctan(\tan\psi_m/R).
\]
Choose \(p\) with \(\alpha\le\phi_m<p<q\) and \(p-\alpha<\pi\). Join \((2b,\alpha)\) to \((\lambda(p),p)\) by a straight segment in the developed plane. Map the part before the ray at \(\phi_m\) into the common tangent plane, and the part after it onto the cone. Then follow \((\lambda(\phi),\phi)\) from \(p\) to \(q\) on the cone. The terminal point is on the \(x\)-axis. Concatenating the half-curve with its rotated reverse is continuous and gives endpoints \(E_+\) and \(E_-\). Every point lies in a tangent plane or on a tangent ray, so the curve is outside the open ball.

The radius of the developed chord at angle \(\phi\) is \(\lambda(p)/H(\phi)\), where
\[
 H(\phi)=\cos(p-\phi)+T\sin(p-\phi),\qquad
 T=\frac{\lambda(p)/(2b)-\cos(p-\alpha)}{\sin(p-\alpha)}.
\]
Here \(H>0\) by sine interpolation between its positive endpoint values on an angular interval of width less than \(\pi\). Define \(G(\phi)=D(\phi)-D(p)H(\phi)\). We have \(G(p)=0\) and
\[
 G''+G=bm-am^2\cos(R\phi)\ge0\quad(\phi_m\le\phi\le p).
\]
The inequality follows from the definition of \(\psi_m\). If \(G'(p)\le0\), solving backward from \(p\) gives
\[
 G(\phi)=-G'(p)\sin(p-\phi)+\int_\phi^p\sin(s-\phi)(G''(s)+G(s))\,ds\ge0 .
\]
This is exactly the radius requirement in Section 1. The equator arc has the required radius by construction.

For \(a=201/200,\ b=219/100,\ p=54313/50000\), the companion interval calculation verifies the angular inequalities and \(G'(p)<0\). It bounds the length of the completed curve between \(9.57630803\) and \(9.57633680\). To verify the bound, write
\[
 \ell(\psi)=\frac{bR^2}{bm+a\cos\psi},\qquad
 k(\psi)=\frac{aR\sin\psi}{bm+a\cos\psi}.
\]
The arc speed in \(\psi\) is \((\ell/R)\sqrt{1+k^2}\). The code verifies that \(\ell\) increases while \(k\ge0\) decreases on \([Rp,\pi]\); for the latter it checks \(bm\cos(Rp)+a<0\). Thus opposite endpoint factors give lower and upper integral sums on 4096 panels, all rounded outward. This calculation bounds length, not visibility; coverage was proved above.

## 3. First variation at the touching caps

When \(a=1\), \(\alpha=\phi_m=0\) and \(m=b\). The construction with a tangent switch is the touching-cap curve in [Zalgaller, §§2.8–2.13](https://people.math.harvard.edu/~knill/various/wallstreet/04.pdf): his parameters satisfy \(r=u,\ b=\tan r,\ R=\sec r\). The radius of the developed equator is \(\tan r+\tan z=b(1+b^2)/(b^2+\cos\psi)\), using his cone deviation \(z\). The switch equation \(G'(p)=0\), in \(\psi=Rp\), is
\[
 F(a,b,\psi)=R^2/2-D(\psi/R)\cos(\psi/R-\alpha)
                  -aR\sin\psi\sin(\psi/R-\alpha)=0 .
\]
At \(a=1\),
\[
 \partial_\psi F=b^2(1-\cos\psi)\sin(\psi/R)/R>0\quad(0<\psi<\pi).
\]
The interval calculation brackets its zero \(\psi_*\) between \(2.60\) and \(2.64\) uniformly for \(2.18\le b\le2.20\), which includes Zalgaller's \(b\). Also \(\alpha=O((a-1)^{3/2})\) as \(a\downarrow1\), by Taylor expansion of the arctangent and tangent. It has a \(C^1\) extension by zero to \(a<1\), so the implicit function theorem supplies a differentiable tangent switch for small \(a-1\ge0\). At the switch the chord and the equator arc have the same tangent with the same forward orientation, as the angular component of the forward chord at the switch is \(2b\sin(\psi_*/R)>0\) at \(a=1\). Hence changing the switch has no first-order effect on the total length.

For completeness, at \(a=1\) put \(D=b^2+\cos\psi\), \(\ell=bR^2/D\), \(h=(1+\cos\psi)/D\), \(W=2/R^2-h\), \(v=\ell/R\), \(e=\ell\sin\psi/D\), and \(\phi=\psi/R\). The derivatives in \(a\) are \(\ell_a=\ell W\), \(v_a=v(W-1/R^2)\), \(e_a=e(1+W-h)\). If \(s\) is the chord length, the derivative of the half-length, with \(\psi_*\) held fixed, is
\[
 \left.\frac{(\ell-2b\cos\phi)\ell W-2b\ell\sin\phi\,\psi/R^3}{s}\right|_{\psi_*}
 +\int_{\psi_*}^{\pi}
   \frac{e^2(1+W-h)+v^2(W-1/R^2)}{\sqrt{e^2+v^2}}\,d\psi.
\]
The companion calculation bounds twice this expression strictly below \(-1/5\) for \(b\in[2.18,2.20]\). Thus Zalgaller's curve can be strictly shortened, independently of any rounding in his reported length.

[Illustration: the inspection curve and its planar development (PDF).](inspection.pdf) The chord is orange and the equator portion is blue.

## References and verification

- V. A. Zalgaller, [*Shortest inspection curves for a sphere*](https://www.mathnet.ru/eng/znsl1034), Zap. Nauchn. Sem. POMI **299** (2003), 87–108. English translation, J. Math. Sci. **131** (2005), 5307–5321.
- M. Ghomi, [*The length, width, and inradius of space curves*](https://ghomi.math.gatech.edu/Papers/inradius.pdf), Geom. Dedicata **196** (2018), 123–143, Theorem 1.2, for a general lower bound.
- M. Ghomi and J. Wenk, [*Shortest closed curve to inspect a sphere*](https://ghomi.math.gatech.edu/Papers/sphere.pdf), J. Reine Angew. Math. **781** (2021), 57–84.
- Run \(\texttt{node verify.js}\) for the two interval certificates. All enclosures use integer arithmetic on a grid of denominator \(10^{42}\). The trigonometric evaluations use alternating Taylor bounds; \(\pi\) is enclosed by Machin's formula.
