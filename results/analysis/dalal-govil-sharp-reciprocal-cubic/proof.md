# Proof

Set \(h_*=(\sqrt{33}-5)/2\). The sharp constant is \(\sqrt{(59+11\sqrt{33})/24}\), attained exactly by scalar multiples and coefficient conjugates of \(1+z^3+(-h_*+2i\sqrt{h_*})(z+z^2)\).

Write \(P=a(1+z^3)+b(z+z^2)\), and let \(G\) be the real Gram matrix of \(a,b\). With \(t=\cos^2(\theta/2)\), \(v(t)=2\sqrt t(4t-3,1)^T\), its squared norm is \(N(G)=\max_{[0,1]}v(t)^TGv(t)\). For fixed \(|z|=1\), let \(B\) be the real Gram matrix of \(\ell=(3z^2,1+2z)\). Maximizing over the two coefficient orientations gives squared derivative
\[
F_z(G)=\operatorname{tr}(BG)+2|\operatorname{Im}(\ell_1\bar\ell_2)|\sqrt{\det G}.
\]
Compactness gives an optimizer with \(N(G)=1\). If \(G\) has rank one, the real self-inverse polynomial Bernstein bound gives ratio at most \(3/2\); if the derivative coefficients align in complex phase, reduction to real coefficients by taking real parts after rotating similarly gives at most \(3/2\). The witness below exceeds this value.

At an optimizer both \(G,B\) are positive definite. If there is a unique norm contact \(t_0\), take \(H=ww^T\ne0\) perpendicular to \(v(t_0)\). Compactness implies the perturbed maximizing \(t_\varepsilon\to t_0\); hence \(0\le N(G+\varepsilon H)-1\le\varepsilon v(t_\varepsilon)^THv(t_\varepsilon)=o(\varepsilon)\). But the derivative objective gains at least \(\varepsilon\operatorname{tr}(BH)>0\) since the determinant is nondecreasing. Rescaling improves the ratio. Thus there are two contacts.

Normalize \(a=1\), \(b=u+iv\), \(v>0\) by conjugation. The polynomial \(q(t)=t[(4t+u-3)^2+v^2]\) has positive leading coefficient 16, \(q(0)=0\), and at most one interior maximum. Two contacts force an interior \(r\) and endpoint 1. Thus \(q(t)=16r^2+16(t-1)(t-r)^2\); compare coefficients to get \(u=1-4r\), \(v^2=16r-4\). Equivalently \(b=-s^2+2is\) with \(0<s<\sqrt3\), and \(\|P\|=2(1+s^2)\). The same factorization establishes this norm throughout the closed interval.

For \(c=\cos\theta,d=\sin\theta\), the derivative squared is
\[
-12c^2s^2+24cds+4cs^4+4cs^2+24ds+5s^4+26s^2+9.
\]
Choose \(d\ge0\), and exclude \(\theta=\pi\) where coefficients align. Substitute \(y=\tan(\theta/2)\), \(h=sy\), \(T=(1+s^2)(1+y^2)\ge(1+h)^2\) to obtain the squared ratio
\[
9/4+2h(12+6h-hT)/T^2.
\]
Whenever the bonus is positive it strictly decreases with \(T\). Replacing \(T\) by \((1+h)^2\) bounds the ratio by
\[
R(h)=\frac{(h+3)^2(h^2+14h+1)}{4(1+h)^4},\quad
R'(h)=-4(h+3)(h^2+5h-2)/(1+h)^5 .
\]
Its unique maximum on \(h\ge0\) is at \(h=h_*\in(0,3)\), where \(s=y=\sqrt{h_*}\) is feasible and all comparisons are equalities. Evaluation gives the stated radical and strictness gives the extremizer classification.

For the original question, precise scope and historical sources, see the [PDF](note.pdf). This fixed-degree result does not settle the broader all-degree question.
