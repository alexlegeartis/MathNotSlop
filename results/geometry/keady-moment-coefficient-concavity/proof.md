# Proof

Set \(r=n+\alpha\), \(m=\overline h>0\), \(h=h_{K-s(K)}\). The centered support is orthogonal to all degree-one spherical harmonics. Large parallel-body radial function \(R_t(u)=\min_{u\cdot v>0}(t+h(v))/(u\cdot v)\) has a minimizer at spherical angle \(O(1/t)\), because comparison to \(v=u\) gives \((t+h(u))(1-\cos\theta)\le M\theta\). At each differentiability point, its tangent-chart minimization is \(t+h(u)+\min_z[\langle\nabla_Sh,z\rangle+t|z|^2/2]+o(1/t)\), with uniform bound on the rescaled residual. It follows that \(R_t=t+h-|\nabla_Sh|^2/(2t)+o(1/t)\) almost everywhere and the polar integration/Taylor expansion gives \(Z_\alpha=\frac12\int((r-1)h^2-|\nabla_Sh|^2)\).

For \(h=m+f\) with \(f\) orthogonal to constants and first harmonics, let \(Q_\alpha(f)=\int(|\nabla_Sf|^2-(r-1)f^2)\). The exact interpolation deficit of \(Z_\alpha/m\) is
\[
 \frac{t(1-t)m_0m_1}{2m_t}
 Q_\alpha(f_0/m_0-f_1/m_1).
\]
The bottom allowed eigenvalue is \(2n\), so positivity holds precisely if \(\alpha\le n+1\). Below threshold equality forces the normalized supports equal; at threshold their difference may be degree two. Above threshold a small degree-two perturbation of a ball preserves positive curvature but makes the deficit negative. In dimension two with \(\alpha=2\) the denominator \(m\) differs from Keady's perimeter \(L\) by \(2\pi\).
