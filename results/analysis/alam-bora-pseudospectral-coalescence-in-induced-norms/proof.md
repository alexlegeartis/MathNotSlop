# Pseudospectral coalescence need not imply eigenvalue coalescence in an induced norm

Bora–Alam (2002), with two numbered statements in Alam–Bora (2005), conjectured that the first merger of pseudospectral components exactly determines actual eigenvalue coalescence and eigendecomposition stability, for arbitrary induced operator norms. Both statements fail for the complex induced infinity norm, and by transpose the induced 1-norm.



For the complex induced $\ell^\infty$ operator norm there is a $2\times2$ matrix with distinct eigenvalues whose closed pseudospectral components first coalesce at radius $1$, but whose distance from matrices with a repeated eigenvalue is strictly greater than $1$. Its individual spectral projections remain continuous on some closed perturbation ball of radius greater than $1$. The same holds for the induced $\ell^1$ norm.

**Proof.**
Take $A=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$, with eigenvalues $\pm\sqrt2$. For the induced $\ell^\infty$ norm the least perturbation making $z$ an eigenvalue is
$
 f(z)=\|(A-zI)^{-1}\|_\infty^{-1}
 =\frac{|2-z^2|}{1+\max\{|z-1|,|z+1|\}},
$
with value zero at the original eigenvalues. The minimum-gain identity is standard: choose a minimizing unit vector $x$ for $\|(A-zI)x\|_\infty$ and a coordinate $j$ with $|x_j|=1$; the rank-one perturbation $-(A-zI)xe_j^T/x_j$ attains the minimum. The formula follows from $A^2=2I$.

On the imaginary axis put $t=\sqrt{1+y^2}\ge1$. Then
$
 f(iy)=\frac{1+t^2}{1+t}\ge1,
$
with equality only at $y=0$. On the real interval $[-\sqrt2,\sqrt2]$, $f(x)=(2-x^2)/(2+|x|)\le1$. Thus the two eigenvalues cannot be joined in the closed $\varepsilon$-pseudospectrum for $\varepsilon<1$, and the connecting interval is contained in the closed $1$-pseudospectrum. The geometric separation is exactly $1$.

Suppose $\|E\|_\infty\le1$ and $A+E$ has a repeated eigenvalue $\mu$. For every $t<1$ the eigenvalues of $A+tE$ lie in opposite open half-planes, since the imaginary axis is disjoint from its possible spectrum. By continuity, their common limit $\mu$ must be imaginary. Hence $f(\mu)\le1$ implies $\mu=0$.

Choose $x\ne0$ with $(A+E)x=0$ and $\|x\|_\infty=1$. Then $y=Ax$ satisfies $\|y\|_\infty\le1$ and $x=Ay/2$. If $|x_1|=1$, the triangle inequality is equality in $|y_1+y_2|\le2$, so $y_1=y_2=u$, $|u|=1$, and $x=ue_1$. If $|x_2|=1$, similarly $y_1=-y_2=u$ and $x=ue_2$. In the first case $Ee_1=-Ae_1$ uses the entire row-norm budget, forcing the second column of $E$ to vanish; in the second case the first column vanishes. The only resulting possibilities for $A+E$ are
$
 \begin{pmatrix}0&1\\0&-1\end{pmatrix},\qquad
 \begin{pmatrix}1&0\\1&0\end{pmatrix}.
$
Both have zero as a simple eigenvalue. This contradicts repetition.

The repeated-eigenvalue locus is closed by the discriminant polynomial, so its distance $d_\infty$ from $A$ is attained and is strictly greater than $1$. For example, putting $r=4-2\sqrt2$, the perturbation $\left(\begin{smallmatrix}-r&0\\-r&0\end{smallmatrix}\right)$ has norm $r$ and yields discriminant $r^2-8r+8=0$. Thus $1<d_\infty\le4-2\sqrt2$.

On the convex open ball of radius $d_\infty$, the discriminant is nonvanishing and has a continuous square root with sign fixed at $A$. The labeled eigenvalues $\lambda_+,\lambda_-$ are continuous, as are the spectral projections
$
 P_\pm(B)=\frac{B-\lambda_\mp(B)I}{\lambda_\pm(B)-\lambda_\mp(B)}.
$
Choose $1<\varepsilon<d_\infty$. These projections are continuous throughout the closed $\varepsilon$-ball, even though its radius exceeds geometric separation. This refutes both printed 2005 conjectures in the induced $\ell^\infty$ norm. Transposition preserves the spectra and sends induced $\ell^\infty$ perturbation balls to induced $\ell^1$ balls, giving the second norm as well.



The spectral-norm and Frobenius-norm equalities already proved in earlier work are unaffected. See [the 2002 programme](https://www.maths.manchester.ac.uk/~higham/conferences/householder/Peebles_programme.pdf#page=26), [the 2005 article](https://doi.org/10.1016/j.laa.2004.10.013) and [the 2011 theorem](https://doi.org/10.1016/j.laa.2010.09.022).

AI Usage: OpenAI Dot developed and checked the proof. AI Reviewers: a separate OpenAI Dot review checked the primary source and mathematical argument.
