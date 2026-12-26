# Proof

Set \(m\ge2\), \(n=2m-1\). Use
\[
H_{ij}=4^{i-j}/2-1,\qquad
X_{ij}=\begin{cases}1/(i-j)&i\ne j,\\0&i=j.\end{cases}
\]
The rank of \(H\) is exactly two and every entry has modulus at least \(1/2\). The spectral norm of \(X\) is at most \(\pi\), since it is a finite compression of the Fourier multiplication operator with multiplier \(i(\pi-\theta)\) on \(0<\theta<2\pi\).

Let \(T_{ij}=X_{ij}/H_{ij}\). Its entries are nonnegative, with \(T_{ij}\ge1/(j-i)\) for \(i<j\). Testing with the normalized all-ones vector shows
\[
\|T\|_2 \ge m^{-1}\sum_{d=1}^{m-1}(m-d)/d=L_m\sim\log m.
\]
The contraction \(S=T/\|T\|_2\) has at least one singular value equal to one. In an SVD \(S=U\operatorname{diag}(1,s_2,\ldots,s_m)V^\top\), complete the last \(m-1\) singular-value entries by independent planar rotations on the pairs of coordinates \(i,m+i-1\). Leave the first coordinate fixed. Left/right multiplication by \(U,V^\top\) on the first \(m\) coordinates gives a real orthogonal matrix \(W\) of order \(n\), with top-left block \(S\).

Define \(G=uv^\top-xy^\top\) by setting \(u_i=4^i,v_i=4^{-i}/2,x_i=y_i=1\) for \(i\le m\), and \(u_i=v_i=0,\ x_i=y_i=1/m\) otherwise. Its top-left block is \(H\), its rank is exactly two, and every entry is nonzero. Its two off-diagonal blocks equal \(-1/m\) entrywise and its lower-right block equals \(-1/m^2\).

Every permutation selects some entry of \(H\), since \(m>n-m\); hence \(M(G)=\min_P\|P\circ G\|_2\ge1/2\). Meanwhile
\[
\|W\circ G\|_2 \le \pi/L_m+2/m+1/m^2=\eta_m,
\]
by the block decomposition: the top-left block is \(X/\|T\|_2\) and each other block is a scalar multiple of a compression of \(W\). Orthogonality implies \(\|W^{-1}\|_2=1\) and \(W^{-1}\circ G^\top=(W\circ G)^\top\). The three infima in the source are therefore at most \(\eta_m,\eta_m,\eta_m^2\), respectively. Since \(\eta_m=O(1/\log n)\), no dimension-independent constants work in the three proposed reverse inequalities for the spectral norm under the sole hypothesis \(\operatorname{rank}(G)=2\).

The longer [LaTeX proof](note.tex) gives precise definitions, historical scope, and references. The 2001 bounded-rank question and its explicit 2026 reprise are grouped; no additional result is claimed for more structured perturbation matrices.
