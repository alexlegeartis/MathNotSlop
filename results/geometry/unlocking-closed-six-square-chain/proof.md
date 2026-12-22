# Original question

> “examples of open and closed chains of self-touching squares (some of which are attached at adjacent corners) that we conjecture to be locked (Figure 24)” *The closed example from the conjecture in (Connelly et al. 2010, sec. 7, Fig. 24).*

The underlying closed core is unfolded by convexifying its hinge polygon, as described in (Connelly et al. 2010, sec. 2.1). This answers the closed example, not the separate open example in Figure 24(a).

# An explicit deformation

In the complex plane take the consecutive hinges of Figure 24(b) to be $0,1+i,1,2,2-i,1-i$, in order. With the illustrative gaps removed, the unit squares in that order are $$\begin{gathered}
 [0,1]\times[0,1],\quad [1,2]\times[0,1],\quad [1,2]\times[-1,0],\\
 [2,3]\times[-1,0],\quad [1,2]\times[-2,-1],\quad [0,1]\times[-1,0].
\end{gathered}$$ The first and last hinge chords are diagonals; the other four are sides.

For $0\le t\le5/12$ put $e(t)=(1-t^2+2it)/(1+t^2)$, $U=e(t)$, $V=\overline U$, and $W=Ve(t^3)$. Fix $P_0=0,P_1=1+i$ and set $$P_2=P_1-iU,\qquad P_3=P_2+V,\qquad p=P_4=P_3-iW.$$ Writing $L=|p|^2$, choose the circle intersection $$P_5=q=\frac{(L+1)p-\sqrt{8L-(L+1)^2}\,ip}{2L},
 \qquad T=p-q,\qquad S=(1+i)q/2.$$ The certificate below proves the radicand positive throughout, which also gives $L>0$. Since $p$ and $ip$ are orthogonal, $|q|^2=2$ and $p\cdot q=(L+1)/2$; hence $|T|=|S|=1$. At $t=0$ the formula yields $p=2-i,q=1-i$.

Write $[B;X,Y]$ for the square with vertices $B,B+X,B+X+Y,B+Y$. The moving squares $Q_0,\dots,Q_5$ are $$[0;1,i],\quad [P_1;U,-iU],\quad [P_2;V,-iV],\quad
 [P_3;W,-iW],\quad [P_4;-T,-iT],\quad [0;S,-iS].$$ Each pair of successive hinges is a pair of vertices of its square; for the last one, $S-iS=q$. Thus the formulas give a continuous motion with the prescribed hinges and rigid squares.

# Exact separation and the endpoint

Write $X_j,Y_j$ for the two side vectors in the displayed formula for $Q_j$, and $x,y$ for the coordinate axes. The table gives a separating direction for each pair: its projection on the first square is at most its projection on the second. $$\begin{array}{c|cc|cc|c}
01&x&02&X_2&03&x\\
04&-y&05&-y&12&-y\\
13&-y&14&-y&15&-x\\
23&X_2&24&Y_4&25&-x\\
34&-x&35&-x&45&y
\end{array}$$ For $t>0$ all corner comparisons are strict for nonhinged pairs. For each hinged pair at least one of the squares has every vertex other than the hinge strictly separated from the separating line through the hinge. Thus the closed squares meet only at prescribed hinges for $t>0$.

Here are the details of the exact check, implemented in the accompanying `verify.js`. Put $D_0=(1+t^2)(1+t^6)$, $p_N=D_0p$, $N=|p_N|^2$, and $E=8ND_0^2-(N+D_0^2)^2$. Multiplying the coordinates by $4ND_0>0$ writes them in the form $u+v\sqrt E$ for integer polynomials $u,v$. The corner-difference dot products have the same form after scaling by $(4ND_0)^2$. With $E>0$ their signs reduce to signs of $u,v,u^2-v^2E$; for example if $v>0$ and $u<0$, strict positivity is equivalent to $u^2-v^2E<0$.

For an integer polynomial $F(t)=\sum_{j=0}^d f_jt^j$, substitute $t=5s/12$, $0\le s\le1$. Its $i$th Bernstein coefficient times $12^d d!$ is $$\sum_{j=0}^i f_j\,5^j12^{d-j}\binom ij j!(d-j)! .$$ Integer de Casteljau subdivision checks signs on the three intervals with endpoints $0,5/48,5/24,5/12$. Every Bernstein basis function is positive in the interior, so nonnegative coefficients with at least one positive coefficient certify a strictly positive sign there. The last coefficient checks each positive right endpoint. The checker certifies $E>0$, the fifteen pairwise separation statements and the six strictly clockwise turns of the hinge polygon at $t=5/12$.

The endpoint hinge polygon is simple, since its six sides lie in squares that meet only at successive hinges. The strict clockwise turns therefore make it strictly convex. The path from $t=0$ unlocks the closed example in Figure 24(b); every sufficiently early positive point of this particular path also has a convexifying continuation with no extra contacts. This is not a classification of all square chains or even all configurations of this linkage.

# Related Work

Connelly et al. (Connelly et al. 2010) prove unfoldability for slender adornments. This motion directly handles their named closed configuration with adjacent hinges; it does not resolve the general square-chain problem.

# AI Usage

OpenAI Dot reconstructed the six-square chain, designed the continuous deformation, and implemented a BigInt Bernstein checker for all collision inequalities and the convex endpoint.

# AI Reviewers

An independent OpenAI reviewer checked the original figure and folding conventions, the geometry of the deformation, and replayed the exact polynomial certificate.





Connelly, Robert, Erik D. Demaine, Martin L. Demaine, Sándor P. Fekete, Stefan Langerman, Joseph S. B. Mitchell, Ares Ribó, and Günter Rote. 2010. “Locked and Unlocked Chains of Planar Shapes.” *Discrete & Computational Geometry* 44: 439–62. <https://doi.org/10.1007/s00454-010-9262-3>.




