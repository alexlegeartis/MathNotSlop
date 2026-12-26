# Proof summary

Let $A_n\to A$ in norm and suppose their generalized Drazin inverses exist. Let $M_n,N_n$ denote the range and kernel of the core, and similarly $M,N$ for $A$. With $\delta$ the directed subspace gap, inverse convergence is equivalent to either $\delta(M_n,M)\to0$ or $\delta(N,N_n)\to0$, and also to their minimum tending to zero.

For $A^D\neq0$, put $c=\|A^D\|^{-1}$. On $M$, $\|Ay\|\ge c\|y\|$. Approximation of unit vectors in $M_n$ by vectors in $M$ gives $\|A_ny_n\|\ge c-\|A_n-A\|-(c+\|A\|)\delta(M_n,M)$. When this is at least $c/2$, the invertible restriction has inverse norm at most $2/c$, so all nonzero spectral values avoid the disc of radius $c/2$. The alternative kernel gap gives the identical estimate by applying this argument to the adjoints, using the Hahn–Banach identity $\delta(U,V)=\delta(V^\perp,U^\perp)$ and the adjoint invertible subspace $N^\perp$. If $A^D=0$, a directed gap less than one already forces $A_n^D=0$.

For $A^D\ne0$, the common circle of radius $c/4$ provides the functional calculus formula $A_n^D=-(2\pi i)^{-1}\oint z^{-1}(zI-A_n)^{-1}dz$. It follows by Cauchy's formula on the invertible subspace and the residue-free Laurent expansion on the quasinilpotent subspace. The uniform resolvent identity gives $\|A_n^D-A^D\|\le2L^2\|A_n-A\|$, where $L$ is the maximum resolvent norm of $A$ on the circle. Conversely inverse convergence implies norm convergence of spectral idempotents, which bounds both directed gaps. Opposite orientations fail for $A=\operatorname{diag}(1,0)$ and $A_n=\operatorname{diag}(1,1/n)$.

The full proof and historical scope appear in note.tex.
