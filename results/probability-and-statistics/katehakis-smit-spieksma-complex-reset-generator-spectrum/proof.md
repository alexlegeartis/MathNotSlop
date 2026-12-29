# Nonreal spectra of finite Markov generators with returns to zero (2015)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

We give an exact three-state counterexample to the eigenvector sign conjecture of Katehakis, Smit and Spieksma (2015). The counterexample has strictly positive rates at every allowed off-diagonal position and two nonreal eigenvalues. More generally, in dimension $m$ the maximum possible number of nonreal eigenvalues in their class is $m-1$ for odd $m$ and $m-2$ for even $m$.

## The conjecture
Katehakis, Smit and Spieksma [2015, pp. 2–3, 21](https://arxiv.org/pdf/1510.05859v1#page=21) study finite and countable matrices arising from Markov processes. In Section~3 they consider the finite matrix $B$ indexed by $0,\ldots,m-1$. At state $i\ge1$ the rates of transition to $i-1$, $i+1$, and $0$ are respectively $d_i,u_i,z_i$; at the upper boundary $u_{m-1}=0$. At state $0$ there is a rate $u_0$ to state $1$, and a killing rate $d_0>0$. The diagonal equals minus the sum of rates; at state $1$ the two transitions to zero contribute to the same entry. Thus all row sums except the first are zero, and the first is $-d_0$.

Write $B=W+v e_0^{\mathsf T}$, where $v=(0,z_1,\ldots,z_{m-1})^{\mathsf T}$ and $e_0$ is the first coordinate vector. Removing this return column leaves the diagonal of $W$ unchanged. The spectral analysis assumes positive products of neighboring off-diagonal entries. Then $W$ is diagonally similar to a symmetric tridiagonal matrix and has distinct real eigenvalues. In the normalization of equation (30) of [2015, p. 17](https://arxiv.org/pdf/1510.05859v1#page=17), expand $v$ in the eigenbasis of $W$, discarding any zero summands and absorbing the coefficients into the eigenvectors themselves. Call the resulting summands $c_1,\ldots,c_M$, ordered by strictly increasing eigenvalue.

The authors conjecture that there is an index $I$ such that $c_j(0)<0$ for $j\le I$ and $c_j(0)>0$ for $j>I$. Both groups may be empty individually. Proposition~15 in the 2015 preprint contains a duplicated negative inequality; its proof identifies the intended signs. The revised article [2025, Section 3.3, after Proposition 14](https://doi.org/10.1007/s10479-019-03460-3) repeats this condition, which implies that the spectrum of $B$ is real.

> We conjecture that the sequence $c_i(0)$ satisfies the condition, given in Proposition 15…

## A three-state counterexample
Consider
$$
B=\begin{pmatrix}-4&2&0\\2&-4&2\\3&1&-4\end{pmatrix}.
$$
It corresponds to rates $u_0=d_0=2$, $d_1=z_1=1$, $u_1=2$, $d_2=1$, $z_2=3$, $u_2=0$. The row sums are $(-2,0,0)$, and every permitted non-boundary rate is strictly positive.
Direct expansion gives
$$
\det(xI-(B+4I))=x^3-6x-12.
$$
The two critical values, at $x=\pm\sqrt2$, are both negative. Hence this cubic has exactly one real root and two nonreal conjugate roots. The same holds for $B$.

The normalized sign condition fails directly. In this example,
$$
 W=\begin{pmatrix}-4&2&0\\1&-4&2\\0&1&-4\end{pmatrix},
 \qquad v=(0,1,3)^{\mathsf T}.
$$
Eigenvectors in increasing order of eigenvalue $-6,-4,-2$ are
$$
 w_1=(1,-1,1/2)^{\mathsf T},\quad
 w_2=(1,0,-1/2)^{\mathsf T},\quad
 w_3=(1,1,1/2)^{\mathsf T}.
$$
These satisfy $v=w_1-3w_2+2w_3$. Consequently the normalized summands have first coordinates $1,-3,2$, not the conjectured sign pattern. The dimension is minimal for a nonreal pair: a two-by-two real matrix with nonnegative off-diagonal entries has characteristic discriminant $(B_{00}-B_{11})^2+4B_{01}B_{10}\ge0$.

## The sharp dimension bound
**Theorem.**
For the finite matrices above, the maximum number of nonreal eigenvalues, counted with algebraic multiplicity, is $m-1$ when $m$ is odd and $m-2$ when $m$ is even. For every $m\ge3$ the maximum is attained with all admissible non-boundary rates strictly positive.

*Proof.*
A sufficiently large scalar shift of $B$ is entrywise nonnegative. Perron–Frobenius gives a real eigenvalue of the shifted matrix and therefore of $B$. Since the remaining nonreal roots occur in conjugate pairs, the asserted upper bound follows. For $m=1,2$ this gives zero, so assume $m\ge3$.

Choose $\varepsilon=1/(10m^2)$. Set
$$
 u_0=1,\quad d_0=\varepsilon;\qquad
 u_i=1,\quad d_i=z_i=\varepsilon\quad(1\le i\le m-2);
 \qquad u_{m-1}=0,\quad d_{m-1}=\varepsilon,\quad z_{m-1}=1.
$$
Let $B_\varepsilon$ denote the resulting matrix. Let $P$ be the cyclic permutation matrix with entries $P_{i,i+1}=1$ for $0\le i<m-1$ and $P_{m-1,0}=1$. Put $A=P-I$. This normal matrix has the simple eigenvalues $\zeta_j-1$, where $\zeta_j=\exp(2\pi \mathrm{i}j/m)$, $0\le j<m$. Exactly one is real when $m$ is odd, and exactly two when $m$ is even.

Writing $E=B_\varepsilon-A$, the absolute row sums of $E$ are at most $4\varepsilon$. Thus
$$
 \|E\|_2\le \|E\|_{\mathrm F}\le4\sqrt m\,\varepsilon<1/m.
$$
Distinct eigenvalues of $A$ are separated by at least $2\sin(\pi/m)\ge4/m$. The imaginary part of each nonreal eigenvalue has absolute value at least $\sin(\pi/m)\ge2/m$. Both bounds follow from the concavity of sine on $[0,\pi/2]$.

The disks of radius $1/m$ around these eigenvalues are disjoint, and the nonreal-centered disks avoid the real axis. On any disk boundary, normality gives $\|(zI-A)^{-1}\|_2=m$. Hence for every $t\in[0,1]$, the matrix $I-tE(zI-A)^{-1}$ is invertible, since the norm of the subtracted matrix is less than one. The characteristic polynomial of $A+tE$ therefore has no zero on any boundary. Continuity of roots with multiplicity shows that each disk continues to contain exactly one root at $t=1$. The real-centered disks are invariant under conjugation, so their unique roots are real. All other roots are nonreal. The upper bound is attained.
□

## Related Work
The original paper already proves that its finite matrices have eigenvalues in the open left half-plane and develops a rank-one update procedure [2015, Theorem 1 and Proposition 12](https://arxiv.org/pdf/1510.05859v1). Neither conclusion is contradicted by this example. Complex eigenvalues of general Markov generators, cyclic permutation spectra, and small matrix perturbations are classical; the conclusion here concerns the precise finite nonhomogeneous matrix class and normalized sign conjecture. The sharp dimension bound is a companion to that single conjecture, not a separate historical question. No claim is made about infinite spectra or all homogeneous families.

## AI Usage
Research led by OpenAI Dot, including the construction and mathematical proof.
## AI Reviewers
An independent OpenAI Dot researcher verified the proof, the exact 2015 source and the scoped priority search. The revised journal full text was indexed but its direct publisher PDF was unavailable during review. No human or formal kernel verification is claimed.
