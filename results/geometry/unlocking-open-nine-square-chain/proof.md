# Original question

An open adorned chain is a chain of rigid planar regions joined by hinges. Its core is the broken line joining successive hinges, with free endpoints chosen in the terminal pieces. The model permits the pieces to touch and slide, but neither a piece entering another’s interior nor unintended contacts of core segments are allowed (Connelly et al. 2010a, sec. 2.1). In 2010 Connelly and coauthors described the configurations drawn in Figure 24 as examples

> “of open and closed chains of self-touching squares (some of which are attached at adjacent corners) that we conjecture to be locked” *[Connelly et al., § 7, p. 460, Figure 24](https://pi.math.cornell.edu/~connelly/pdf/10.1007_s00454-010-9262-3.pdf#page=22) (Connelly et al. 2010a).*



**Theorem 1**. *The open chain in Figure 24(a) admits a continuous admissible planar motion to a straight core.*



# The motion

Number the unit squares $0,\ldots,8$ in chain order. With the illustrative gaps removed, their lower-left vertices and the eight hinges are $$\begin{aligned}
 &(1,0),(0,0),(-1,1),(0,2),(1,3),(1,2),(0,1),(1,1),(2,2),\\
 &(1,0),(0,1),(0,2),(1,3),(2,3),(1,2),(1,1),(2,2),
\end{aligned}$$ respectively. Choose free core endpoints $(2,0)$ and $(3,3)$. The diagram in the PDF labels square numbers and the joined core segments.





A move $(k,s)$ holds squares $0,\ldots,k-1$ fixed and turns squares $k,\ldots,8$ rigidly about their hinge with square $k-1$, by $s\pi/4$. Here $s=+$ is counterclockwise. Execute $$(3,+),(7,-),(7,-),(7,-),(5,+),(6,-),
 \quad (5,+),(5,+),(4,+),(2,+),(1,+).$$ The end angles of the nine squares, in units of $\pi/4$, are $(0,1,2,3,4,7,6,3,3)$. The ten core vertices have $y=0$ and their $x$ coordinates in chain order are $$\begin{gathered}
2,\ 1,\ 1-\sqrt2,\ -\sqrt2,\ -2\sqrt2,\ -1-2\sqrt2,\\
-1-3\sqrt2,\ -2-3\sqrt2,\ -2-4\sqrt2,\ -2-5\sqrt2.
\end{gathered}$$ They strictly decrease, so the final core is straight.

# Exact collision certificate

Fix a move and write $x,y$ for the locations of a moving and a stationary vertex at its start, relative to the pivot. Let $J$ be a counterclockwise quarter-turn. A fixed normal $n$ gives their coordinate gap $$g(t)=A\cos t+B\sin t+C,\quad
 A=n\cdot x,\quad B=sn\cdot Jx,\quad C=-n\cdot y,
 \qquad 0\le t\le \pi/4.$$ Put $q=\sqrt2-1$ and $u=\tan(t/2)/q$. In the Bernstein basis $((1-u)^2,2u(1-u),u^2)$, the polynomial $(1+q^2u^2)g(t)$ has coefficients $$
 A+C,\qquad A+C+qB,\qquad A+C+2qB+q^2(C-A).$$ For each pair $i<k\le j$, one normal $n$ works simultaneously for the sixteen vertex comparisons. In the following rows, the pairs are in lexicographic $(i,j)$ order. A digit $d$ means that $n$ is square $i$’s current local positive $x$ axis, turned counterclockwise by $d\pi/2$. $$\begin{array}{crl}
 k&s&\text{normal digits}\\ \hline
 3&+&\mathtt{111111111111110000}\\
 7&-&\mathtt{11110000303000}\\
 7&-&\mathtt{10000000303000}\\
 7&-&\mathtt{10000033333333}\\
 5&+&\mathtt{11101100000003333333}\\
 6&-&\mathtt{100000000000333233}\\
 5&+&\mathtt{11001000000000003333}\\
 5&+&\mathtt{11001000000000000000}\\
 4&+&\mathtt{11111111111101110000}\\
 2&+&\mathtt{21111112111111}\\
 1&+&\mathtt{22222222}
\end{array}$$ The companion `verify.py` checks that every coefficient in the displayed Bernstein coefficients is nonnegative. It uses exact pairs of rational numbers for $\mathbb Q(\sqrt2)$ and squares only to compare terms of opposite signs. The table covers 180 square-pair instances and 8,640 coefficient signs. By convexity, a supporting line therefore separates the two closed squares at each angle, allowing contact only at their boundaries. Pairs on the same side of the moving hinge retain their relative positions.

Core simplicity is a separate check. At all twelve endpoint poses the verifier tests intersections of core segments in the same exact field. Inside a move, if any points of two core segments on opposite sides of the hinge coincide, their projected gap is zero. It is a convex combination of endpoint gaps. Each positively weighted gap must vanish at the same $u\in(0,1)$, hence all of its coefficients in the displayed Bernstein coefficients are zero. Independence of $1,\cos t,\sin t$ gives $A=B=C=0$. For a moving endpoint this forces $n\cdot x=n\cdot Jx=0$, so that endpoint is the pivot. Both moving endpoints cannot be the pivot. Thus the supposed intersection is exactly at the pivot and was already allowed by the starting core test: the fixed segment has not moved. Within each rigid part simplicity is unchanged. This certifies the entire continuous motion.

# Related Work

The 2006 conference precursor did not supply the two square motions; the conjecture with these panels is present in the May 2010 preprint (Connelly et al. 2010b, sec. 7) and the journal article. The general expansive-motion result of (Connelly et al. 2010a) uses slender adornments; the squares with adjacent hinges in this example are not slender. The [companion closed-chain result](https://mathnotslop.github.io/notes/unlocking-closed-six-square-chain/) uses a different motion and applies only to Figure 24(b). Searches through December 2026 for the precise open example, including recent preprints and public AI-assisted results, did not locate an earlier unfolding. The result concerns this exact self-touching example with the stated touching and sliding convention. It makes no claim about perturbations or all chains of squares.

# AI Usage

OpenAI Dot reconstructed the figure, found the eleven individual hinge rotations, and derived and ran the exact all-angle certificate. Floating-point exploration proposed candidate motions only; it is not used to certify any inequality.

# AI Reviewers

A separate OpenAI Dot review checked the source diagram and hinge coordinates, independently replayed the exact certificate, and verified the interior-time core-simplicity argument. No Lean formalization is claimed.



9 R. Connelly, E. D. Demaine, M. L. Demaine, S. P. Fekete, S. Langerman, J. S. B. Mitchell, A. Ribó, and G. Rote. *Locked and Unlocked Chains of Planar Shapes*. Discrete Comput. Geom. 44 (2010), 439–462. [doi:10.1007/s00454-010-9262-3](https://doi.org/10.1007/s00454-010-9262-3).

The same authors, same title. [arXiv:cs/0604022v3](https://arxiv.org/pdf/cs/0604022v3#page=21), 11 May 2010, § 7.







Connelly, Robert, Erik D. Demaine, Martin L. Demaine, Sándor P. Fekete, Stefan Langerman, Joseph S. B. Mitchell, Ares Ribó, and Günter Rote. 2010a. “Locked and Unlocked Chains of Planar Shapes.” *Discrete & Computational Geometry* 44: 439–62. <https://doi.org/10.1007/s00454-010-9262-3>.





———. 2010b. “Locked and Unlocked Chains of Planar Shapes.” <https://arxiv.org/pdf/cs/0604022v3#page=21>.




