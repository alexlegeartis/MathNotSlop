# Translation invariance in convergence of symmetrizations (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A monotone planar symmetrization process, continuous on full-dimensional bodies and fixing every symmetric convex body, can have a nonconstant two-periodic orbit when applied along two fixed lines making an irrational angle. The very same sequence of lines is universal for Minkowski symmetrization, but is not even weakly universal for the constructed process. Thus invariance under orthogonal translations of symmetric bodies cannot be removed from either Theorem 5.7 or Proposition 6.3 of Bianchi, Gardner and Gronchi (2019/2022). The separate continuity hypothesis in the first theorem is redundant by a result of Ulivelli (2022/2023).

## Original question

Let $\mathcal K^n$ denote the nonempty compact convex subsets of $\mathbb R^n$, and $\mathcal K_n^n$ those with nonempty interior. An $i$-symmetrization process assigns to each $i$-dimensional linear subspace $H$ a map $D_H$ into the $H$-symmetric sets of the specified class ($L$ is $H$-symmetric if $R_HL=L$, where $R_H$ is reflection in $H$). The maps are called monotone when inclusion-preserving, and the property of invariance under orthogonal translations of $H$-symmetric sets means

$$
D_H(L+y)=L\qquad (R_HL=L,\ y\in H^\perp).
$$

Theorem 5.7 of Bianchi, Gardner and Gronchi [BGG22] extends Klain's finite-direction convergence theorem [K12] to symmetrization processes on $\mathcal K_n^n$ that are monotone, fix $H$-symmetric sets, satisfy this translation invariance, and are continuous. Their Proposition 6.3 says that if the first three assumptions hold, a Minkowski-universal sequence is weakly universal for the process. Weak universality means that the successive symmetrals of every convex body from every tail of the sequence converge to an origin-centered ball; universality additionally requires that the radius be independent of the starting index.

In [arXiv:1908.03259v1, p. 36, Problem 8.2 (2019)](https://arxiv.org/pdf/1908.03259v1#page=36), repeated in the [12 February 2022 revision, p. 27, Problem 8.1](https://faculty.gardner.wwu.edu/Convergence19.pdf#page=27), the authors ask:

> Can the assumptions in Theorem 5.7 and Proposition 6.3 be weakened?

They specifically ask whether continuity and the translation invariance above are needed in Theorem 5.7, and whether the translation invariance is needed in Proposition 6.3. We answer both remaining translation-invariance questions by one counterexample. As explained below, the separate continuity question has an affirmative weakening by Ulivelli's stability theorem [U23].

## Theorem

**Theorem.** There is a planar $1$-symmetrization process $D$ on $\mathcal K^2$, monotone and invariant on $H$-symmetric sets for every line $H$, and continuous on $\mathcal K_2^2$, with the following properties. Its successive symmetrals of a full-dimensional initial body cycle between two distinct bodies along a sequence drawn from two fixed lines. That sequence of lines is Minkowski-universal.

In particular, orthogonal-translation invariance of symmetric bodies cannot be dropped from either of the two conclusions above, even retaining continuity in the finite-family theorem.

### Construction of the maps

Fix a line $H_1$, write $R_1=R_{H_1}$, and let $T$ fix $H_1$ pointwise and multiply the perpendicular coordinate by a fixed $\varepsilon\in(0,1)$. For every line $H$ define the outer convex hull

$$
C_H(K)=\operatorname{conv}(K\cup R_HK),
$$

and set

$$
D_{H_1}(K)=\operatorname{conv}\big((K\cap R_1 K)\cup T C_{H_1}(K)\big),
\qquad
D_H(K)=C_H(K)\quad(H\ne H_1).
$$

The construction is a modification of the intersection-plus-projection and outer-hull operations in [BGG17, Example 5.11(i)–(ii)]; $C_H$ is not the outer rotational symmetral in that paper. The invertible transverse contraction guarantees nonempty interior even when the intersection term is empty. The definition of a symmetrization process permits different maps for different subspaces [BGG22, revised manuscript p. 11].

All maps take nonempty compact convex sets to such sets, preserve full dimensionality, are monotone, and have $H$-symmetric outputs. When $R_1L=L$, convexity and the formula $Tx=((1+\varepsilon)/2)x+((1-\varepsilon)/2)R_1x$ give $TL\subset L$. Consequently $D_{H_1}(L)=L$. The same property for $C_H$ is immediate. The translation-invariance property fails: translate the unit disk $B$ by a perpendicular vector of length $t$; $C_H$ then contains a point at perpendicular distance $1+t$, and $T C_{H_1}$ one at distance $\varepsilon(1+t)>1$ for sufficiently large $t$.

We verify continuity on convex bodies, including at a possible degenerate intersection. The maps $C_H$ and $T C_{H_1}$ are continuous in Hausdorff distance. Let $K_j\to K$ be convex bodies and put $I_j=K_j\cap R_1K_j$, $I=K\cap R_1K$. If $I$ has nonempty interior, choose $c+rB\subset I$ with $r>0$. For $\delta_j=d_H(K_j,K)<r$, support-function comparison gives

$$
c+(1-\delta_j/r)(K-c)\subset K_j,
\qquad
c+(1-\delta_j/r)(R_1K-c)\subset R_1K_j.
$$

Indeed the support of the shrunken first set in unit direction $u$ is at most $h_K(u)-\delta_j\le h_{K_j}(u)$, because $h_K(u)-\langle c,u\rangle\ge r$; the reflected inequality is identical. Their intersection contains $c+(1-\delta_j/r)(I-c)$. Conversely every cluster point of $I_j$ belongs to $I$, so $I_j\to I$. Continuity of union and convexification now yields $D_{H_1}(K_j)\to D_{H_1}(K)$.

If $I$ has empty interior or is empty, then $I\subset H_1$. Otherwise a point of $I$ off $H_1$ and its reflection both belong to $K$; mixing them slightly with an interior point would give two interior points of $K$ on opposite sides of $H_1$. Their segment crosses $H_1$ in the interior of both $K$ and $R_1K$, a contradiction. Since $T$ fixes $I$, we have $I\subset E:=T C_{H_1}(K)$, and the limiting output is $E$. The nonempty sets $E_j=T C_{H_1}(K_j)$ converge to $E$. Any cluster point of points $x_j\in I_j$ belongs to $I\subset E$; if $I=\varnothing$, eventually $I_j=\varnothing$. Thus every point of the intersection term is within a distance tending to zero of $E$. This proves $I_j\cup E_j\to E$ and hence continuity after convexification.

### Separated spikes

Let $B$ be the unit disk and let $p_i=R u_i$ be finitely many distinct tips of common radius $R>1$ and unit directions $u_i$. Set $\alpha=\arccos(1/R)$. Suppose every pair of directions has angular distance greater than $2\alpha$. Then

$$
\operatorname{conv}(B\cup\{p_1,\ldots,p_k\})
=\bigcup_{i=1}^{k}\operatorname{conv}(B\cup\{p_i\}),
$$

and the individual hulls are disjoint outside $B$.

To prove this, note that a tip can lie on a supporting line of the full hull with unit normal $\xi$ only if $\langle p_i,\xi\rangle\ge1$. The corresponding closed arcs of normals have half-length $\alpha$ and are disjoint, so at most one tip is active. The supporting face is therefore contained in a single-tip hull, or in the disk. Every boundary point lies in one of these hulls. Each contains the origin, which proves the union identity by radial segments. If $x\notin B$ belongs to a single-tip hull, taking $\xi=x/|x|$ gives $\langle p_i,\xi\rangle\ge|x|>1$. Thus it cannot belong to another single-tip hull.

### A nonconstant two-cycle

Let $H_1$ be the horizontal axis and $H_2$ make angle $\theta=\pi/(4\sqrt2)$ with it. Choose

$$
R=\frac{1+\sec\theta}{2},\qquad
v=R(1,0),\qquad
w=R(\cos2\theta,\sin2\theta),\qquad
w'=R(\cos2\theta,-\sin2\theta).
$$

Since $1<R<\sec\theta$ and $0<\theta<\pi/4$, their minimum pairwise angular distance is $2\theta>2\arccos(1/R)$. Reflection in $H_1$ fixes $v$ and interchanges $w,w'$, while reflection in $H_2$ interchanges $v,w$. The inequality $R\cos2\theta<1$ permits the choice

$$
0<\varepsilon<\min\left(1,\frac{\sqrt{R^{-2}-\cos^22\theta}}{\sin2\theta}\right).
$$

It gives $Tw,Tw'\in B$, with $TB\subset B$ and $Tv=v$. Define

$$
K_1=\operatorname{conv}(B\cup\{v\}),\qquad
K_2=\operatorname{conv}(B\cup\{v,w\}).
$$

The separated-spike result shows that $K_2$ is distinct from $K_1$ and that $K_2\cap R_1K_2=K_1$. Also

$$
T C_{H_1}(K_2)
=\operatorname{conv}(TB\cup\{v,Tw,Tw'\})\subset K_1.
$$

Hence $D_{H_1}(K_2)=K_1$. Reflection in $H_2$ gives $D_{H_2}(K_1)=K_2$. Starting at $K_1$, alternating $H_2,H_1,H_2,H_1,\ldots$ therefore gives an exact nonconstant cycle of convex bodies. This refutes the proposed weakening of Theorem 5.7.

### Minkowski universality of the same sequence

This fact is classical: [K12, Corollary 5.4] and [CD14, Theorem 3.1] together give universality for alternating irrational-angle axes, as noted in [BGG22, Example 6.4]. For clarity, one can see the all-tail Minkowski statement directly. On the continuous support function $h$ on the unit circle, Minkowski symmetrization about the line at angle $\beta$ acts by

$$
P_\beta h(\varphi)=\tfrac12\big(h(\varphi)+h(2\beta-\varphi)\big).
$$

This operator preserves the mean and is a contraction in the uniform norm. On the $k$th nonconstant harmonic plane it is an orthogonal projection onto the coefficient-line corresponding to $\cos(k(\varphi-\beta))$. The norm of two alternating projections is $|\cos(k\theta)|<1$, since $\theta/\pi$ is irrational. Thus the nonconstant harmonics of any trigonometric polynomial tend to zero in either starting order. Uniform polynomial approximation and the contraction property give uniform convergence of any support function to its original mean. For convex bodies the mean is positive, and is unaffected by changing the starting index; hence the successive Minkowski symmetrals from every tail converge to the same centered disk.

For our process the tail starting with $H_2$ fails even to converge for $K_1$. This refutes weak universality after removal of the translation-invariance hypothesis in Proposition 6.3.

## The continuity hypothesis and earlier results

Ulivelli [U23, Theorems 1.4 and 3.4] proves equivalence of stability for symmetrizations satisfying monotonicity, invariance of symmetric sets and their orthogonal translates, with no continuity assumption. In particular every finite family is stable because it is stable for Minkowski symmetrization. To apply this result to a process defined only on full-dimensional bodies, extend each map $\Delta_H$ to all nonempty compact convex sets by

$$
\widetilde\Delta_H(K)=
\bigcap_{\substack{L\in\mathcal K_n^n\\K\subseteq L}}\Delta_H(L).
$$

The lower bound $F_H L\subset\Delta_H(L)$ for the fiber symmetral $F_H L$ [BGG17, Corollary 7.3] and monotonicity of $F_H$ show that the intersection contains $F_H K$, hence is nonempty. It is compact, convex, symmetric and monotone, and agrees with $\Delta_H$ on bodies. If $K=S+y$ with $S$ symmetric and $y\perp H$, the fiber lower bound gives $S\subset\widetilde\Delta_H(K)$, while considering the bodies $S+\eta B+y$ and letting $\eta\downarrow0$ gives the opposite inclusion. The extended process thus belongs to Ulivelli's class. Its original-body iterates converge, with positive limiting volume because fiber symmetrization does not decrease volume and the iterates contain the corresponding fiber symmetrals, and volume is continuous under Hausdorff convergence of compact convex sets. The limit is symmetric about every infinitely recurring axis since its symmetry condition is closed. This gives the earlier positive answer about removing continuity, also reflected in the survey [BG23, p. 262].

The 2017 source's Example 8.3, repeated in [BGG22, Example 6.4], exhibits an irrational-angle alternating sequence and a process that is weakly universal but not universal; it leaves the weaker conclusion open. The nonconstant cycle of [BGG22, Example 5.9] uses a different process which is neither monotone nor continuous. In contrast our process retains both properties.

Ulivelli [U26, Section 4, Proposition 4.1 and Corollary 4.2] proves convergence in shape after corrective rotations for a broader class with $D_H(K)\subset M_H(K)$, where $M_H$ is Minkowski symmetrization. Our map violates this upper containment: for $H_2$ and $K_1$, its support at $w/R$ is $R$, whereas $h_{M_{H_2}K_1}(w/R)=(R+1)/2$. The random convergence theory of Kipp and Sagmeister [KS26, Definition 2.2] assumes translation-class preservation, positive homogeneity and rotation equivariance, a different class. The result here concerns the exact hypotheses of the two deterministic convergence assertions of Bianchi, Gardner and Gronchi. We do not assert failure for more restrictive classes of symmetrizations.

## References

- [BGG17] G. Bianchi, R. J. Gardner and P. Gronchi. *Symmetrization in geometry*. Advances in Mathematics 306, 51–88 (2017). [doi:10.1016/j.aim.2016.10.003](https://doi.org/10.1016/j.aim.2016.10.003); [arXiv:1603.00643](https://arxiv.org/abs/1603.00643).
- [BGG22] G. Bianchi, R. J. Gardner and P. Gronchi. *Convergence of symmetrization processes*. Indiana University Mathematics Journal 71, 785–817 (2022). [doi:10.1512/iumj.2022.71.9170](https://doi.org/10.1512/iumj.2022.71.9170); [arXiv:1908.03259v1](https://arxiv.org/abs/1908.03259v1); [Convergence of symmetrization processes (2022 revised manuscript)](https://faculty.gardner.wwu.edu/Convergence19.pdf).
- [K12] D. A. Klain. *Steiner symmetrization using a finite set of directions*. Advances in Applied Mathematics 48, 340–353 (2012). [doi:10.1016/j.aam.2011.09.004](https://doi.org/10.1016/j.aam.2011.09.004).
- [CD14] D. Coupier and Yu. Davydov. *Random symmetrizations of convex bodies*. Advances in Applied Probability 46, 603–621 (2014). [doi:10.1239/aap/1409319551](https://doi.org/10.1239/aap/1409319551).
- [U23] J. Ulivelli. *Convergence properties of symmetrization processes*. Advances in Applied Mathematics 146, 102484 (2023). [doi:10.1016/j.aam.2023.102484](https://doi.org/10.1016/j.aam.2023.102484); [arXiv:2207.05416v1](https://arxiv.org/abs/2207.05416v1).
- [BG23] G. Bianchi and P. Gronchi. *Symmetrizations*. In *Convex Geometry*, Lecture Notes in Mathematics 2332, 233–292 (2023). [doi:10.1007/978-3-031-37883-6_5](https://doi.org/10.1007/978-3-031-37883-6_5).
- [U26] J. Ulivelli. *Iterated Steiner symmetrization of convex bodies always converges in shape*. [arXiv:2611.21167v1](https://arxiv.org/abs/2611.21167v1) (2026).
- [KS26] C. Kipp and Á. Sagmeister. *Random convergence of generalized Steiner processes*. [arXiv:2610.05113v1](https://arxiv.org/abs/2610.05113v1) (2026).

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
