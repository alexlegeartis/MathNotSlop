# The question

For a linear subspace $E$ let $P_E$ denote orthogonal projection. For convex bodies $K\subset\mathbb R^d$ and $1<k<d-1$, Makai–Martini (Makai and Martini 1996), p. 458, announced that there is a dense open set of bodies for which $$\max_{L,E,x}\frac{\operatorname{vol}_k(P_E(K\cap(L+x)))}
                     {\operatorname{vol}_k(P_E K)}<1,
 \tag{1}$$ where $L,E$ vary over linear $k$-spaces and $x\in\mathbb R^d$. In §4, p. 255 of (Makai and Martini 2004), the authors state that the proof could not be reproduced, correct the inverse denominator, and formulate the equivalent conjecture on the generic absence of generalized plane shadow boundaries.

**Theorem 1**. *For $d\ge3$, there is a dense open set of full-dimensional compact convex bodies, in the Hausdorff topology, such that for every $2\le k\le d-1$ there exists $c_k(K)<1$ with $$\operatorname{vol}_k(P_E(K\cap H))
 \le c_k(K)\operatorname{vol}_k(P_EK)$$ for all $k$-dimensional linear subspaces $E$ and all affine hyperplanes $H$. The conclusion also holds on a dense open set in the space of origin-symmetric convex bodies.*

Since every affine $k$-flat lies in a hyperplane, this proves (1), with a stronger assertion in the intermediate ranks. The rank $k=d-1$ is credited to the prior work (Zamfirescu 1991; Makai and Martini 1996).

# Closed obstruction

Fix $k$. Write $Q=P_EK$, a convex body in $E$. The compact convex set $P_E(K\cap H)\subset Q$ has the same $k$-volume as $Q$ if and only if it equals $Q$, since any proper closed convex subset misses some relative interior neighborhood. An empty section has ratio zero. Equivalently, equality means that $H$ intersects every shadow fiber $K\cap(x+E^\perp)$ with $x\in\partial_E Q$: containing the full boundary of $Q$ implies containing its convex hull. Hence excluding equality for hyperplanes also excludes the generalized plane shadows defined in (Makai and Martini 2004), since their affine $k$-flat is contained in a hyperplane.

The bodies admitting an equality pair $(E,H)$ form a closed set. Indeed suppose $K_j\to K$ and $P_{E_j}(K_j\cap H_j)=P_{E_j}K_j$. By compactness pass to $E_j\to E$ in the Grassmannian. Each $H_j$ meets a common bounded ball containing all $K_j$, so its unit normal and offset have subsequences converging to those of a hyperplane $H$. For any $z\in K$, take $z_j\in K_j$ tending to $z$. There is a point $y_j\in K_j\cap H_j$ with $P_{E_j}y_j=P_{E_j}z_j$. A subsequential limit gives $y\in K\cap H$ with $P_Ey=P_Ez$, establishing equality.

For a fixed body $K$ with no equality pair, the supremum of the ratios over hyperplanes is strictly below one. Otherwise take a sequence whose ratios tend to one, and pass to limits $E,H$ as before. Apply orthogonal maps $O_j\to I$ taking $E_j$ to $E$. The sets $Q_j=O_jP_{E_j}K$ converge to $Q=P_EK$, of positive volume. A Hausdorff-convergent subsequence of the nonempty compact convex sets $O_jP_{E_j}(K\cap H_j)$ has limit $C\subset P_E(K\cap H)$, by compactness of the lifts. Continuity of volume for compact convex sets, also for lower-dimensional limits, gives $\operatorname{vol}_k C=\operatorname{vol}_k Q$. Hence $C=Q$, contrary to the exclusion. This proves the uniform gap.

# A finite-jet perturbation

It suffices to show density of bodies with no equality pair. Given a body and a Hausdorff tolerance, approximate its support function by a smooth support function $h_0$ whose curvature matrix $\nabla^2_S h_0+h_0I$ is positive definite. This is possible by smoothing with rotations and adding a small ball. Smooth positive-curvature supports form an open set in the $C^2$ topology. If the starting body is origin-symmetric, take $h_0$ even. The unique supported point of a body with such support $h$ and unit normal $u$ is $$X_h(u)=h(u)u+\nabla_S h(u).$$

Set $m=k(d-k)+d+1$. Consider all polynomial coefficient perturbations $h=h_c=h_0+p_c$ restricted to the sphere, of degree at most $4m-1$, using even polynomials for the symmetric case. Let the coefficients $c$ range over a sufficiently small open ball in a Euclidean coefficient space of dimension $N$, ensuring the prescribed error tolerance and positive curvature.

Cover the Grassmannian of $k$-spaces by countably many smooth local frame charts; for each chart choose $m$ smooth sample normals $u_i(E)\in E\cap S^{d-1}$ by transporting $m$ distinct points in an open semicircle of the first two frame directions. In particular no samples coincide or are antipodal; this uses $k\ge2$. If $H=\{y:\eta\cdot y=b\}$, $|\eta|_2=1$, gives projection equality, it must contain all $X_{h_c}(u_i(E))$. Indeed the projection of each such point lies in a boundary fiber of $P_EK$ consisting of a unique point of $K$: every point of that fiber is supported by $u_i(E)$, so strict convexity gives uniqueness.

On each chart the necessary conditions are $$F_i(c,E,\eta,b)=\eta\cdot X_{h_c}(u_i(E))-b=0,
 \qquad 1\le i\le m.
 \tag{2}$$ We show the derivative in the polynomial coefficients is onto $\mathbb R^m$. For fixed sample normals define $$Q_i(z)=\prod_{j\ne i}(1-z\cdot u_j)^2
              \prod_{j=1}^m(1+z\cdot u_j)^2.$$ Then $Q_i(u_i)>0$, whereas all its other sample jets and its jets at all $-u_j$ vanish to first order. The polynomial $$p_i(z)=Q_i(z)\bigl(a+v\cdot(z-u_i)\bigr),\qquad v\in u_i^\perp,$$ can prescribe any value and tangent gradient at $u_i$: choose $a$ to fix the value, then $v$ to fix the gradient since $Q_i(u_i)\ne0$. It has degree at most $4m-1$. For the even case replace it by $p_i(z)+p_i(-z)$, without changing any sampled jet. Summing these constructions independently gives arbitrary prescribed displacements of all $X_h(u_i)$, since the value and tangent-gradient variations give respectively the radial and tangent components. Choosing independent displacements parallel to $\eta$ proves the required surjectivity in (2).

The smooth incidence set $F^{-1}(0)$ is therefore a submanifold of codimension $m$ (or empty). The parameters other than $c$ have dimensions $$\dim\operatorname{Gr}(k,d)+\dim S^{d-1}+1=k(d-k)+d=m-1.$$ Thus the incidence set has dimension $N-1$. Its projection to the coefficient space has $N$-dimensional Lebesgue measure zero, by countably many smooth charts and the lower dimension. Taking the countable union over Grassmannian charts still gives measure zero. Consequently arbitrarily small allowed perturbations avoid every equality pair. The same reasoning in the even polynomial coefficient space proves density for symmetric bodies.

Together with closedness of the obstruction this proves a dense open conclusion for fixed $k$. Taking the finite intersection over $2\le k\le d-1$ completes the proof.

# Scope and priority

The original conjecture is one statement announced in 1996 and explicitly reopened in 2004. The latter paper also credits Gruber’s 1993 Theorem 31 (Gruber 1993) as an announcement without proof of a corresponding symmetric statement; that antecedent is acknowledged here. Zamfirescu’s theorem (Zamfirescu 1991) and the 1996 paper already handle ordinary plane shadows, corresponding to rank $d-1$. Gruber–Sorger’s (Gruber and Sorger 1989) generic shadow measure theorem concerns a different property. Targeted searches found no exact earlier proof of the reopened intermediate-rank conjecture, though Gruber’s full chapter was not consulted. The result is distinct from the vertex-minimum problem for polytopes with no ordinary plane shadow boundaries; it makes no generalized-shadow vertex-minimum claim.

# AI Usage

OpenAI Dot identified the retracted 1996 statement and the 2004 conjecture, developed the polynomial-jet incidence proof with the stronger hyperplane obstruction, checked the literature and drafted this note.

# AI Reviewers

An independent OpenAI reviewer passed the source scope and proof, including the closed obstruction, strict ratio compactness, moving normal samples, even jet interpolation and incidence-dimension argument. No formal verification is claimed.

## References

Gruber, Peter M. 1993. “Baire Categories in Convexity.” In *Handbook of Convex Geometry*, edited by Peter M. Gruber and Jörg M. Wills, 1327–46. North-Holland.

Gruber, Peter M., and Hartwig Sorger. 1989. “Shadow Boundaries of Typical Convex Bodies. Measure Properties.” *Mathematika* 36: 142–52. <https://doi.org/10.1112/S0025579300013644>.

Makai, Endre, Jr., and Horst Martini. 1996. “On Bodies Associated with a Given Convex Body.” *Canadian Mathematical Bulletin* 39: 448–59. <https://doi.org/10.4153/CMB-1996-053-7>.

———. 2004. “On Maximal $k$-Sections and Related Common Transversals of Convex Bodies.” *Canadian Mathematical Bulletin* 47: 246–56. <https://doi.org/10.4153/CMB-2004-024-3>.

Zamfirescu, Tudor. 1991. “On Two Conjectures of Franz Hering about Convex Surfaces.” *Discrete & Computational Geometry* 6: 171–80. <https://doi.org/10.1007/BF02574683>.

