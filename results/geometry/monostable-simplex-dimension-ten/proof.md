# Original question

A facet is stable if the perpendicular foot of the volume centroid is in that facet’s relative interior. A simplex is *monostable* if exactly one facet is stable. Dawson, Finbow and Mak (R. Dawson, Finbow, and Mak 1998, 209) credit Conway (Conway and Guy 1969) with asking for the smallest dimension of a homogeneous monostable simplex. Dawson (R. J. MacG. Dawson 1985) constructed one in dimension ten. Dawson, Finbow and Mak explicitly state the remaining negative answer as the first clause of their conjecture:

> “we conjecture that there is no monostatic simplex in $\mathbb R^9$” *[Dawson, Finbow and Mak (1998), p. 219](https://www.academia.edu/98485932/Monostatic_Simplexes_II)*

Dawson and Finbow (R. J. MacG. Dawson and Finbow 2001) later published exclusion through dimension eight and answered the separate clause about a sequential ten-dimensional fall. The nine-dimensional question is also stated explicitly in the public [Left to Solve record](https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine).

# Proof by polarity



**Theorem 1**. *Every homogeneous simplex of dimension $1$ through $9$ has at least two stable facets. The least dimension of a homogeneous monostable simplex is $10$.*





*Proof.* Dimensions $d\ge2$ suffice for the lower bound, as a segment has both endpoints stable. Translate a nondegenerate $d$-simplex to have centroid zero. Its affine barycentric functions are $$\lambda_i(x)=\frac{1-v_i\cdot x}{d+1},\qquad i=0,\ldots,d.$$ The $v_i$ span $\mathbb R^d$, since the barycentric functions separate points, and sum to zero. Consequently they are affinely independent: the kernel of the matrix with columns $v_i$ is spanned by the all-one vector. Thus they form the vertices of the polar simplex, whose centroid with equal masses at its vertices is zero.

The foot on facet $i$ is $v_i/\|v_i\|^2$. It lies in the relative interior exactly when $$\label{crit}
 (v_j-v_i)\cdot v_i<0\qquad(j\ne i).$$ This is also exactly the condition for $v_i$ to be a strict unstable vertex of the polar with equal point masses, that is, a strict local maximum of squared distance from zero on its boundary. To see the forward direction, put $a=\min_{j\ne i}-(v_j-v_i)\cdot v_i>0$ and $D=\max_{j\ne i}\|v_j-v_i\|$. If $y=\sum_j s_jv_j$ is in the polar, then $$v_i\cdot(y-v_i)\le-a\sum_{j\ne i}s_j
 \le -(a/D)\|y-v_i\|.$$ For nearby $y\ne v_i$ this dominates the quadratic term in $\|y\|^2-\|v_i\|^2$. If <a href="#crit" data-reference-type="eqref" data-reference="crit">[crit]</a> fails, then along a segment from $v_i$ to a violating $v_j$ the squared distance increases, even when the first derivative is zero. This segment is an edge of the polar simplex. No point in the relative interior of a positive-dimensional face can be a local maximum, since squared distance is strictly convex along a line through it in that face. Thus the stable facets correspond exactly to unstable vertices.

Papp et al. (Papp et al. 2023, Corollary 6, Theorem 7 and §2.2) prove that a mono-unstable equal-mass vertex model in dimension at least two has at least eleven vertices. Their theorem applies to the polar, which has $d+1$ vertices. It rules out a monostable simplex for $2\le d\le9$. Together with Dawson’s ten-dimensional construction (R. J. MacG. Dawson 1985; Domokos and Kovács 2021), this gives the minimum. ◻



# A compact exact certificate replay

For an alternative dimension-nine proof, suppose the simplex had just one stable facet. Every other index $i$ fails <a href="#crit" data-reference-type="eqref" data-reference="crit">[crit]</a> for a chosen $p(i)$ with $\|v_{p(i)}\|>\|v_i\|$: Cauchy–Schwarz gives the weak inequality, and equality would force $v_{p(i)}=v_i$. Thus every edge $i\to p(i)$ leads ultimately to the sole stable index. These edges form a rooted tree; no actual sequential fall through all facets is required.

For every unlabelled rooted tree on ten vertices, the attached `weights.txt` gives nine nonnegative integers $w_i$ for which $$Q(x)=\sum_{i\ne0} w_i\big(x_i^2-x_i x_{p(i)}\big)$$ is positive definite on $\sum_i x_i=0$. Each scalar coordinate of the normals is a vector in this hyperplane. Summing $Q$ over those coordinates would give a positive number by definiteness and a nonpositive number by the blocker inequalities. This contradiction proves the assertion even with weak blocker inequalities.

The attached `verify.py` generates all 719 rooted shapes by successive leaf insertion, normalizing each branch list recursively. It checks the matrix of $2Q$ in the basis $e_i-e_0$ by rational Schur elimination. A positive pivot reduces positive definiteness to that of its Schur complement by completing the square. No floating-point search or library is used in verification. The certificates compress the case split by rooted-tree isomorphism: the 2023 proof handled $9!$ ordered choices for the ten-vertex case (Papp et al. 2023, secs. 2.1–2.2).

# Related Work

Dawson and Finbow already used rooted falling trees (R. J. MacG. Dawson and Finbow 1999). Bozóki et al. (Bozóki et al. 2022) use integer linear combinations of quadratic inequalities as certificates for point-mass problems. Papp et al. (Papp et al. 2023) prove the stronger dimension-free exclusion for the very same inequality system and their result already implies the minimum-dimension answer. The note’s purpose is to make that consequence explicit and provide a smaller independent verification, not to claim a first solution. The December 2026 preprint of Almádi, Dawson and Domokos (Almádi, Dawson, and Domokos 2026, 2) still describes the nine-dimensional case as open. Its focus is variable density, not the polarity consequence above.

# AI Usage

OpenAI Dot developed the explicit polarity argument, reduced the direct certificate replay to unlabelled rooted trees, generated candidate integer weights with numerical optimization, and wrote the exact rational verifier. Floating-point computation does not enter the proof or its replay.

# AI Reviewers

Two independent OpenAI reviewers checked the geometric argument and independently replayed all 719 certificates, using different rooted-tree enumerations, coordinate bases, and exact determinant or elimination methods. The second review identified the 2023 prior result.



9 J. H. Conway and R. K. Guy, *Stability of polyhedra*, SIAM Rev. 11 (1969), 78–82, [doi:10.1137/1011014](https://doi.org/10.1137/1011014). R. J. MacG. Dawson, *Monostatic simplexes*, Amer. Math. Monthly 92 (1985), 541–546, [doi:10.1080/00029890.1985.11971676](https://doi.org/10.1080/00029890.1985.11971676). R. Dawson, W. Finbow and P. Mak, *Monostatic simplexes II*, Geom. Dedicata 70 (1998), 209–219, [doi:10.1023/A:1004941706441](https://doi.org/10.1023/A:1004941706441). R. J. MacG. Dawson and W. A. Finbow, *A computational approach to stability problems*, CCCG, 1999, [paper](https://www.cccg.ca/proceedings/1999/c09.pdf). R. J. MacG. Dawson and W. Finbow, *Monostatic simplexes III*, Geom. Dedicata 84 (2001), 101–113, [doi:10.1023/A:1010339220243](https://doi.org/10.1023/A:1010339220243). G. Domokos and F. Kovács, *Conway’s spiral and a discrete Gömböc with 21 point masses*, [arXiv:2103.13727](https://arxiv.org/pdf/2103.13727#page=6), 2021, §2.2. S. Bozóki, G. Domokos, F. Kovács and K. Regős, *Mono-unstable polyhedra with point masses have at least 8 vertices*, Int. J. Solids Struct. 234–235 (2022), 111276, [doi:10.1016/j.ijsolstr.2021.111276](https://doi.org/10.1016/j.ijsolstr.2021.111276). D. Papp, K. Regős, G. Domokos and S. Bozóki, *The smallest mono-unstable convex polyhedron with point masses has 8 faces and 11 vertices*, Eur. J. Oper. Res. 310 (2023), 511–517, [doi:10.1016/j.ejor.2023.04.028](https://doi.org/10.1016/j.ejor.2023.04.028); [arXiv:2302.04252v2](https://arxiv.org/pdf/2302.04252v2#page=5). G. Almádi, R. J. MacG. Dawson and G. Domokos, *Weighting convex bodies*, [arXiv:2612.20133](https://arxiv.org/pdf/2612.20133#page=2), 2026.







Almádi, Gergő, Robert J. MacG. Dawson, and Gábor Domokos. 2026. “Weighting Convex Bodies.” arXiv:2612.20133. <https://arxiv.org/pdf/2612.20133#page=2>.





Bozóki, Sándor, Gábor Domokos, Flórián Kovács, and Krisztina Regős. 2022. “Mono-Unstable Polyhedra with Point Masses Have at Least 8 Vertices.” *International Journal of Solids and Structures* 234–235: 111276. <https://doi.org/10.1016/j.ijsolstr.2021.111276>.





Conway, John H., and Richard K. Guy. 1969. “Stability of Polyhedra.” *SIAM Review* 11: 78–82. <https://doi.org/10.1137/1011014>.





Dawson, Robert J. MacG. 1985. “Monostatic Simplexes.” *American Mathematical Monthly* 92: 541–46. <https://doi.org/10.1080/00029890.1985.11971676>.





Dawson, Robert J. MacG., and Wendy Finbow. 2001. “Monostatic Simplexes III.” *Geometriae Dedicata* 84: 101–13. <https://doi.org/10.1023/A:1010339220243>.





Dawson, Robert J. MacG., and Wendy A. Finbow. 1999. “A Computational Approach to Stability Problems.” In *Proceedings of the Canadian Conference on Computational Geometry*. <https://www.cccg.ca/proceedings/1999/c09.pdf>.





Dawson, Robert, Wendy Finbow, and Philip Mak. 1998. “Monostatic Simplexes II.” *Geometriae Dedicata* 70: 209–19. <https://doi.org/10.1023/A:1004941706441>.





Domokos, Gábor, and Flórián Kovács. 2021. “Conway’s Spiral and a Discrete gömböc with 21 Point Masses.” arXiv:2103.13727. <https://arxiv.org/abs/2103.13727>.





Papp, Dávid, Krisztina Regős, Gábor Domokos, and Sándor Bozóki. 2023. “The Smallest Mono-Unstable Convex Polyhedron with Point Masses Has 8 Faces and 11 Vertices.” *European Journal of Operational Research* 310: 511–17. <https://doi.org/10.1016/j.ejor.2023.04.028>.




