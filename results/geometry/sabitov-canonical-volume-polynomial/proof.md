# The question and the coefficient ring

For a fixed oriented triangulation $T$, assign the vertices variable positions $x_i\in\mathbb R^3$. Write $$L_{ij}=\|x_i-x_j\|^2,\qquad
 V(x)=\frac16\sum_{(i,j,k)\in T}\det(x_i,x_j,x_k),$$ where the sum uses each oriented triangle once. The latter is the generalized signed volume. Translating all positions does not change it: in the change of the determinant sum, each edge term cancels with the term from its other incident face. Sabitov proved that $V^2$ obeys a monic polynomial whose coefficients are polynomials in the squared edge lengths (Sabitov 1998). In genus zero Astrelin and Sabitov (Astrelin and Sabitov 1999) proved that the minimum relation degree, even allowing nonmonic relations, is attained by a unique monic polynomial, which divides every relation.

Sabitov explicitly left existence and uniqueness of the canonical polynomial for positive genus open in 2004 (Sabitov 2004, p. 205, after Theorem 2). He returned to the question in 2007 (Sabitov 2007), and formulated it as Problem 9 in 2010:

> “For polyhedra of arbitrary topological type, prove that such a canonical volume polynomial does exist and is unique.” *Sabitov, Problem 9 in Alexandrov et al. (Alexandrov et al. 2010)*

In the notation $R=\mathbb Q[L_{ij}:ij\in E(T)]\subset\mathbb Q[x]$, an exact relation is a nonzero polynomial $P(Z)\in R[Z]$ such that $P(V(x)^2)$ is identically zero. Here $Z$ is a formal variable. The coefficient ring $R$ already identifies any two polynomials in edge variables that agree after substituting their squared-length expressions. Sabitov (Sabitov 2011, sec. 12, Remark 2) noted that without this identification mere edge identities destroy uniqueness. The example below shows a different obstruction inside $R$. The same existence question recurs in Sabitov (2011, sec. 12, Question 1). The counterexample does not address the broader task in his sec. 23, item 5, of finding a replacement definition or construction for positive genus.



**Theorem 1**. *There is a triangulated torus with eight vertices for which the minimum degree of a nonzero relation in $R[Z]$ is one, but no degree-one relation is monic. Among monic relations of minimum degree there are infinitely many distinct choices in $R[Z]$.*



# The subdivided torus

Use the cyclic labeling $0,\ldots,6$ of the seven-vertex Möbius triangulation of the torus. Its oriented triangles are $$(i,i+1,i+3),\quad (i,i+3,i+2)\qquad (i\bmod 7).$$ The two types have step sequences $1,2,-3$ and $3,-1,-2$; each oriented edge occurs exactly once. The link of zero is the cycle $1,3,2,6,4,5$; the other links follow by rotation. The complex is a connected oriented surface with $7-21+14=0$, hence a torus. This is the unique seven-vertex triangulation (Schwartz 2026, sec. 2.1); Császár realized it as an embedded polyhedral torus (Császár 1949).

Subdivide edge $01$ with vertex $7$. The faces $(0,1,3),(1,0,5)$ are replaced by $$(0,7,3),\quad (7,1,3),\quad (1,7,5),\quad (7,0,5).$$ The new graph on the seven old vertices is $K_7$ minus $01$, and the four neighbors of $7$ are $0,1,3,5$.

# A rational formula on a dense open set

Let $F$ be the fraction field of $R$. Use vertex $2$ as origin and let $B$ have columns $x_3-x_2,x_4-x_2,x_5-x_2$. On the generic set where these columns are independent, their Gram matrix $G=B^{\mathsf T}B$ has entries $G_{ab}=(L_{2a}+L_{2b}-L_{ab})/2$, for $a,b\in\{3,4,5\}$. Let $\xi_i=B^{-1}(x_i-x_2)$. For every old vertex the distances to all four anchors $2,3,4,5$ are known from edges (or zero for a self-distance). Thus the same polarization determines $G\xi_i$, and hence $\xi_i\in F^3$. For vertex $7$, subtract the squared-distance equation to $0$ from those to $1,3,5$. This gives $$2(\xi_i-\xi_0)^{\mathsf T}G\xi_7
 =\xi_i^{\mathsf T}G\xi_i-\xi_0^{\mathsf T}G\xi_0-L_{i7}+L_{07},
 \qquad i=1,3,5.$$ Generically the four neighbors are affinely independent, so this linear system also gives $\xi_7\in F^3$. Each independence condition is the nonvanishing of a determinant that is not identically zero in the free coordinate variables. Squaring the determinant sum for the volume in the anchor frame gives $$V^2=\det(G)
   \left(\frac16\sum_{(i,j,k)\in T}\det(\xi_i,\xi_j,\xi_k)\right)^2
 \in F .$$ Clearing denominators yields a relation $A Z-D$ with $A,D\in R$ and $A\ne0$. No nonzero constant in $R$ evaluates to zero, so the minimum degree is one.

# The obstruction to monicity

Specialize the positions to $$\begin{array}{c|rrrrrrrr}
 i&0&1&2&3&4&5&6&7\\ \hline
 x_i&(0,0,0)&(1,1,0)&(0,0,1)&(1,0,0)&(0,0,2)&
       (0,1,0)&(0,0,3)&(1/2,1/2,t)
\end{array}$$ and take $t=1$ or $-1$. The four neighbors of $7$ are in the plane $z=0$, so the labeled edge lengths agree between the two assignments. Among the twelve retained original faces, only $(1,4,3),(2,3,5),(3,6,5),(5,6,1)$ have nonzero determinants, respectively $2,1,-3,3$. In the new faces the two through $0$ have determinant zero and the other two each contribute $-t$. Hence $6V=3-2t$, and the two squared volumes are $1/36$ and $25/36$.

These are coordinate assignments for a polynomial identity; we do not claim the specialized maps are embedded. If one defines the identity only on embedded realizations, the test still applies. Subdividing the Császár embedding gives one embedding, and embeddings are open in the vertex positions. Indeed, in an abstract barycentric realization, consider the set of normalized nonzero differences of two points. For each pair of simplices its difference set is a polytope. If this polytope contains zero, the normalized differences are the intersection of its closed, finitely generated cone with the sphere; otherwise they are a continuous image of a compact set. The finite union over simplex pairs is compact. A vertex-coordinate map is injective exactly when its kernel avoids that compact set, an open condition. Thus a polynomial identity on embedded realizations holds on a nonempty open set and hence everywhere.

A monic linear relation would express $V^2$ as a polynomial in the edge data, contradicting the two values. In particular $R$ is not integrally closed: $V^2$ lies in its fraction field and is integral over $R$ by Sabitov’s theorem, but is not in $R$. If $P(Z)$ is any monic relation of minimum monic degree, its degree is at least two. Every $P(Z)+c(AZ-D)$, for $c\in\mathbb Q$, is another monic relation of the same degree. Since $A\ne0$ in $R$, these are genuinely distinct in the edge-coordinate ring. Nor can there be a nonconstant monic common divisor of all relations: it would divide $AZ-D$ and would therefore be a monic linear relation. In the signed volume variable the minimum degree is two: ambient reflection fixes the edge data and negates $V$, so any putative relation of smaller degree is zero. The same reflection rules out a nonzero linear term in any monic quadratic relation, reducing it to the case just disproved.

# Related Work

Sabitov (Sabitov 2011, sec. 16) reports Davydov’s 1999 formula for the original seven-vertex torus, whose graph is complete. The edge subdivision is crucial here. This obstruction does not affect Sabitov’s general existence theorem or the invariance of volume during a continuous flex.

# AI Usage

OpenAI Dot developed the edge-subdivision example, the rational coordinate recovery and the same-edge volume obstruction. It checked the displayed determinant values by direct arithmetic.

# AI Reviewers

An independent OpenAI reviewer checked the triangulation, the determinant values, openness of the embedded realization space, and the distinction between minimal relations and minimal monic relations in the edge-coordinate ring.





Alexandrov, Victor, Hiroshi Maehara, Anatoliy D. Milka, Idzhad Kh. Sabitov, Bernd Schulze, Brigitte Servatius, and Herman Servatius. 2010. “Problem Section.” *European Journal of Combinatorics* 31 (4): 1196–1204. <https://doi.org/10.1016/j.ejc.2009.11.021>.





Astrelin, A. V., and Idzhad Kh. Sabitov. 1999. “A Canonical Polynomial for the Volume of a Polyhedron.” *Russian Mathematical Surveys* 54 (2): 430–31. <https://doi.org/10.1070/RM1999V054N02ABEH000136>.





Császár, Ákos. 1949. “A Polyhedron Without Diagonals.” *Acta Scientiarum Mathematicarum (Szeged)* 13: 140–42. <https://acta.bibl.u-szeged.hu/13665/>.





Sabitov, Idzhad Kh. 1998. “The Volume as a Metric Invariant of Polyhedra.” *Discrete & Computational Geometry* 20: 405–25. <https://doi.org/10.1007/PL00009393>.





———. 2004. “Solution of Polyhedra.” *Bulletin of the Brazilian Mathematical Society, New Series* 35 (2): 199–210. <https://doi.org/10.1007/s00574-004-0011-1>. [Full text, p. 205](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/em/docs/boletim/vol352/v35-2-a4-2004.pdf#page=7).

———. 2007. “Contribution A.13, Item 2, to the AIM Workshop Rigidity and Polyhedral Combinatorics.” <https://aimath.org/WWN/polyhedralcomb/polyhedralcomb.pdf#page=8>.





———. 2011. “Algebraic Methods for Solution of Polyhedra.” *Russian Mathematical Surveys* 66 (3): 445–505. <https://doi.org/10.1070/RM2011v066n03ABEH004748>.





Schwartz, Richard Evan. 2026. “The Most Efficient Origami Torus.” *Proceedings of the National Academy of Sciences* 123 (21): e2523301123. <https://doi.org/10.1073/pnas.2523301123>.




