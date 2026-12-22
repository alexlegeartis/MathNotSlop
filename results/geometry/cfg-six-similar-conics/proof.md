# The question

The first question in Problem A33 of *Unsolved Problems in Geometry* asks if, for six planar points not on a common conic, the conics through their six five-point subsets can all be similar (Croft, Falconer, and Guy 1991, 43). Similarity here may include reflection and an arbitrary nonzero change of scale. This is stronger than the older question about congruence, posed by J. J. Schäffer on behalf of A. van de Ven (Schäffer 1962, Problem 43, p. 65). We include degenerate conics wherever the defining polynomial is quadratic.



**Theorem 1**. *Let $p_1,\ldots,p_6$ be distinct planar points not on a common conic. The six conics determined by their five-point subsets cannot all be similar.*



# The proof

Evaluation at the $p_i=(x_i,y_i)$ is an isomorphism from the six-dimensional space of polynomials of degree at most two to $\mathbb R^6$. In fact, a nonzero polynomial in its kernel would give a common conic: even an affine-linear one could be multiplied by a linear polynomial. Let $P_i$ be the interpolation polynomial with $P_i(p_j)=\delta_{ij}$. The polynomials vanishing at all points except possibly $p_i$ are exactly the multiples of $P_i$. No four of the original points are collinear, since their line and a line through the other two would give a common conic. In particular $P_i$ is quadratic.

Write $a_i x^2+b_i xy+c_i y^2$ for the leading part of $P_i$. Let $A$ and $Q$ have rows $(1,x_i,y_i)$ and $(a_i,b_i,c_i)$, respectively. Interpolating $1,x,y$ and taking their degree-two parts gives $A^\top Q=0$. The leading-part map is surjective, so $Q$ has rank three; therefore its column space is $\ker A^\top$. This is a Gale transform of the six original projective points.



**Lemma 1**. *If two real $6$-by-$3$ matrices of rank three have orthogonal column spaces, their row configurations satisfy the same conic-existence test: one is annihilated by a nonzero homogeneous quadratic if and only if the other is.*



*Proof.* Permute the rows and change the column bases independently so that the matrices are $$\begin{pmatrix}I\\E\end{pmatrix},
  \qquad
  \begin{pmatrix}-E^\top\\I\end{pmatrix}.$$ Indeed, an independent triple in the first matrix can be made the top identity block, and the displayed second matrix is a basis for its orthogonal complement. Evaluate the six degree-two monomials, in the order $X^2,Y^2,Z^2,YZ,ZX,XY$, on the six rows. The three identity rows in either evaluation matrix reduce its singularity test to a $3$-by-$3$ determinant formed by the three mixed products on each row of $E$ or $E^\top$. The leading minus signs disappear in degree two. If every entry of $E$ is nonzero, the mixed-product determinant for $E$ is $$\left(\prod_{r,s}E_{rs}\right)
   \det\left((1/E_{rs})_{r,s}\right),$$ since each row is its three-entry product times the row of entrywise reciprocals. The expression is unchanged by transpose. The two polynomial determinants are therefore equal also when entries vanish, by continuity. This proves the equivalence. $\square$

For a nonzero binary quadratic form define $$h(a,b,c)=\frac{(a+c)^2}{(a+c)^2+(a-c)^2+b^2}.$$ The two squared terms in the denominator are the squared trace and squared eigenvalue gap of the symmetric matrix of the form. Their ratio is invariant under orthogonal conjugation and under nonzero scalar multiples, so $h$ is a similarity invariant of the leading part of a conic equation. To see directly that it applies to the present conics even when degenerate, a similarity carrying $Z(P_i)$ to $Z(P_j)$ carries the equation for $P_i$ to a nonzero degree-two polynomial vanishing at the five points defining $P_j$. That polynomial must be a scalar multiple of $P_j$.

If the conics were all similar, the six rows of $Q$ would have the same value $h_0$. They would all satisfy the single homogeneous quadratic $$(1-h_0)(a+c)^2-h_0\bigl((a-c)^2+b^2\bigr)=0.$$ It is nonzero, including when $h_0=0$ or $1$. The lemma would put the rows of $A$ on a common homogeneous conic. Dehomogenizing with first coordinate one gives a nonzero degree-at-most-two polynomial through the six original points, a contradiction.

# Related work

The conic property of a six-point Gale transform is classical (Eisenbud and Popescu 2000); the lemma gives an elementary determinant proof for the precise form used here. The contribution is to pair this conic criterion with the Euclidean invariant of the interpolation conics. The 1962 source explicitly asks for congruence, and its editorial update credits van Vollenhoven with excluding congruent ellipses (Schäffer 1962, 85). Croft, Falconer, and Guy also cite Olson (Olson 1974) among earlier congruence results and retain similarity as the question (Croft, Falconer, and Guy 1991, 43). The bibliographic record and the book’s account of Olson were checked; the full Olson text was not consulted. The separate Reznick question later in A33 concerns infinite sets and is not addressed here.

# AI Usage

OpenAI Dot developed the interpolation proof, selected the similarity invariant, and derived the determinant proof of the Gale step. No computer certificate or formal proof software was used.

# AI Reviewers

An independent OpenAI reviewer checked the primary question’s scope, the interpolation and similarity steps, and the determinant argument, including zero and degenerate cases.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. New York: Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Eisenbud, David, and Sorin Popescu. 2000. “The Projective Geometry of the Gale Transform.” *Journal of Algebra* 230: 127–73. <https://doi.org/10.1006/jabr.1999.7940>.





Olson, Roy C. 1974. “On the Six Conics Problem.” *Discrete Mathematics* 10: 279–300. <https://doi.org/10.1016/0012-365X(74)90124-1>.





Schäffer, J. J. 1962. “Aufgabe 43.” Elemente der Mathematik 17, p. 65. <https://www.e-periodica.ch/download/edm-001:1962:17/ocr-fulltext>.




