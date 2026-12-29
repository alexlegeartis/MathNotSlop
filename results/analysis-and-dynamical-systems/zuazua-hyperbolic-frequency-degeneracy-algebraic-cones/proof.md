# Algebraic Cones as Frequency Degeneracy Sets of Symmetric Hyperbolic Systems (2009)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

# Original question
For a constant-coefficient symmetric hyperbolic system

$$
  \partial_t U+\sum_{j=1}^m A_j\partial_j U+BU=0,
  \qquad A_j=A_j^{\mathsf T},\qquad
  B=\begin{pmatrix}0&0\\0&D\end{pmatrix},
$$

the conservative block and dissipative block are both nonempty, and $v^{\mathsf T}Dv>0$ for each nonzero vector $v$ in the dissipative block. Enrique Zuazua asks:
> Characterize and classify, in terms of $(A,B)$, the possible sets of degeneracy $\mathcal D$.
>
> *Zuazua, Open Problem #3.1, PDF p. 37, October 2009 [Zuazua (2009)](https://paginaspersonales.deusto.es/enrique.zuazua/documentos_public/archivos/dissemination/ihp-open-problems20091015EZ.pdf#page=37); repeated in April 2020, PDF p. 66 [Zuazua (2020)](https://paginaspersonales.deusto.es/enrique.zuazua/documentos_public/archivos/courses/studON-course/26.Openproblems/26.Openproblems.pdf#page=66).*

Write $n$ for the total state dimension and $A(\xi)=\sum_{j=1}^m\xi_jA_j$, for $\xi\in\mathbb R^m$. The intended degeneracy set is

$$
 \mathcal D(A,B)=
 \left\{\xi\in\mathbb R^m:
 \operatorname{rank}
 \begin{pmatrix}
 B\\ BA(\xi)\\ \vdots\\ BA(\xi)^{n-1}
 \end{pmatrix}<n\right\}.
$$

The two slide versions print the blocks horizontally. With that literal concatenation the rank would always equal $\operatorname{rank} B$, since every column of $BA(\xi)^k$ lies in the image of $B$. The preceding quadratic expression in the slides, the eigenvector definition in Beauchard and Zuazua [Beauchard and Zuazua (2011)](https://doi.org/10.1007/s00205-010-0321-y), Eq. (15), and the vertical matrix in Ottaviani and Sturmfels [Ottaviani and Sturmfels (2013)](https://arxiv.org/pdf/1012.1016v1#page=3), Eq. (1.1) specify the nontrivial intended criterion.

# Classification and explicit realization
**Theorem.** Fix $m\ge1$. As the finite positive sizes of the two state blocks and the real matrices above vary, the sets $\mathcal D(A,B)$ are precisely the real algebraic subsets of $\mathbb R^m$ containing $0$ and invariant under multiplication by every real scalar.

**Necessity and the eigenvector criterion.**
For a fixed $\xi$, put $A=A(\xi)$ and

$$
  S=\bigcap_{k=0}^{n-1}\ker(BA^k).
$$

Cayley–Hamilton implies $AS\subseteq S$. Since $A$ is real symmetric, if $S\ne\{0\}$ then its restriction to $S$ has a nonzero real eigenvector. The converse follows by applying $BA^k$ to an eigenvector in $\ker B$. Thus

$$
 \xi\in\mathcal D(A,B)
 \quad\Longleftrightarrow\quad
 \ker B \text{ contains a nonzero eigenvector of }A(\xi).
 \tag{1}
$$

The minors of the stacked matrix give homogeneous polynomial equations: all entries in a row from $BA(\xi)^k$ are homogeneous of degree $k$, and each determinant has total degree equal to the sum of its selected row degrees. At $\xi=0$ the rank equals that of $B$, which is less than $n$. This proves the necessity, already established in [Beauchard and Zuazua (2011)](https://doi.org/10.1007/s00205-010-0321-y), Proposition 2.

**A single homogeneous equation.**
Let $C\subseteq\mathbb R^m$ be a real algebraic cone containing $0$. If a polynomial vanishes on $C$, so do its homogeneous components, by evaluating it at $t x$ for $x\in C$ and all real $t$. Hence $C$ is the common zero set of finitely many homogeneous polynomials $p_i$ of positive degrees $d_i$. Put $b=\max_i d_i$ and

$$
  p(x)=\sum_i p_i(x)^2\left(\sum_{j=1}^m x_j^2\right)^{b-d_i}.
$$

Its zero set is exactly $C$, including at the origin. The polynomial $p$ is homogeneous of degree $d=2b\ge2$. For $C=\mathbb R^m$, take $p=0$ as a homogeneous form of degree two.

**A rectangular linear pencil.**
Put $r=d-1$ and let $I_s=\{\alpha\in\mathbb Z_{\ge0}^m:|\alpha|=s\}$. Introduce $N=\binom{m+d-2}{d-1}$ coordinates $y_\alpha$, indexed by $\alpha\in I_r$, and write $e_i$ for the $i$-th unit multiindex. Define a matrix $T(x)$ by its rows

$$
 x_i y_{\beta+e_j}-x_j y_{\beta+e_i},
 \qquad \beta\in I_{r-1},\quad 1\le i<j\le m.
$$

At every $x\ne0$,

$$
 \ker T(x)=\mathbb R Y(x),
 \qquad Y(x)=(x^\alpha)_{\alpha\in I_r}.
 \tag{2}
$$

Indeed $Y(x)$ belongs to the kernel and is nonzero. Choose $k$ with $x_k\ne0$. For $\alpha_j>0$ and $j\ne k$, the equations give

$$
 y_\alpha=\frac{x_j}{x_k} y_{\alpha-e_j+e_k}.
$$

Moving all the exponents to coordinate $k$ yields

$$
 y_\alpha=\frac{y_{re_k}}{x_k^r}x^\alpha.
$$

This argument divides only by $x_k$, so it holds also when other coordinates vanish. If $m=1$, there are no consistency equations and $N=1$, so $(2)$ is immediate.

Write $p(x)=\sum_{|\gamma|=d}c_\gamma x^\gamma$ and append to $T(x)$ the row

$$
 F(x,y)=\frac{1}{d}\sum_{i=1}^m\sum_{\alpha\in I_r}
       (\alpha_i+1)c_{\alpha+e_i}x_i y_\alpha.
$$

Evaluation at $Y(x)$ gives $p(x)$: the coefficient accumulated for $x^\gamma$ is $c_\gamma\sum_i\gamma_i/d=c_\gamma$. Denote the resulting pencil by $L(x)$. All its entries are linear homogeneous functions of $x$, and its row count is

$$
 M=1+\binom{m}{2}\binom{m+d-3}{d-2}.
$$

At a nonzero frequency the kernel is the line $\mathbb RY(x)$ if $p(x)=0$, and is zero otherwise. At $x=0$ the matrix vanishes and its kernel is $\mathbb R^N$. Thus

$$
   \{x:\operatorname{rank}L(x)<N\}=C.
   \tag{3}
$$

**Symmetric hyperbolic realization.**
Write $L(x)=\sum_{j=1}^m x_j L_j$ and define matrices on $\mathbb R^N\oplus\mathbb R^M$ by

$$
  A_j=\begin{pmatrix}0&L_j^{\mathsf T}\\L_j&0\end{pmatrix},
  \qquad B=\begin{pmatrix}0&0\\0&I_M\end{pmatrix}.
$$

Both $M,N$ are positive. A vector in $\ker B$ is of the form $(y,0)$, and $A(x)(y,0)=(0,L(x)y)$. Therefore a nonzero vector $(y,0)$ is an eigenvector exactly when $L(x)y=0$, in which case its eigenvalue is zero. By $(1)$ and $(3)$, $\mathcal D(A,B)=C$. $\square$

For example, the cone $x_1^2+x_2^2-x_3^2=0$ can be realized using a $4\times3$ pencil: three rows $x_i y_j-x_j y_i$ and the additional row $x_1y_1+x_2y_2-x_3y_3$. This gives a seven-component partially dissipative system. Both $\{0\}$ and $\mathbb R^m$ are included in the theorem. If the conservative block is allowed to be empty, the first block $B$ already has full rank, giving the additional possibility $\mathcal D=\varnothing$. This case lies outside the partially dissipative setting of the question.

# Related Work
Beauchard and Zuazua's Proposition 2 [Beauchard and Zuazua (2011)](https://doi.org/10.1007/s00205-010-0321-y) proves the algebraic and scaling necessity and gives examples of nonlinear degeneracy cones. Ottaviani and Sturmfels [Ottaviani and Sturmfels (2013)](https://arxiv.org/pdf/1012.1016v1#page=3) study the ambient Kalman variety and its reduced rank matrix, explicitly relating their work to this problem. These results do not require the monomial lifting used in the converse above.

There is also a classical general-algebraic route to the linear-pencil step. By the introductory proposition of Eisenbud and Goto [Eisenbud and Goto (1984)](https://doi.org/10.1016/0021-8693(84)90092-9), p. 89, a sufficiently high truncation of a finitely generated graded module admits a linear free resolution. For a cone $C\ne\{0\}$, take such a truncation of $\mathbb R[x_1,\ldots,x_m]/I(C)$, where $I(C)$ is the ideal of polynomials vanishing on $C$. Its support off the origin is $C\setminus\{0\}$. A linear presentation, followed by transposition, gives a linear pencil with deficient column rank at exactly these nonzero points: the cokernel of the presentation remains nonzero upon reduction to the residue field at a point of its support by Nakayama's lemma. The cone $\{0\}$ is handled directly by the pencil with one column $(x_1,\ldots,x_m)^{\mathsf T}$. Linear determinantal presentations in sufficiently ample projective embeddings are studied more generally in [Sidman and Smith (2011)](https://doi.org/10.2140/ant.2011.5.1041). We do not claim new general determinantal theory.

The explicit construction here gives a direct realization in the original differential-equation setting, a dimension bound in terms of the defining degree and $m$, and a one-dimensional kernel at every nonzero point of the prescribed cone. The state dimensions are allowed to vary. No minimal dimension formula, classification with prescribed state block sizes, or solution of Open Problems #3.2–3.4 is asserted.

# AI Usage
OpenAI Dot developed the explicit monomial pencil and its symmetric off-diagonal realization and checked the primary sources and relevant literature.
# AI Reviewers
A separate OpenAI Dot reviewer independently checked the original problem's intended rank criterion, the homogeneous polynomial reduction, the consistency relations including zero coordinates, the final row and state-space realization, and the prior literature. The reviewer identified the classical Eisenbud–Goto linear-presentation route, which is credited above. No proof assistant was used.

# References

Zuazua, Enrique. 2009. *[Some Open Problems in PDE Control](https://paginaspersonales.deusto.es/enrique.zuazua/documentos_public/archivos/dissemination/ihp-open-problems20091015EZ.pdf).* Lecture slides, Institut Henri Poincaré, Paris, October.

Zuazua, Enrique. 2020. *[Open Problems in PDE Control](https://paginaspersonales.deusto.es/enrique.zuazua/documentos_public/archivos/courses/studON-course/26.Openproblems/26.Openproblems.pdf).* Lecture slides, April 13.

Beauchard, Karine, and Enrique Zuazua. 2011. “Large Time Asymptotics for Partially Dissipative Hyperbolic Systems.” *Archive for Rational Mechanics and Analysis* 199:177–227. [doi:10.1007/s00205-010-0321-y](https://doi.org/10.1007/s00205-010-0321-y).

Ottaviani, Giorgio, and Bernd Sturmfels. 2013. “Matrices with Eigenvectors in a Given Subspace.” *Proceedings of the American Mathematical Society* 141:1219–1232. [doi:10.1090/S0002-9939-2012-11404-2](https://doi.org/10.1090/S0002-9939-2012-11404-2), [arXiv:1012.1016v1](https://arxiv.org/abs/1012.1016v1).

Eisenbud, David, and Shiro Goto. 1984. “Linear Free Resolutions and Minimal Multiplicity.” *Journal of Algebra* 88:89–133. [doi:10.1016/0021-8693(84)90092-9](https://doi.org/10.1016/0021-8693(84)90092-9).

Sidman, Jessica, and Gregory G. Smith. 2011. “Linear Determinantal Equations for All Projective Schemes.” *Algebra & Number Theory* 5 (8):1041–1061. [doi:10.2140/ant.2011.5.1041](https://doi.org/10.2140/ant.2011.5.1041), [arXiv:0910.2424](https://arxiv.org/abs/0910.2424).
