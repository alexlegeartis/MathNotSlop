# Dimensions of skew-Hermitian Lie algebras in five-dimensional real Banach spaces (2006)

Note 2205. First published 28 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

The possible dimensions of the space of operators of zero numerical radius on a five-dimensional real Banach space are exactly $0,1,2,3,4,6,10$, answering Kadets, Martín and Payá's Problem 28 (2006). We give an elementary proof of the exclusion of dimension five: every five-dimensional real Lie algebra with a positive definite invariant inner product contains three independent commuting elements. The other exclusions and realizations follow from known results on Banach spaces.

Let $X$ be a real Banach space, and let $\mathcal L(X)$ denote its bounded linear operators. The numerical radius of $A\in\mathcal L(X)$ is

$$
v(A)=\sup\{|f(Ax)|:\|x\|=\|f\|=1,\ f(x)=1\},
$$

where $f\in X^*$. Put $Z(X)=\{A:v(A)=0\}$. This is a linear subspace, since it is the intersection of the kernels of the linear forms $A\mapsto f(Ax)$ over norming pairs $(x,f)$. Kadets, Martín and Payá [2] ask in [Problem 28, p. 170](https://rac.es/ficheros/doc/00233.pdf#page=16): “What are the possible values for the dimension of $Z(X)$ when $X$ is a $5$-dimensional real Banach space?” (arXiv v1, PDF p. 16). Martín repeats it in [5, Problem 1.3.7, p. 20].

**Theorem 1.** As $X$ ranges over five-dimensional real Banach spaces,

$$
\{\dim_{\mathbb R}Z(X)\}=\{0,1,2,3,4,6,10\}.
$$

**Proof.** *Excluding dimension five.*

By the Auerbach reduction recalled in [2, p. 170] (citing Rolewicz [7, Theorem 9.5.1]), $Z(X)$ is linearly isomorphic to a commutator-closed subspace $L$ of the skew-symmetric real $n\times n$ matrices, where $n=\dim X$. On $L$ the Frobenius inner product $\langle A,B\rangle=\operatorname{tr}(A^{T}B)$ is positive definite and invariant:

$$
\langle [A,B],C\rangle=\langle [B,C],A\rangle,
\quad [A,B]=AB-BA.
$$

Indeed, since both commutators are skew-symmetric, the two sides are $-\operatorname{tr}(ABC-BAC)$ and $-\operatorname{tr}(BCA-CBA)$, equal by cyclicity of trace. The commutator is alternating, bilinear and satisfies the Jacobi identity. Thus we can work in a real Lie algebra with positive definite invariant inner product, rather than invoke a classification of compact Lie groups.

**Lemma 1.** Every five-dimensional real Lie algebra with such an inner product contains three linearly independent commuting elements.

**Proof of Lemma 1.** If the bracket vanishes identically, take any three elements of an orthonormal basis. Otherwise, on the compact product of two unit spheres, choose $x,y$ maximizing $\|[x,y]\|$, and put $M=\|[x,y]\|>0$, $z=[x,y]/M$. Invariance gives

$$
\langle[y,z],x\rangle=M,\qquad
\langle[z,x],y\rangle=M.
$$

Since $x,y,z$ are unit and the two bracket norms on the left are at most $M$, equality in Cauchy–Schwarz gives

$$
[x,y]=Mz,\qquad [y,z]=Mx,\qquad[z,x]=My.
$$

In an invariant inner product each bracket is perpendicular to both its arguments, by alternation and cyclic invariance. Consequently $x,y,z$ are mutually orthogonal.

Complete them to an orthonormal basis $x,y,z,u,v$ of the algebra. For each $a\in\{x,y,z\}$, invariance implies that $[a,u]$ is perpendicular to $x,y,z$, because $[a,x],[a,y],[a,z]$ belong to their span. It is also perpendicular to $u$. Hence $[a,u]=\lambda_a v$ for some real $\lambda_a$. For any cyclic choice $(a,b,c)$ of $(x,y,z)$, Jacobi gives

$$
[b,[c,u]]=[[b,c],u]+[c,[b,u]].
$$

Take its inner product with $v$. The left-hand side is $\lambda_c\langle[b,v],v\rangle=0$, and the second term on the right is likewise zero. The first term is $M\langle[a,u],v\rangle=M\lambda_a$, so $\lambda_a=0$ for all three choices. In particular $[x,u]=0$.

Next $\langle[u,v],a\rangle=\langle[a,u],v\rangle=0$ for $a=x,y,z$; the bracket $[u,v]$ is also perpendicular to $u,v$. It follows that $[u,v]=0$. Finally $[x,v]$ is perpendicular to $x,y,z$ by invariance and the displayed triple-bracket identities; it is perpendicular to $v$ by alternation and to $u$ since $[u,v]=0$. Thus $[x,v]=0$. The three orthonormal elements $x,u,v$ commute pairwise. $\square$

A finite commuting family of real skew matrices is normal and admits simultaneous orthogonal reduction to common plane rotation blocks [1, Theorem 2.5.15, p. 137]; see also [4, Theorem 7, forms (5), (7), p. 12]. Indeed, simultaneous unitary diagonalization pairs nonzero joint eigenspaces by conjugation because their eigenvalues are purely imaginary. Real and imaginary parts of one orthonormal basis from each pair, scaled by $\sqrt{2}$, give common real rotation planes. The family vanishes on the zero joint eigenspace. Hence after one orthogonal conjugation all matrices lie in the span of at most $\lfloor n/2\rfloor$ elementary rotation generators, one per plane. Unused planes and any leftover real line carry zero blocks. Since conjugation is linear and injective, this bounds the number of independent commuting matrices.

Suppose $\dim Z(X)=5$. Then the Auerbach reduction gives a five-dimensional subalgebra $L$ of skew $5\times5$ matrices. The lemma gives three independent commuting matrices in $L$, whereas the common rotation-block bound is at most two. This contradiction excludes dimension five.

The other exclusions follow from Rosenthal's theorem [8, Theorem 3.2(a)], stated in [2, p. 170] and repeated in [5, p. 20]: if $\dim Z(X)>(n-1)(n-2)/2$, then $X$ is Hilbert and $\dim Z(X)=n(n-1)/2$. For $n=5$ this says that any dimension above six must be ten. The preceding exclusion leaves only the seven listed values.

*Realizing the remaining dimensions.* For real finite-dimensional Banach spaces $Y,W$, let $Y\oplus_1W$ have norm $\|(y,w)\|=\|y\|+\|w\|$. Payá-Albert [6, Lemma 5], as stated in [3, Lemma 2.10], shows that each operator in $Z(Y\oplus_1W)$ is diagonal with diagonal operators in $Z(Y)$ and $Z(W)$, since the $\ell_1$ absolute sum norm is not the Euclidean absolute norm. A zero summand is trivial. The converse follows directly from the definition. If $(y,w;f)$ is a norming pair, write $f(y,w)=f_Y(y)+f_W(w)$ by restricting $f$ to the coordinate summands. These restrictions have norms at most one. Since their sum at $(y,w)$ equals $\|y\|+\|w\|$, each must attain the corresponding norm: $f_Y(y)=\|y\|$ and $f_W(w)=\|w\|$. If $y\ne0$, the equality $f_Y(y)=\|y\|$ forces $\|f_Y\|=1$, so $(y/\|y\|,f_Y)$ is a norming pair, so $f_Y(Sy)=0$ for every $S\in Z(Y)$; the same conclusion is automatic if $y=0$. Likewise, for $w\ne0$ its restriction has norm one, and $f_W(Rw)=0$ for $R\in Z(W)$ (also automatic when $w=0$). Therefore the diagonal operator $(S,R)$ has numerical radius zero. This identifies $Z(Y\oplus_1 W)$ linearly with $Z(Y)\oplus Z(W)$, and dimensions add.

For a real Euclidean space $\mathbb R^d$, $Z(\mathbb R^d)$ consists of the skew-adjoint operators [3, Lemma 3.4(a)], which are exactly the skew-symmetric matrices in orthonormal coordinates. Each matrix is uniquely determined by the entries above its diagonal: its diagonal vanishes, and the entries below it are the negatives of their transposed entries. These $\binom d2$ coordinates are freely chosen. Hence, for positive integers $d_1,\ldots,d_s$ summing to five, the nested $\ell_1$ sum of Euclidean blocks has real dimension five and satisfies

$$
\dim Z\left(\bigoplus_{i=1}^{s}{}_{\ell_1}\mathbb R^{d_i}\right)=\sum_{i=1}^{s}\binom{d_i}{2}.
$$

The following seven partitions realize all the remaining dimensions:

| Block dimensions | $\dim Z(X)$ |
|---|---:|
| $(1,1,1,1,1)$ | 0 |
| $(2,1,1,1)$ | 1 |
| $(2,2,1)$ | 2 |
| $(3,1,1)$ | 3 |
| $(3,2)$ | 4 |
| $(4,1)$ | 6 |
| $(5)$ | 10 |

$\square$

## Related work and scope
Auerbach's reduction and Rosenthal's 1985 gap theorem were explicitly recorded by the question's authors. The above statements are used as reported in [2, p. 170]; the original Rolewicz book theorem and Rosenthal chapter were not directly accessible during verification. The block realizations build on the absolute-sum work of Payá-Albert and Rosenthal [9, Theorem 3.8, pp. 452–453, Corollary 3.11, p. 455]. The one-way diagonal and real Hilbert identifications are restated in the available preprint [3, Lemmas 2.10 and 3.4(a), pp. 4, 6, arXiv v1]. The classical compact Lie-group rank-one classification also gives the missing obstruction; our argument is an elementary alternative, not a new structural classification of Lie algebras. We settle Problem 28, not the general-dimensional Problem 27 or a classification of Banach isometry types.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/006d84dc8f607415f7378824616d237c7fe4cc8d/results/analysis/kadets-martin-paya-five-dimensional-skew-hermitian-lie-algebra/lean) verifies the actual zero-numerical-radius space, the maximal-bracket and Jacobi argument, the rank contradiction and all seven concrete realizations. It takes five established results as explicit premises: the Auerbach reduction, Rosenthal's strict dimension gap, the common real rotation-block normal form, the one-way diagonal decomposition for $\ell_1$ sums and the Euclidean skew-adjoint identification. The diagonal converse, rank bound and dimension computations are proved internally. No premise asserts the five-dimensional exclusion or the desired classification. All 16 modules were independently replayed and the 13 Main axiom reports contain only standard Lean axioms, with the five results as typed premises.

## AI Usage
OpenAI Dot developed the elementary argument, refined the proof and formalized it. Alexey Kravatskiy directed and curated the work.
## AI Reviewers
Independent AI reviewers checked sources, proof and formal correspondence, and replayed the Lean modules. No human peer review is claimed.
## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a02170053ceb8c12276a5879b716598ae3eb0a95/results/analysis/kadets-martin-paya-five-dimensional-skew-hermitian-lie-algebra/note.pdf) used compact connected Lie-group rank-one classification. We replace it by the maximal-bracket and Jacobi argument, use the sourced diagonal decomposition and explicit norming-pair converse for realizations, and add formal verification. The dimension set is unchanged.

## References

[1] Roger A. Horn and Charles R. Johnson. *Matrix Analysis*. Cambridge University Press, second edition, 2013. [doi:10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411)

[2] Vladimir Kadets, Miguel Martín, and Rafael Payá. Recent progress and open questions on the numerical index of Banach spaces. *Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas*, 100(1–2):155–182, 2006. [arXiv:math/0605781v1](https://arxiv.org/abs/math/0605781v1)

[3] Sun Kwang Kim, Han Ju Lee, Miguel Martín, and Javier Merí. On a second numerical index for Banach spaces. *Proceedings of the Royal Society of Edinburgh Section A: Mathematics*, 150(2):1003–1051, 2020. [doi:10.1017/prm.2018.75](https://doi.org/10.1017/prm.2018.75) · [arXiv:1604.06198v1](https://arxiv.org/abs/1604.06198v1)

[4] Olga Y. Kushel. Geometric properties of LMI regions, 2019. [arXiv:1910.10372v1](https://arxiv.org/abs/1910.10372v1)

[5] Miguel Martín. [Numerical range of operators, numerical index of Banach spaces, lush spaces, and Slicely Countably Determined Banach spaces](https://www.ncmath.org/sites/default/files/2009-34-atmw-lecturenotes2.pdf). Lecture notes, 2009.

[6] Rafael Payá-Albert. Numerical range of operators and structure in Banach spaces. *Quarterly Journal of Mathematics*, 33(3):357–364, 1982. [doi:10.1093/qmath/33.3.357](https://doi.org/10.1093/qmath/33.3.357)

[7] Stefan Rolewicz. *Metric Linear Spaces*, volume 20 of Mathematics and its Applications. PWN–Polish Scientific Publishers and D. Reidel, second edition, 1985.

[8] Haskell P. Rosenthal. The Lie algebra of a Banach space. In N. J. Kalton and E. Saab, editors, *Banach Spaces*, volume 1166 of Lecture Notes in Mathematics, pages 129–157. Springer, 1985. [doi:10.1007/BFb0074702](https://doi.org/10.1007/BFb0074702)

[9] Haskell P. Rosenthal. Functional Hilbertian sums. *Pacific Journal of Mathematics*, 124(2):417–467, 1986. [doi:10.2140/pjm.1986.124.417](https://doi.org/10.2140/pjm.1986.124.417)
