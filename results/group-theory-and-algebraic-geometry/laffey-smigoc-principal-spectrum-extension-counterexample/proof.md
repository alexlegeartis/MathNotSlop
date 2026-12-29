# Failure of principal-spectrum extension for nonnegative matrices (2007)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Abstract

The spectrum of a principal submatrix of an irreducible nonnegative symmetric matrix can be extended to a symmetrically realizable list, although the corresponding extension of the full spectrum cannot be realized by any nonnegative matrix. An explicit four-dimensional matrix and a five-element extension give such a counterexample, even when the Perron eigenvalue of the extended principal list belongs to the original principal spectrum. This answers Problems 1 and 2 of Laffey and Šmigoc.

## Original question

A list of complex numbers is *realizable* if it is the spectrum of an entrywise nonnegative real matrix, and *symmetrically realizable* if such a matrix can be chosen symmetric. Lists and their unions count algebraic multiplicities. Laffey and Šmigoc consider an irreducible nonnegative matrix with spectrum $(\lambda_1,\ldots,\lambda_n)$ and a principal submatrix with spectrum $(\mu_1,\ldots,\mu_k)$. Assume $(\mu_1,\ldots,\mu_k,\nu_1,\ldots,\nu_s)$ is realizable. Their article was released online on 20 August 2007 and printed in 2008.

> Problem 1: “Is then the list $(\lambda_1,\ldots,\lambda_n,\nu_1,\ldots,\nu_s)$ realizable?”
>
> Problem 2 (with the original matrix symmetric): “Is then the list $(\lambda_1,\ldots,\lambda_n,\nu_1,\ldots,\nu_s)$ symmetrically realizable?”

[Laffey–Šmigoc, p. 237, Problems 1 and 2](https://doi.org/10.1016/j.laa.2007.06.029). The printed second question does not require the auxiliary list to be symmetrically realizable. The example below has a symmetric auxiliary realization; it also satisfies the Perron-root compatibility suggested by the original discussion of the $k=1$ case.

## Theorem

There exist spectra $\lambda,\mu$ of an irreducible nonnegative symmetric matrix and a proper principal submatrix, respectively, and a real list $\nu$ such that $\mu\cup\nu$ is symmetrically realizable with its Perron root in $\mu$, but $\lambda\cup\nu$ is not realizable.

### Proof

Set
$$
B=\begin{pmatrix}5&1\\1&5\end{pmatrix},\qquad
A=\begin{pmatrix}0&B\\B&0\end{pmatrix},
$$
where the zero blocks are $2\times2$. The support graph of $A$ is connected, hence $A$ is irreducible. Since $B$ has eigenvalues $6,4$ and each eigenvector $v$ gives eigenvectors $(v,\pm v)$ of $A$ with opposite eigenvalues, its spectrum is $\lambda=(6,4,-4,-6)$. On the first three coordinates the principal submatrix is
$$
\begin{pmatrix}0&0&5\\0&0&1\\5&1&0\end{pmatrix}.
$$
Its characteristic polynomial is $x(x^2-26)$ and its spectrum is $\mu=(\sqrt{26},0,-\sqrt{26})$. Take $\nu=(10/3,8/3,-2,-2,-2)$.

#### Realizability of the extended principal spectrum

The original Example 15 already gives a symmetric nonnegative realization of $\nu\cup(0)$. To make the example explicit, put $a=\sqrt{8/3}$ and $b=4/3$. The four-dimensional matrix of Example 15, with coordinates reordered, is
$$
C=\begin{pmatrix}2&a&0&0\\a&0&b&0\\0&b&0&a\\0&0&a&2\end{pmatrix}.
$$
Coordinate reversal commutes with $C$. On the symmetric and antisymmetric subspaces the matrices in the orthonormal paired-coordinate bases are respectively
$$
\begin{pmatrix}2&a\\a&b\end{pmatrix},
\qquad \begin{pmatrix}2&a\\a&-b\end{pmatrix}.
$$
The first has trace $10/3$ and determinant zero, the second trace $2/3$ and determinant $-16/3$. Their spectra are $(10/3,0)$ and $(8/3,-2)$.

With $c=a/\sqrt2=2/\sqrt3$, define
$$
D=\begin{pmatrix}
0&2&c&0&0&0\\
2&0&c&0&0&0\\
c&c&0&b&0&0\\
0&0&b&0&c&c\\
0&0&0&c&0&2\\
0&0&0&c&2&0
\end{pmatrix}.
$$
On the span of $(e_1+e_2)/\sqrt2,e_3,e_4,(e_5+e_6)/\sqrt2$, where $e_i$ are the standard unit vectors, $D$ acts as $C$. The two complementary pair differences are eigenvectors with eigenvalue $-2$. Hence $D$ has spectrum $\nu\cup(0)$. It is symmetric and nonnegative. Its direct sum with
$$
\begin{pmatrix}0&\sqrt{26}\\\sqrt{26}&0\end{pmatrix}
$$
realizes $\mu\cup\nu$ symmetrically, with spectral radius $\sqrt{26}>10/3$.

#### Nonrealizability of the extended full spectrum

First, $\nu$ itself is not realizable. For a list $\eta$ write $s_j(\eta)=\sum_{\alpha\in\eta}\alpha^j$. The main theorem of [Laffey and Meehan (1998), p. 119](https://emis.de/ft/34223#page=1) states that for a nonnegative matrix of odd order $m$ and trace zero, $s_2^2\le(m-1)s_4$. For $\nu$,
$$
s_1=0,\qquad s_2=\frac{272}{9},\qquad
s_4=\frac{17984}{81},\qquad
4s_4-s_2^2=-\frac{2048}{81}<0.
$$
Thus no nonnegative $5\times5$ matrix has spectrum $\nu$.

Suppose a nonnegative matrix $M$ realizes $\lambda\cup\nu$. A simultaneous permutation of rows and columns puts $M$ in block upper triangular form with irreducible nonnegative diagonal blocks, allowing singleton zero blocks. Their spectra partition $\lambda\cup\nu$.

We use the classical Perron–Frobenius fact that if an irreducible nonnegative matrix $F$ of spectral radius $r>0$ has eigenvalue $-r$, its spectrum is symmetric under negation. Indeed, take a real nonzero eigenvector $y$ for $-r$. The inequality $F|y|\ge r|y|$ holds componentwise, and equality follows by multiplying by the positive left Perron vector. Thus $|y|$ is a positive Perron vector. Equality in the triangle inequality in each row implies that $F_{ij}>0$ only when $y_i,y_j$ have opposite signs. The diagonal matrix with entries $\operatorname{sgn}(y_i)$ therefore conjugates $F$ to $-F$, giving sign symmetry of eigenvalues with their algebraic multiplicities.

The irreducible block containing $-6$ must have spectral radius $6$ and consequently includes $6$. Its spectrum cannot contain any member of $\nu$, since none has its negative in the entire supplied list. The block thus contains either $\{6,-6\}$ alone or also $\{4,-4\}$. In the first case, remove this diagonal block and inspect the block containing $-4$; its spectral radius is now $4$ because all members of $\nu$ have modulus less than $4$. The same argument shows that this block contains just $\{4,-4\}$.

In either case the direct sum of the remaining diagonal blocks has spectrum precisely $\nu$, contradicting the preceding nonrealizability result. Both original extension questions are answered negatively. $\square$

## Related Work

The padded list $\nu\cup(0)$ is known from [Laffey–Šmigoc, Example 15, pp. 236–237](https://doi.org/10.1016/j.laa.2007.06.029). The explicit matrix $D$ records that construction. The obstruction to the unpadded list is the odd-order trace inequality of Laffey and Meehan (1998), not a new inverse eigenvalue criterion. Laffey and Meehan subsequently characterized trace-zero spectra of order five ([1999](https://doi.org/10.1016/S0024-3795(99)00099-3)).

The later paper of [Laffey–Šmigoc (2008), p. 336 and Theorem 2.1](https://emis.de/ft/34572#page=4), investigates the same five-element family with varying numbers of appended zeros. [Cronin–Laffey (2018), Proposition 1 in the preprint](https://arxiv.org/pdf/1701.08651v1#page=6), characterize diagonalizable realizability of $(3+t,3-t,-2,-2,-2)$ by $t\ge1$. More recently [Soto–Salas–Villagra (2025)](https://doi.org/10.1515/spma-2025-0046) study universal realizability for lists whose non-Perron eigenvalues lie in the closed left half-plane. These results address spectral padding, diagonalizability or possible Jordan forms, not fixed-size extension from a principal submatrix. The additional step here is to use the paired peripheral eigenvalues $6,-6$ and $4,-4$ to force the old obstruction to survive in the larger list. We do not claim general inverse eigenvalue criteria.

## AI Usage

OpenAI Dot developed the counterexample, proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original questions, mathematical proof and scoped priority evidence.

## References

- T. J. Laffey and H. Šmigoc, *Spectra of principal submatrices of nonnegative matrices*, Linear Algebra and its Applications 428 (2008), 230–238, [DOI:10.1016/j.laa.2007.06.029](https://doi.org/10.1016/j.laa.2007.06.029).
- T. J. Laffey and E. Meehan, *A refinement of an inequality of Johnson, Loewy and London on nonnegative matrices and some applications*, Electronic Journal of Linear Algebra 3 (1998), 119–128, [DOI:10.13001/1081-3810.1018](https://doi.org/10.13001/1081-3810.1018).
- T. J. Laffey and E. Meehan, *A characterization of trace zero nonnegative 5 × 5 matrices*, Linear Algebra and its Applications 302–303 (1999), 295–302, [DOI:10.1016/S0024-3795(99)00099-3](https://doi.org/10.1016/S0024-3795(99)00099-3).
- T. J. Laffey and H. Šmigoc, *On a classic example in the nonnegative inverse eigenvalue problem*, Electronic Journal of Linear Algebra 17 (2008), 333–342, [DOI:10.13001/1081-3810.1267](https://doi.org/10.13001/1081-3810.1267).
- A. G. Cronin and T. J. Laffey, *The diagonalizable nonnegative inverse eigenvalue problem*, Special Matrices 6 (2018), 273–281, [DOI:10.1515/spma-2018-0023](https://doi.org/10.1515/spma-2018-0023), [arXiv:1701.08651v1](https://arxiv.org/abs/1701.08651v1).
- R. L. Soto, M. Salas and J. J. Villagra, *Universal realizability of left half-plane spectra*, Special Matrices 13 (2025), 20250046, [DOI:10.1515/spma-2025-0046](https://doi.org/10.1515/spma-2025-0046).
