# Counterexamples to the Block Numerical-Range Boundary Equivalence (2007)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Wagenhofer, [*Block Numerical Ranges* (2007), §1.5, p. 26](https://webdoc.sub.gwdg.de/ebook/dissts/Bremen/Wagenhofer2007.pdf#page=30), and the exact reprise in [Radl–Tretter–Wagenhofer (2014), Remark 4.4, p. 910](https://files.ele-math.com/articles/oam-08-51.pdf#page=10), ask whether $z\in\partial W_{\mathcal H}(A)\iff 0\in\partial D_{\mathcal H}(A-zI)$. Boundaries are in $\mathbb C$. We address bounded ordinary operators relative to finite orthogonal Hilbert decompositions.

## Theorem

For every finite number of blocks $n\ge2$ there exist finite-dimensional complex Hilbert spaces with orthogonal decompositions into $n$ nonzero subspaces, and invertible operators, for which the forward implication fails and other invertible operators for which the reverse implication fails. Already two three-dimensional blocks and $z=0$ suffice. For one block the equivalence holds for every bounded operator.

### Definitions

For a two-block decomposition $H=H_1\oplus H_2$, write $A=(A_{ij})_{1\le i,j\le2}$ with $A_{ij}:H_j\to H_i$. For unit vectors $x\in H_1,y\in H_2$, let


$$
A_{x,y}=\begin{pmatrix}
 x^*A_{11}x&x^*A_{12}y\\
 y^*A_{21}x&y^*A_{22}y
 \end{pmatrix}.
$$


Here star is complex conjugate transpose in orthonormal coordinates. Define the block numerical range and block determinant set


$$
W_{\mathcal H}(A)=\bigcup_{\|x\|=\|y\|=1}\sigma(A_{x,y}),
 \qquad D_{\mathcal H}(A)=
 \{\det A_{x,y}:\|x\|=\|y\|=1\}.
$$


These definitions agree with the historical sources. Boundaries and interiors are taken in the complex plane. In finite dimension both sets are compact: the unit spheres are compact, the determinant is continuous, and the eigenvalue set is the projection onto the complex coordinate of the closed compact set of triples $(x,y,\lambda)$ satisfying $\det(A_{x,y}-\lambda I_2)=0$, with $|\lambda|\le\|A\|$. For the n-block case the definitions use the evident n-by-n compression of one unit vector in each block. This compactness also follows from Wagenhofer's Proposition 1.10 (p14).

### Forward implication fails, even for an invertible normal block-diagonal matrix

Let $H_1=H_2=\mathbb C^3$, $B=\operatorname{diag}(1,i,-i)$, and $A=\operatorname{diag}(B,B)$. These matrices are invertible. The ordinary numerical range of B consists exactly of the triangle


$$
K=\{a+ib:a\ge0,\ a+|b|\le1\}.
$$


Indeed $x^*Bx=|x_1|^2+i(|x_2|^2-|x_3|^2)$, and the three squared moduli range over all triples of nonnegative reals summing to one. Equivalently, a point $a+ib$ of K has barycentric weights $a,(1-a+b)/2,(1-a-b)/2$; their nonnegative square roots give the desired unit vector. The compression of A is diagonal with entries chosen independently in K. Consequently


$$
W_{\mathcal H}(A)=K,\qquad
 D_{\mathcal H}(A)=KK=\{uv:u,v\in K\}.
$$


The union statement is also the elementary block-diagonal case of Wagenhofer's Proposition 1.9, printed p13; credit it explicitly. Now $0\in K$, and every neighborhood of 0 meets the left half-plane, which is disjoint from K. Thus $0\in\partial W_{\mathcal H}(A)$.

However, if $|w|\le1/2$, choose a square root $u$ of w with $\operatorname{Re}u\ge0$. Such a root exists even for negative real w (choose either purely imaginary root) and w=0. Then


$$
\operatorname{Re}u+|\operatorname{Im}u|\le\sqrt2|u|
 =\sqrt{2|w|}\le1.
$$


Thus $u\in K$, so $w=u^2\in KK$. This proves $D_{\mathcal H}(A)$ contains the closed disk of radius 1/2 about 0, and hence $0\in\operatorname{int}D_{\mathcal H}(A)$, not its boundary. The first implication is false.

### Reverse implication fails for an invertible coupled block matrix

On the same two blocks write $\omega=\exp(2\pi i/3)$, $C=\operatorname{diag}(1,\omega,\omega^2)$, and


$$
A=\begin{pmatrix}0&I_3\\ I_3&C\end{pmatrix}.
$$


The operator is invertible: $A(x,y)=(u,v)$ has the unique solution $y=u,\ x=v-Cu$. For unit x,y the two-by-two compression is


$$
A_{x,y}=\begin{pmatrix}0&x^*y\\ y^*x&y^*Cy\end{pmatrix}.
$$


Therefore its determinant is $-|x^*y|^2$. Every value in [-1,0] occurs, since for fixed $y=e_1$, $x=\sqrt t e_1+\sqrt{1-t}e_2$ yields $|x^*y|^2=t$ for $0\le t\le1$. Cauchy–Schwarz shows no other determinant occurs. Thus


$$
D_{\mathcal H}(A)=[-1,0],\qquad 0\in\partial D_{\mathcal H}(A).
$$



For each unit y choose a unit vector x orthogonal to y, possible in dimension 3. The matrix $A_{x,y}$ then has eigenvalues 0 and $y^*Cy$. Hence $W_{\mathcal H}(A)$ contains the full ordinary numerical range of C, which is the triangle with vertices $1,\omega,\omega^2$ by the same squared-moduli argument. This is a nondegenerate equilateral triangle centered at 0; its inradius is 1/2 (each side lies at distance 1/2 from its center). In particular it contains an open neighborhood of 0. Consequently $0\in\operatorname{int}W_{\mathcal H}(A)$, not its boundary. The reverse implication is false.

### Any number of blocks and the trivial one-block case

For $n>2$, append $n-2$ orthogonal summands $\mathbb C^3$, and extend each operator above by identity on every new block, with zero couplings to them. The compressed matrices become direct sums of the original two-by-two compression and an $(n-2)$-by-$(n-2)$ identity. Their eigenvalue sets gain only 1, and their determinants remain unchanged. The point 1 already belongs to both original block numerical ranges (in the first case to K, in the second to W(C)). Thus both counterexamples retain their exact boundary/interior statements for every $n\ge2$. The operators remain invertible. For $n=1$, the determinant of a one-by-one compression is its only eigenvalue, so $D_{\mathcal H}(A-z)=W(A)-z$; translation preserves boundaries. This proves the literal equivalence for one block but its universal failure in both directions for every larger block count.

This fully settles the stated universal question; no claim that every multi-block operator fails, or classification of when individual operators satisfy the equivalence. No separate count for each implication or for the 2014 repeat.

## Related Work

The block-diagonal union (Wagenhofer Proposition 1.9), determinant-set membership (Definition 1.29, Remark 1.30) and closure membership (Theorem 1.34; 2014 Lemma 4.3) are prior. The nonlinear polynomial counterexample in Wagenhofer Remark 2.15, attributed to [Maroulas–Psarrakos 1997](https://doi.org/10.1016/S0024-3795(97)80044-4), does not answer the ordinary-operator question. Later related work by [Kallus (2016)](https://doi.org/10.14279/depositonce-5174), [Radl–Wolff (2018)](https://doi.org/10.7153/oam-2018-12-15), [Radl–Wolff (2020)](https://doi.org/10.7153/oam-2020-14-62), and [Liechti–Tretter (2026)](https://arxiv.org/abs/2612.32526v1) concerns distinct questions. Radl's 2015 habilitation and 2014 brief Perron–Frobenius report were not available in full. No absolute novelty claim.

## AI Usage

OpenAI Dot developed the proof and wrote the note.

## AI Reviewers

An independent OpenAI Dot researcher audited the concrete witnesses, every block count, the exact primary sources, and the relevant prior work. No formal proof-assistant verification is claimed.
