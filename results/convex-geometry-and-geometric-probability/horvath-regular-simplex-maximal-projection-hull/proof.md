# The problem

Problem 1 of [Horváth, 2019](https://doi.org/10.1007/s00022-019-0472-4) (p. 2) asks for a supporting hyperplane $H$ of a regular $n$-simplex $S$ maximizing the volume of the hull of $S$ and its orthogonal projection $S'_H$. The 2018 preprint and 2019 paper correct the erroneous all-dimensional claim in [Horváth, 2014](https://doi.org/10.1007/s13366-013-0151-9), and establish the answer for $n\le5$. This is the $n$-dimensional hull volume, not the $(n-1)$-dimensional volume of the projection studied by Filliman (1990).

Model $S=\operatorname{conv}(e_0,\ldots,e_n)$ in $\{x:\sum x_i=1\}\subset\mathbb R^{n+1}$.

**Theorem 1**. For $n\ge2$ define 

$$
\Lambda_p=\frac{p+1+\sqrt{(p-1)^2+n^2p(n-p)/(n+1)}}2,
 \quad 2\le p\le n.
$$

 The maximal hull-to-simplex volume ratio is $M_n=\max_p\Lambda_p$. Every maximizing inward normal, up to scale and permutation, is 

$$
\left(-1,\underbrace{-b_p,\ldots,-b_p}_{n-p},
       \underbrace{\frac{1+(n-p)b_p}{p},\ldots}_{p}\right),
 \quad b_p=\frac{np/2-\Lambda_p}{n\Lambda_p-p},
$$

 for a maximizing $2\le p<n$, or $(-1,1/n,\ldots,1/n)$ if $p=n$ maximizes. For $n\ge3$ compute 

$$
p_* = \frac{n^3-2n-2+(n^2-2)\sqrt{n+1}}{2(n^2-n-1)}.
$$

 Clip to $[2,n]$ and compare its floor and ceiling. All ties are included. For $n=1$, the ratio is one, with either supporting endpoint optimal.

# Reduction to a quadratic quotient

Let $u$ be a unit inward normal with $\sum u_i=0$, $a=-\min u_i>0$, and $F_i$ the facet opposite vertex $e_i$. Its unit outward normal in the simplex plane is $-(e_i-\mathbf1/(n+1))/\sqrt{n/(n+1)}$. The altitude is $h=\sqrt{(n+1)/n}$, so $\operatorname{area}(F_i)/\operatorname{vol}(S)=n/h$. The upper envelope of $S$ above its projection onto $H$ is concave, and the hull is the region between this envelope and height zero. The visible facets are those with $u_i<0$; their projections cover the base with disjoint interiors except null sets, because almost every vertical line has a unique top facet. The average height of $F_i$ is $a-u_i/n$ and its projected area is its area times $-u_i/\sqrt{n/(n+1)}$. Integrating the affine height gives 

$$
\frac{\operatorname{vol}(\operatorname{conv}(S,S'_H))}
 {\operatorname{vol}(S)}
 =na s+q,\qquad
 s=\sum_{u_i<0}(-u_i),\quad q=\sum_{u_i<0}u_i^2.
$$

 The reflected hull has twice this volume. This is a direct facet version of Horváth's volume formula.

Rescale the normal so $a=1$. Let $k$ count negative coordinates and $p=n+1-k$ the nonnegative ones, including zeros. Then $1\le s\le k$ and the squared nonnegative coordinates sum to at least $s^2/p$, with equality when all equal $s/p$. Upon unit normalization the ratio is at most 

$$
\frac{ns+q}{q+s^2/p}.
$$

 If $k=1$ the maximum is $n$, at the vertex-height normal. Otherwise choose a negative coordinate equal to $-1$; the remaining magnitudes have squared sum at least $(s-1)^2/(k-1)$. The quotient is nonincreasing in $q$, with derivative $(s^2/p-ns)/(q+s^2/p)^2$; it is strictly decreasing for $p\ge2$. The sole possible equality case for $p=1$ has $s=n$ and ratio one. Thus, writing $r=k-1=n-p$, the sharp bound for the sign class is the maximum over $0\le b\le1$ of 

$$
f_p(b)=\frac{n+1+nr b+r b^2}{1+r b^2+(1+r b)^2/p}.
$$

 For $p\ge2$, equality requires all other negative magnitudes equal to $b$ and nonnegative coordinates equal to $(1+rb)/p$.

# Solving the two-dimensional quotient

When $r>0$, put $y=(1,\sqrt r\,b)^\top$. Then $f_p=y^\top Ay/(y^\top By)$ with 

$$
A=\begin{pmatrix}n+1&n\sqrt r/2\\ n\sqrt r/2&1\end{pmatrix},\qquad
 B=\begin{pmatrix}1+1/p&\sqrt r/p\\\sqrt r/p&1+r/p\end{pmatrix}.
$$

 $B$ is positive definite, and the generalized characteristic polynomial is 

$$
\frac{\det(A-\lambda B)}{\det B}
 =\lambda^2-(p+1)\lambda+p-\frac{n^2rp}{4(n+1)}.
$$

 Its larger root is $\Lambda_p$ (also for $p=1$). The case $p=1$ is excluded globally since 

$$
\Lambda_1=1+(n/2)\sqrt{(n-1)/(n+1)}<n,\qquad n\ge2.
$$

 For $2\le p<n$, direct differentiation gives $f_p'(0)>0$ (numerator proportional to $r(np-n-2)$) and $f_p'(1)<0$ (proportional to $-nr$). An interior maximum is a generalized eigenvector. The smaller eigenvalue is a strict local minimum on projective directions, since the eigenvalues are distinct and $B>0$. Hence the larger root is attained at a unique $b\in(0,1)$, with $b$ obtained from the second row of $Ay=\Lambda_p By$ as in the theorem. This also excludes zero coordinates or tied minimum coordinates from maximizing orientations in this class.

For $n\ge3$ put $A_0=n^2/(n+1)$ and $B_0=A_0-1$. The radicand as a real function of $p$ is 

$$
D(p)=-B_0p^2+(A_0n-2)p+1.
$$

 It is positive and strictly concave on $[2,n]$, so $(p+1+\sqrt{D(p)})/2$ is strictly concave there. Completing the square $D(p)=D_0-B_0(p-p_0)^2$ gives $p_0=(A_0n-2)/(2B_0)$ and $D_0=1+(A_0n-2)^2/(4B_0)$. Its stationary maximum satisfies $\sqrt D=B_0(p-p_0)$, yielding $p_*$ as displayed. Clipping and comparing adjacent integers proves the claim.

The characteristic polynomial at $\lambda=n$ is $(n-p)(n-1-cp)$ where $c=n^2/[4(n+1)]$. It is positive for $p<n$ when $n\le4$, yielding $M_n=n$ uniquely up to congruence. For $n=5$, $p=4$ maximizes, giving $(5+\sqrt{77/3})/2$, the earlier result. For every $n\ge5$, $p=n-1$ gives $\Lambda_p>n$. As $n\to\infty$, $p_*=n/2+O(\sqrt n)$ and $M_n\sim n^{3/2}/4$.

# AI Usage

OpenAI Dot developed the proof and checked the primary article and nearby literature.

# AI Reviewers

An independent OpenAI Dot review checked the facet formula, both variance reductions, eigenvalue and equality classification, and stationary integer selection. Numerical hull-volume and finite integer checks were supplementary only. No external peer review or formal kernel verification is claimed.
