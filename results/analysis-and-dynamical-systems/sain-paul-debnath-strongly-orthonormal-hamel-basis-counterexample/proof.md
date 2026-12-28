# Strongly orthonormal Hamel bases in non-Hilbert smooth normed spaces (2014)

Paul, Sain and Debnath's [2014 conjecture](https://arxiv.org/pdf/1407.5016v1#page=11), published as [Conjecture 2.11 (2015)](https://doi.org/10.1007/s40819-015-0036-8), asserts that a finite-dimensional real smooth normed space of dimension at least three is an inner-product space exactly when every unit vector is contained in a strongly orthonormal Hamel basis. This means a basis of unit vectors $v_i$ satisfying $\|v_i+\sum_{j\ne i}t_jv_j\|>1$ whenever some $t_j\ne0$, for every $i$.

**Theorem.** In every real dimension $n\ge3$, there is a strictly convex, smooth non-Hilbert norm satisfying the prescribed-point strong basis property.

## A classical Radon plane

Take
\[
N(x,y)=
\begin{cases}
(|x|^4+|y|^4)^{1/4},&xy\ge0,\\
(|x|^{4/3}+|y|^{4/3})^{3/4},&xy\le0.
\end{cases}
\]
This is exactly the conjugate-exponent mixed norm described by [Martini and Swanepoel](https://arxiv.org/pdf/math/0409200v1#page=7) on p. 7 of their preprint. We verify its needed properties explicitly.

Let $K=\{N\le1\}$ and $R(x,y)=(-y,x)$. The set $K$ is compact, centrally symmetric, and contains a neighborhood of zero. For $u$ with both coordinates nonzero, in its sign-matching quadrant the support maximum is $\|u\|_q$ by Hölder's inequality and equality, where $q$ is conjugate to the exponent of that quadrant. The maximizer is unique. The value exceeds $\max(|u_1|,|u_2|)$, which bounds the scalar product in any other quadrant since one summand is nonpositive and all coordinates in $K$ have modulus at most one. For axial $u$ the signed unit coordinate vector uniquely maximizes, since a coordinate of modulus one forces the other coordinate to vanish. Hence $h_K(u)=N(Ru)$.

For any $w$ with $N(w)>1$, choose a sign-matching Hölder norming vector $u$ with the corresponding conjugate norm one. Then $u\cdot w=N(w)>h_K(u)=1$. Thus every point outside $K$ is separated from it by a supporting half-space. This proves convexity without presupposing it. Uniqueness of support maximizers excludes boundary segments, so the gauge $N$ is strictly convex.

The two ordinary $\ell_p$ formulas are $C^1$ off zero, and their gradients coincide on nonzero axes (signed unit coordinate along the nonzero axis and zero along the other). They glue to a $C^1$ norm off zero. Since $N(w)^2=O(|w|_2^2)$, its squared norm has derivative zero at the origin; boundedness of the homogeneous degree-zero $DN$ gives $2N\,DN\to0$, hence $N^2$ is $C^1$ everywhere. The parallelogram sum for the coordinate unit vectors is $3\sqrt2\ne4$, so $N$ is not a Hilbert norm.

For $[v,w]=\det(v,w)=(Rv)\cdot w$, the support identity and central symmetry imply $\max_{w\in K}|[v,w]|=N(v)$, and therefore $|[v,w]|\le N(v)N(w)$. For any planar unit $e$, choose $f\in K$ with $[e,f]=1$. Necessarily $N(f)=1$, and $e,f$ are independent. If $v=ae+bf$, then
\[
N(v)\ge\max(|a|,|b|).
\]
Each bound is strict when both coefficients are nonzero: for example equality to $|a|$ would make $e$ and $e+(b/a)f$ distinct support maximizers of $[\,\cdot\,,f]$ on $K$. Similarly use $[e,\,\cdot\,]$ for the other bound.

## Higher-dimensional lift

On $\mathbb R^2\oplus\mathbb R^{n-2}$ put $M(y,z)=\sqrt{N(y)^2+|z|_2^2}$. The component triangle inequalities followed by the Euclidean triangle inequality prove the norm property. The square is $C^1$ everywhere, so $M$ is $C^1$ off zero. Equality in the midpoint triangle inequality for two unit vectors forces equal component-norm pairs, followed by equality in the component triangle inequalities, and hence equal components by strict convexity (with zero components handled separately). Thus $M$ is strictly convex. Its planar restriction is non-Hilbert.

For any prescribed unit vector $v=(y,z)$ choose $e=y/N(y)$ if $y\ne0$, or any planar unit vector otherwise, and $f$ as above. The subspace $E=\mathbb Re\oplus\mathbb R^{n-2}$ is Euclidean and contains $v$. Extend $v$ to a Euclidean orthonormal basis $v_1=v,\ldots,v_{n-1}$ of $E$, and add $v_n=(f,0)$ to form a unit Hamel basis.

For $i<n$ a perturbation by the other basis vectors has the form
\[
w=v_i+\sum_{\substack{j<n\\j\ne i}}t_jv_j+s v_n=(ae+sf,z').
\]
Its squared norm is at least $a^2+|z'|^2=1+\sum_{j<n,j\ne i}t_j^2$, which exceeds one if any $t_j\ne0$. If all such $t_j=0$ but $s\ne0$, strictness of the planar bound proves the claim when $a\ne0$; for $a=0$ the squared norm equals $1+s^2>1$. For $i=n$ a nonzero perturbation gives $(ae+f,z')$ with $(ae,z')\ne0$. Its squared norm is at least $1+|z'|^2$, strict if $z'\ne0$. Otherwise $a\ne0$, so $N(ae+f)>1$. This verifies full strong orthonormality, not just pairwise orthogonality.

The lifting works with any smooth strictly convex non-Euclidean Radon plane. The planar prescribed-point property itself is known: [Sain, Paul and Jha, Theorem 4.3](https://arxiv.org/pdf/1411.1464v1#page=8). The higher-dimensional lift is the counterexample to the original conjecture. No classification or coapproximation theorem is asserted.

