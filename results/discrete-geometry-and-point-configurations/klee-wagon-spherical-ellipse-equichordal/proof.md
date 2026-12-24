# The question

Klee and Wagon [@kw p. 81, Problem 2.2] ask:

> Do all spherical ellipses have two equichordal points?

Here the ellipse lies in an open hemisphere, and an interior point is equichordal if all great-circle arcs across the region through that point have the same length. The authors describe spherical ellipses by elliptical orthogonal projections onto the equatorial plane. Their example, attributed to Spaltenstein [@spaltenstein], has a noncircular centered equatorial ellipse whose minor semiaxis is $1/\sqrt2$, on the unit sphere. It has two equichordal points. We show that this special minor semiaxis is necessary as well as sufficient for the centered spherical ellipses considered in their example.

# Classification

For $0<a<b$, let $$R_{a,b}=\{(x,y,z)\in S^2:z>0,\ ax^2+by^2\le z^2\}.$$ Its orthogonal projection onto the equatorial plane is the noncircular ellipse $$(a+1)x^2+(b+1)y^2\le1.$$ This family is in particular within the class in Problem 2.2.

::: theorem
**Theorem 1**. *The region $R_{a,b}$ has an equichordal point if and only if $b=1$. In that case the only equichordal points are $$p_{\pm}=\left(0,\ \pm\sqrt{\frac{1-a}{2}},\
 \sqrt{\frac{1+a}{2}}\right),$$ and their chords all have length $\pi/2$. In particular $R_{2,3}$ answers Problem 2.2 negatively.*
:::

::: proof
*Proof.* Let $Q=\operatorname{diag}(a,b,-1)$ and fix an interior unit vector $p$, so $\lambda=p^TQp<0$. The great circles through $p$ come from the planes spanned by $p$ and any unit $v\in p^\perp$. The restriction of $Q$ to such a plane has matrix $$M_v=\begin{pmatrix}\lambda&p^TQv\\p^TQv&v^TQv\end{pmatrix},
 \qquad T(v)=\operatorname{tr}M_v,\quad D(v)=\det M_v.$$ This form is indefinite: it is negative on $p$ and positive on a nonzero vector of the plane in the $xy$-plane. Its eigenvalues therefore satisfy $\mu_-<0<\mu_+$. In an orthonormal eigenbasis, the negative cone consists of two opposed sectors whose angular width is $2\arctan\sqrt{-\mu_-/\mu_+}$. The intersection with $R_{a,b}$ selects the sector containing $p$, since only this component lies at positive $z$. The chord length $L(v)\in(0,\pi)$ consequently satisfies $$\cos L(v)=\frac{\mu_++\mu_-}{\mu_+-\mu_-}
 =\frac{T(v)}{\sqrt{T(v)^2-4D(v)}}. \tag{1}$$

Suppose $p$ is equichordal with common length $L\ne\pi/2$. Squaring (1) gives $$D(v)=-\frac{\tan^2 L}{4}T(v)^2. \tag{2}$$ Parametrize the circle of unit $v\in p^\perp$ by an orthonormal pair $e,f$: $v=e\cos\theta+f\sin\theta$. Both $$T(v)=\lambda+v^TQv,\qquad
 D(v)=\lambda v^TQv-(p^TQv)^2$$ have only constant and second Fourier harmonics. If $T(v)=t_0+A\cos2\theta+B\sin2\theta$, the fourth harmonics of $T^2$ have coefficients $(A^2-B^2)/2$ and $AB$. Since the coefficient in (2) is nonzero, these must both vanish. Thus $A=B=0$ and $T$ is constant. Now $D$ is constant too, so $(p^TQv)^2$ is constant on the entire circle. A real linear functional on a plane vanishes in some direction; hence $p^TQv=0$ for all $v\in p^\perp$. It follows that $p$ is an eigenvector of $Q$, and $Q$ acts on $p^\perp$ as a scalar since $v^TQv$ is constant there. This contradicts the fact that $-1,a,b$ are three distinct eigenvalues.

We must therefore have $L=\pi/2$. By (1), $T(v)=0$ for every $v$. The compression of $Q$ to $p^\perp$ is the scalar $-\lambda$ times the identity. Eigenvalue interlacing shows that this repeated eigenvalue of the compression has to equal the middle eigenvalue $a$ of $Q$. Hence $\lambda=-a$, and taking the total trace gives $$a+b-1=\operatorname{tr}Q=\lambda+2a=a,$$ so $b=1$.

When $b=1$, the restriction of $Q-aI$ as a quadratic form to $p^\perp$ vanishes. Its kernel is the $x$-axis; its restriction to the $yz$-plane is nondegenerate of signature $(1,1)$. A totally isotropic subspace of that latter plane has dimension at most one. Projection of the two-dimensional subspace $p^\perp$ onto the $yz$-plane therefore has dimension at most one, so $p^\perp$ contains the $x$-axis. We conclude $p_x=0$, and then $p_y^2+p_z^2=1$, $p_y^2-p_z^2=-a$, $p_z>0$ give exactly the two displayed possibilities.

Conversely, when $b=1$ and $p=p_\pm$, we have $\lambda=-a$ and $p^\perp$ is spanned by the orthonormal pair $(1,0,0)$ and $(0,p_z,-p_y)$. On this plane the compression of $Q$ is $aI$, since $p_z^2-p_y^2=a$. Thus $T(v)=0$ for all $v$, and (1) gives length $\pi/2$. This completes the classification. ◻
:::

#### Scope and priority.

The affirmative subclass was already constructed by Spaltenstein in 1984, as reproduced explicitly by Klee and Wagon [@kw pp. 81--83]. Our argument establishes the necessity and the complete classification within their centered-cone family, which suffices to refute the universal question. If their definition of equatorial projection is read more broadly to admit offcenter ellipses, the counterexample still applies; we make no classification claim for that broader class. This is an intrinsic spherical result, not the Euclidean equichordal-point problem resolved by Rychlik [@rychlik]. The full one-page 1984 note was not available to us during this review; we rely on its construction as reproduced in the 1991 source.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the original spherical question, derived the quadratic-form restriction and Fourier argument, proved the exact classification, checked available prior literature, and drafted the note.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified the source formulation, angular chord identity, harmonic obstruction, interlacing and exceptional-family classification.
