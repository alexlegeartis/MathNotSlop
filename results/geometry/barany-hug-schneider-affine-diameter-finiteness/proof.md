# The question

An affine diameter of a convex body $K\subset\mathbb R^n$ joins points on two distinct parallel supporting hyperplanes. Let $N_a(K,z)$ be the number of such segments through $z$, with infinity admitted, and let $N_a(K)$ be its mean with respect to uniform volume on $K$. Bárány, Hug, and Schneider (Bárány, Hug, and Schneider 2014, 2016) ask:

> “Is $N_a(K)<\infty$ if $K$ and $-K$ are in general relative position?” *Bárány, Hug, and Schneider, [*Affine diameters of convex bodies*](https://arxiv.org/pdf/1403.7158v1#page=2), arXiv v1 and v2, §1, p. 2 (2014)*

For a unit direction $u$ write $F_\pm=F(K,\pm u)$ for the exposed faces. The [March version](https://arxiv.org/pdf/1403.7158v1#page=2) requires $\dim F_+ +\dim F_-\le n-1$ for every $u$. The [May version](https://arxiv.org/html/1403.7158v2#S1) requires $\dim F_+ +\dim F_-=n-1$ whenever $\dim(F_++F_-)=n-1$. These are the definitions addressed here. The May version separately defines *strongly* general relative position in Section 6.



**Theorem 1**. *For every $n\ge3$, there is a convex body satisfying both stated relative-position conditions with $N_a(K)=\infty$.*



# Proof

Take $K=B^n+[-e_n,e_n]$, where $B^n$ is the Euclidean unit ball and $e_n$ is the last coordinate vector. A support face of a Minkowski sum is the sum of the two support faces. The ball contributes a singleton, while the segment contributes one endpoint for a nonhorizontal normal and the whole vertical segment for a horizontal normal. Thus opposite face dimensions are either both zero or both one, and their Minkowski sum has dimension at most one. For $n\ge3$ the March condition holds, and the May condition has no facet to test.

Write a point in the open lateral cylinder as $(x,z)$ with $x\in\mathbb R^{n-1}$, $r=\|x\|<1$, and $|z|<1$. Choose a unit $v$ with $x=rv$ (any unit $v$ if $x=0$) and set $t=(1+r)/2$. For all sufficiently small real $a$, the points $$p_a=(v,z+(1-t)a),\qquad q_a=(-v,z-ta)$$ lie on the opposite supporting generators for normals $\pm(v,0)$, and $tp_a+(1-t)q_a=(x,z)$. The segments $[p_a,q_a]$ are distinct because their endpoints on the positive support plane differ. Every point of the open cylinder therefore lies on continuum many affine diameters. It has positive volume, so $N_a(K)=\infty$.

#### A body with a facet.

Truncate the upper cap at $z=3/2$, leaving all the lateral generators. If a nonhorizontal normal’s original unique maximizer is cut off, all new maximizers lie in the cutting plane: from any point below that plane one could otherwise move toward the old maximizer and improve the objective before reaching the plane. On the cutting disk the objective has a unique maximizer unless the normal is vertical. The upward normal exposes a facet, paired with the single bottom point. All other faces are still points or vertical segments. Both relative-position conditions hold, and the same open cylinder gives infinite mean.

#### A body with smooth boundary.

Instead take $\|x\|^2+\phi(z)\le1$, where $$\phi(z)=\int_0^{(|z|-1)_+}\exp(-1/s)\,ds,$$ with integrand zero at $s=0$. This function is smooth, even, convex, zero on $[-1,1]$, strictly convex on each outer half-line, and tends to infinity at both ends. The level one is regular: if $x=0$ on it, then $|z|>1$ and $\phi'(z)\ne0$. A boundary segment has constant $x$ by strict convexity in that variable. If nontrivial, its $z$-interval lies in $[-1,1]$ by strict convexity off the belt. Thus every nonsingleton support face is a vertical segment, and the same generators give infinite mean as before.

# Related Work and Scope

The parallel faces sweep out a positive-volume cylinder. The examples concern neither polytopes nor plane bodies and do not satisfy the stronger all-directions direct-sum hypothesis. Their support functions are not differentiable at horizontal normals, so the authors’ $C^2$ support-function result is untouched. Both 2014 preprints were checked; the journal citation is bibliographic.

# AI Usage

OpenAI Dot developed the capsule construction, the two variants, and the proof, and checked the two source definitions.

# AI Reviewers

An independent OpenAI review checked both hypotheses, the distinct diameters, the two variants, and the scope.





Bárány, Imre, Daniel Hug, and Rolf Schneider. 2014. “Affine Diameters of Convex Bodies.” <https://arxiv.org/abs/1403.7158>.





———. 2016. “Affine Diameters of Convex Bodies.” *Proceedings of the American Mathematical Society* 144 (2): 797–812. <https://doi.org/10.1090/proc12746>.




