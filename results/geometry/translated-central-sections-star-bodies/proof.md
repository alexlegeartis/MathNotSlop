# The question

Ryabogin, Yaskin, and Zvavitch ask about two star-shaped bodies containing the origin when corresponding central hyperplane sections “are translates of each other. Does it follow that $K$ and $L$ are congruent?” (Ryabogin, Yaskin, and Zvavitch 2012, Question 3) Their star bodies are compact, with positive continuous radial functions and complete radial segments from the origin. The preceding question explicitly takes $n\geq3$; we give the result in that range and discuss dimension two below.



**Theorem 1**. *Let $2\leq k<n$ and let $K,L$ be star bodies about the origin in $\mathbb R^n$. Suppose that $L\cap H$ is a translate of $K\cap H$ for every $k$-dimensional linear subspace $H$. Then $L=K$ or $L=-K$.*



# Recovering each chord

First suppose $k=n-1$. Write $H_v=v^\perp$ for $v\in S^{n-1}$, and choose the unique $t(v)\in H_v$ satisfying $$L\cap H_v=(K\cap H_v)+t(v).$$ The vector $t(v)$ is the difference of the two section centroids. It is continuous by the polar-coordinate formulas for the volume and the first moment, computed locally in a continuously varying orthonormal frame. The section volumes are positive. Also $t(-v)=t(v)$.

Fix a unit direction $e$. On the unit sphere in $e^\perp$ put $$V(v)=t(v)-(t(v)\cdot e)e .$$ This is an even tangent field: $V(v)\in e^\perp\cap v^\perp$. If it were nowhere zero, its normalization $F$ would be an even self-map of $S^{n-2}$, homotopic to the identity along $$(v,\theta)\longmapsto \cos\theta\,v+\sin\theta\,F(v),
 \qquad 0\leq\theta\leq\pi/2.$$ Thus $F$ would have degree $1$ modulo two. But it factors through the two-sheeted covering $S^{n-2}\to\mathbb {RP}^{n-2}$, which has degree $0$ modulo two, a contradiction.

At a zero of $V$ the translation on $H_v$ is parallel to $e$, so it also translates the intersections with the line $\mathbb R e\subset H_v$. In terms of the radial functions we obtain $$\label{eq:chord}
 \rho_K(e)+\rho_K(-e)=\rho_L(e)+\rho_L(-e).$$

# Recovering the pair of endpoints

Translations preserve the $(n-1)$-dimensional section volumes. By polar coordinates the Funk transform of $\rho_K^{n-1}-\rho_L^{n-1}$ is therefore zero. The Funk transform is injective on even continuous functions (Groemer 1996, sec. 3.4), so $$\label{eq:power}
 \rho_K(e)^{n-1}+\rho_K(-e)^{n-1}
  =\rho_L(e)^{n-1}+\rho_L(-e)^{n-1}.$$ For a fixed positive sum $A$ and $p>1$, the function $x^p+(A-x)^p$ is strictly increasing on $[A/2,A]$. Equations <a href="#eq:chord" data-reference-type="eqref" data-reference="eq:chord">[eq:chord]</a> and <a href="#eq:power" data-reference-type="eqref" data-reference="eq:power">[eq:power]</a> thus give equality of the unordered pair of opposite radial lengths, in every direction.

# The choice of sign is global

Fix a hyperplane $H=H_v$, put $a=\mathbf 1_{K\cap H}$, and write $Ja(x)=a(-x)$ and $T_ta(x)=a(x-t)$ for $t=t(v)$. Equality of the unordered radial pairs gives pointwise equality of the sums of both membership indicators at $x$ and $-x$. Hence $$a+Ja=T_ta+T_{-t}Ja,\qquad
 (I-T_t)(a-T_{-t}Ja)=0.$$ If $t=0$ the two sections coincide. If $t\ne0$, the bracket is a translation-invariant compactly supported function. Iteration along the nonzero vector $t$ gives that the bracket vanishes, and $T_ta=Ja$. Thus on each hyperplane $L\cap H$ is either $K\cap H$ or its negative.

Where $\rho_K(e)\ne \rho_K(-e)$ the radial data of $L$ make one of those two choices. Any two directions fit together in a common hyperplane, so two different choices are impossible. In the remaining directions the two choices agree. This proves the theorem for $k=n-1$. For general $k\geq2$, restrict to each $(k+1)$-dimensional subspace and apply the hyperplane case there. Again any pair of directions fits in one such subspace, so the global conclusion follows.

#### The planar endpoint.

If one-dimensional sections are allowed, the conclusion is no longer true. The unit disk and the star body with radial function $1+\varepsilon\cos(3\theta)$, $0<\varepsilon<1$, have central chords of length two in every direction. They are not congruent: the second body has threefold rotational symmetry about the origin and nonconstant radial function, so it cannot be a disk about any center.

#### Related work and scope.

The convex-body case follows from the theorem of Rogers presented by Gardner (Gardner 2006, Theorem 7.1.1), which allows homothetic sections and has a stronger conclusion for translates. The proof here needs no convexity and addresses the distinct congruence conclusion of Question 3. It does not settle Gardner’s broader Problem 7.1 for arbitrary homothety ratios or imply that the global motion can always be a translation. Nor does it allow an independent rotation of each corresponding section.

# AI Usage

OpenAI Dot developed the even tangent-field reduction, combined chord lengths with the classical Funk data, and used compact support to cancel each sectional translation and obtain the single global sign.

# AI Reviewers

An independent OpenAI reviewer checked the exact question, the mod-two degree obstruction, the radial transform and indicator cancellation, the global compatibility, and the two-dimensional caveat.



9 D. Ryabogin, V. Yaskin, and A. Zvavitch, *Harmonic Analysis and Uniqueness Questions in Convex Geometry*, in *Recent Advances in Harmonic Analysis and Applications*, Springer Proceedings in Mathematics & Statistics 25 (2012), 327–337. [DOI](https://doi.org/10.1007/978-1-4614-4565-4_26); [Question 3, manuscript p. 6](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=6).

R. J. Gardner, *Geometric Tomography*, 2nd ed., Cambridge University Press, 2006. [DOI](https://doi.org/10.1017/CBO9781107341029).

H. Groemer, *Geometric Applications of Fourier Series and Spherical Harmonics*, Cambridge University Press, 1996. [DOI](https://doi.org/10.1017/CBO9780511530005).







Gardner, Richard J. 2006. *Geometric Tomography*. 2nd ed. Cambridge University Press. <https://doi.org/10.1017/CBO9781107341029>.





Groemer, Helmut. 1996. *Geometric Applications of Fourier Series and Spherical Harmonics*. Cambridge University Press. <https://doi.org/10.1017/CBO9780511530005>.





Ryabogin, Dmitry, Vlad Yaskin, and Artem Zvavitch. 2012. “Harmonic Analysis and Uniqueness Questions in Convex Geometry.” In *Recent Advances in Harmonic Analysis and Applications*, edited by Dmitriy Bilyk, Laura De Carli, Alexander Petukhov, Alexander Stokolos, and Brett D. Wick, 25:327–37. Springer Proceedings in Mathematics & Statistics. Springer. <https://doi.org/10.1007/978-1-4614-4565-4_26>.




