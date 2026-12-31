# The Equal-Norm Condition of Fochi and Viola (2013)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 22 December 2026; revised 31 December 2026

## Abstract

We prove that every real normed space of dimension at least four satisfies the equal-norm condition of Fochi and Viola (2013). In particular, the four-dimensional sup norm refutes their proposed characterization of inner-product norms. A centrally symmetric convex lens and the Borsuk–Ulam theorem give the result without any smoothness, strict convexity or completeness assumption. The authors' own three-dimensional example shows that the universal dimension threshold is sharp.

## The original question

Fochi and Viola, *Remarks on the Conditional Quadratic and the Conditional D'Alembert Functional Equations on Particular Normed Spaces*, Abstract and Applied Analysis 2013, Article 878543, [DOI](https://doi.org/10.1155/2013/878543), §2, pp. 2–3, ask whether their condition (C), equivalently (C′), characterizes inner-product norms on real normed spaces of dimension at least three. Condition (C′) demands that for any $x,y$ with $\|x\|<\|y\|$ there exists $z$ such that

$$
\|z\|=\|2x-z\|=\|y\|,
\qquad \|y+z\|=\|y+(2x-z)\|,
\qquad \|y-z\|=\|y-(2x-z)\|.
$$

Condition (C) replaces $z$ and $2x-z$ by two witnesses whose sum is $2x$; the formulations are equivalent by substitution. Theorem 3 of the source proves the sufficient direction, and the authors ask whether the converse holds. Their [2011 conference abstract, p. 716](https://iris.unito.it/retrieve/e27ce428-65f7-2581-e053-d805fe0acbaa/viola1.pdf#page=4) had already announced related open problems about the structure of the underlying normed spaces.

**Theorem.** Every real normed space of algebraic dimension at least four satisfies (C) and (C′), without smoothness, strict convexity, finite-dimensionality or completeness assumptions. In particular ℓ∞⁴ refutes the proposed characterization. Dimension four is sharp for this universal assertion because of the authors' Example 2 in ℓ∞³.

## Direct antipodal lens proof

*Proof.* Fix $x,y$ with $\|x\|<r=\|y\|$. Instead of trying to find both witnesses on a prescribed norm sphere, let half their difference vary inside the centrally symmetric lens

$$
L=\{v:\|x+v\|\le r,\;\|x-v\|\le r\}.
$$

A boundary point of this lens makes at least one of the two norms equal to $r$. We use an antipodal map to make them equal to each other as well as to impose the other two equalities. The lens is closed and convex. By the triangle inequality it contains the open ball centered at zero of radius $r-\|x\|>0$, and is contained in the closed ball centered at zero of radius $r+\|x\|$. Denote by $p$ its Minkowski gauge,

$$
p(v)=\inf\{t>0:v\in tL\}.
$$

The inside ball ensures finiteness; the outside ball yields $p(v)\ge\|v\|/(r+\|x\|)>0$ for $v\ne0$. Central symmetry gives $p(-v)=p(v)$. Convexity, by taking convex combinations of $v/a$ and $w/b$ when $v\in aL$ and $w\in bL$, gives $p(v+w)\le p(v)+p(w)$, while scaling gives positive homogeneity. The inside ball also gives $p(v)\le\|v\|/(r-\|x\|)$. Hence $|p(v)-p(w)|\le p(v-w)\le\|v-w\|/(r-\|x\|)$, proving continuity.

Consequently the map $v\mapsto R(v)=v/p(v)$ is continuous on the complement of zero, odd, and satisfies $p(R(v))=1$. A gauge-one vector lies in $L$ because $L$ is closed: approximate the infimum in the gauge definition and pass to the limit. It cannot be an interior point, since a slight increase along its ray would remain in $L$ and contradict gauge one. In particular both norms $\|x\pm R(v)\|$ are at most $r$, and at least one equals $r$ (if both were strict, the vector would belong to the interior by continuity).

Choose four linearly independent vectors $e_1,\ldots,e_4$ in the space. On the ordinary Euclidean unit sphere S³ in ℝ⁴, put $v(u)=\sum_i u_i e_i$. This is continuous, odd and nowhere zero by independence. Therefore $w(u)=R(v(u))$ is continuous and odd.

Apply the classical Borsuk–Ulam theorem in dimension three (Borsuk, Satz II; Matoušek, Theorem 2.1.1 (BU1a), p. 23) to the continuous map

$$
u\longmapsto
\big(\|x+w(u)\|,\ \|y+(x+w(u))\|,\ \|y-(x+w(u))\|\big)\in\mathbb R^3 .
$$

At some antipodal pair $u,-u$ the three coordinates agree. Oddness of $w$ makes the first equality $\|x+w(u)\|=\|x-w(u)\|$; since at least one equals $r$, both equal $r$. The other coordinates give exactly the two desired translated-norm equalities. Put $z=x+w(u)$. Since $2x-z=x-w(u)$, this is the required witness. The same argument applies when $x=0$ and in infinite-dimensional normed spaces, since it uses only the chosen four independent directions, not compactness of the entire ambient space.

## Non-inner-product counterexample and sharpness

In ℓ∞⁴ let $a,b$ be the first two coordinate vectors. All four norms $\|a\|,\|b\|,\|a+b\|,\|a-b\|$ equal one. Thus the parallelogram identity fails (left side 2, right side 4), which rules out an inner product *compatible with the fixed sup norm*. The universal theorem above proves (C′) and (C) in this same space.

For completeness, Fochi and Viola's exact Example 2 is verified uniformly over all candidate vectors rather than by case splitting. In ℓ∞³ take $x=(-1/2,-1/2,-1/2)$ and $y=(1,-1,0)$, of norms $1/2$ and $1$. If $z$ and $z'=2x-z$ both have norm 1, each coordinate of each lies in $[-1,0]$. Throughout that box,

$$
\|y+z\|_\infty=1-z_2,\qquad \|y-z\|_\infty=1-z_1.
$$

Indeed the indicated coordinate dominates both others in each respective norm. Equality of both expressions for $z$ and $z'$ forces $z_1=z'_1=z_2=z'_2=-1/2$ because $z_i+z'_i=-1$. For $z$ and $z'$ to have sup norm 1, their remaining coordinates must both equal $-1$. This contradicts $z_3+z'_3=-1$. Thus (C′) fails in ℓ∞³ at the authors' own input pair. This earlier example of Fochi and Viola shows sharpness of the universal dimension threshold. □

We do not classify the individual three-dimensional norms satisfying (C), nor reprove the authors’ other functional-equation theorems.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/analysis/fochi-viola-equal-norm-condition/lean) verifies the equivalence of (C) and (C′), the gauge and antipodal-map argument in all real normed spaces of algebraic dimension at least four, the failure of the parallelogram identity in ℓ∞⁴, and the earlier three-dimensional sharpness example. The universal theorem and its applications take the classical dimension-three Borsuk–Ulam theorem as an explicit established theorem argument: a continuous map from $S^3$ to $\mathbb R^3$ has equal values at some antipodal pair. In the formalization the ordinary sphere is given by $\sum_i u_i^2=1$ in the product topology of $\mathbb R^4$, and $\mathbb R^3$ has its product topology. The sup-norm parallelogram and three-dimensional failure are verified without that argument.

An earlier formalization of this classical input is Mario Ullrich's [odd-map Borsuk–Ulam theorem](https://github.com/mario-ullrich/Lean-ContMeasurements/blob/4905ab37892a2488a4d11b0a803a445778d9d9db/BasicResults/BorsukUlam.lean#L433-L436). Applying it to the difference of the values at antipodal points gives the equal-value form. That development is not imported here; the formalization of the present result retains the explicit theorem argument.

## AI Usage

OpenAI Dot developed the original fiber-width and antipodal-map proof. During formalization it replaced that construction with the direct lens argument and verified the gauge, continuity and witness calculations.

## AI Reviewers

A separate AI research agent checked the original proof and source question. A subsequent independent AI reviewer checked the replacement proof, the precise source condition and Borsuk–Ulam input, and replayed all four Lean modules. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/fochi-viola-equal-norm-condition/note.pdf) used strictly convex approximation and a projected fiber-width construction. The present direct lens proof avoids both, with unchanged mathematical conclusions.

## References

1. Margherita Fochi and Gabriella Viola. Remarks on the Conditional Quadratic and the Conditional D'Alembert Functional Equations on Particular Normed Spaces. *Abstract and Applied Analysis*, 2013, Article 878543, 6 pages, 2013. [DOI](https://doi.org/10.1155/2013/878543).
2. Margherita Fochi and Gabriella Viola. [Equazioni funzionali su dominio ristretto negli spazi normati](https://iris.unito.it/retrieve/e27ce428-65f7-2581-e053-d805fe0acbaa/viola1.pdf#page=4). *Atti XIX Congresso dell'Unione Matematica Italiana*, Bologna, p. 716, 2011.
3. Karol Borsuk. Drei Sätze über die n-dimensionale euklidische Sphäre. *Fundamenta Mathematicae*, 20:177–190, 1933. [DOI](https://doi.org/10.4064/fm-20-1-177-190).
4. Jiří Matoušek. *Using the Borsuk–Ulam Theorem: Lectures on Topological Methods in Combinatorics and Geometry*. Universitext, Springer, 2003; corrected second printing, 2008. [DOI](https://doi.org/10.1007/978-3-540-76649-0) · [Theorem 2.1.1 (BU1a), p. 23](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/matousek1x.pdf#page=34).
