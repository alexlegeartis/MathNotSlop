# The questions

Proposition 4.2 of Aron, Botelho, Pellegrino and Rueda (Aron et al. 2010) establishes compact factorization when the ambient Banach space is separable or the open domain is absolutely convex. The authors conjecture (paraphrased) that this fails on arbitrary open domains in arbitrary Banach spaces. They then ask whether the proposition holds for weakly compact operators and, more generally,

> “And for any closed and surjective ideal of operators?” *Aron et al. (Aron et al. 2010, 271, immediately after Proposition 4.2).*

The first conjecture is confirmed. The second question has a positive answer under the original domain hypotheses and a negative answer without them.



**Theorem 1**. *Let $U$ be open in a complex Banach space, with at most countably many connected components. For any norm-closed surjective Banach operator ideal $\mathcal I$ and holomorphic $f:U\to F$, conditions (a), (b), and (d) of (Aron et al. 2010, Theorem 2.2) are equivalent: global ideal factorization, local ideal factorization, and the local Taylor composition-ideal condition with exponential coefficient bounds. The global operator may be chosen injective. For any $U$ with uncountably many components the universal equivalence fails even for the weakly compact ideal.*





*Proof.* A bounded set $S\subset F$ is $\mathcal I$-bounded if it is contained in the image of a Banach unit ball under an operator in $\mathcal I$. Equivalently, the column map $p_S:\ell^1(S)\to F$ sending $e_s$ to $s$ belongs to $\mathcal I$, by choosing bounded preimages or using the basis vectors, respectively. Any column map with columns in $S$ then lies in $\mathcal I$. Scaled countable unions stay $\mathcal I$-bounded when their rescaled radii tend to zero, by operator-norm approximation by finite block truncations. Absolute convex hulls stay $\mathcal I$-bounded by taking preimages among finite combinations in the unit ball of $\ell^1(S)$. Norm closure preserves the property by approximating all columns within $\delta$ in $S$ and letting $\delta\downarrow0$ in operator norm.

Assume $f$ is locally $\mathcal I$-bounded. In each component fix an anchor $x_0$. Fix rational $r>0$ with $f(B(x_0,r))$ $\mathcal I$-bounded and an integer $M>0$. Use the centers $a$ with $B(a,4r)\subset U$ and $\|f\|\le M$ on $B(a,4r)$; discard groups in which the anchor is not such a center. Let $C_n$ be centers reachable from $x_0$ in at most $n$ such steps of length at most $r/2$, and $A_n=\bigcup_{a\in C_n} B(a,r)$. Inductively $f(A_n)$ is $\mathcal I$-bounded. The base is the anchor. For the step, index columns by triples $(a,b,h)$ with $a\in C_n$, eligible $b$ with $\|b-a\|\le r/2$, and $\|h\|<r$. Give $T(z)$ the columns $$f(a+z(b+h-a)),\qquad |z|<2.$$ The common bound $M$ and Cauchy’s formula prove operator-norm analyticity, since the norm of the operator is the supremum of column norms. For $|z|<1/2$ the columns lie in $f(A_n)$. Hence the image of $T(z)$ in the quotient of the bounded operators by the closed ideal component is zero by the identity theorem. At $z=1$ the columns cover $f(A_{n+1})$.

Every point can be joined to the anchor by a polygonal path with a common thin neighborhood on which $f$ is bounded, by compactness of the path and local boundedness. Subdivision gives a finite chain as above. The sets $A_n$ across countably many components and parameters give a countable open cover with $\mathcal I$-bounded images. Scale each image by a positive constant so its norm radius tends to zero and take the closed absolutely convex hull $L$ of their union. It is $\mathcal I$-bounded, and $f$ is locally bounded in its gauge.

The closed bounded disk $L$ yields the Banach gauge space $F_L=\mathrm{span}(L)$: gauge-Cauchy sequences converge in $F$ and closedness of $\delta L$ for each $\delta>0$ gives gauge convergence. The inclusion $J:F_L\to F$ belongs to $\mathcal I$ by surjectivity of the ideal applied to the canonical quotient $\ell^1(L)\to F_L$, whose composition with $J$ is $p_L$. On a ball where $f$ takes values in $CL$, Cauchy’s formula puts its Taylor coefficients evaluated on that ball in $CL$. Polarization gives continuous gauge-space homogeneous polynomials; scaling gives geometric convergence on smaller balls. Thus the lift is holomorphic.

Local factorization gives local $\mathcal I$-boundedness and (d) by factoring local Taylor coefficients. Conversely, in (d) factor Taylor coefficients $P_k=T_kQ_k$ with $\|Q_k\|\le1$ and $\|T_k\|\le Cc^k$ for fixed $C,c$. Choose $r>0$ with $2rc<1$. The sets $2^kr^kP_k(B_E)$ have norm radii tending to zero. On the radius-$r$ ball the convergent Taylor sum lies in twice the closed absolutely convex hull of their union, since $\sum_{k\ge0}2^{-k}=2$. This gives local $\mathcal I$-boundedness.

For uncountably many components indexed by $\Gamma$, put $f=e_\gamma$ on component $\gamma$, with target $\ell^1(\Gamma)$. It is locally constant, satisfies (b) and (d), and is globally bounded. If $f=Tg$ with $T$ weakly compact then $f(U)\subset\bigcup_{m\ge1}mT(B)$ for the intermediate unit ball $B$. Each set is relatively norm compact by the Schur property and Eberlein–Šmulian, hence meets the separated family $\{e_\gamma\}$ only finitely often. An explicit domain is the union of radius-$1/4$ balls around the unit vectors of $\ell^1(\Gamma)$. ◻



# Related Work

The example also contradicts Proposition 4.1 as printed, including its bounded-type hypothesis. Compactness of the Banach seminorm factor in that proof does not follow from surjectivity of the locally convex quotient alone, since surjectivity does not supply a bounded set of preimages of the Banach unit ball. Our theorem does not claim a bounded holomorphic lift. González–Gutiérrez (González and Gutiérrez 2000) give the ideal and disk machinery for entire maps. Jimênez-Vargas and Ruiz-Casternado (Jiménez-Vargas and Ruiz-Casternado 2026) study $\mathcal A$-compact holomorphic Lipschitz maps on the unit ball, a different domain and image condition. Our additional step is propagation along polygonal paths in arbitrary open components. No absolute priority claim is made.

# AI Usage

OpenAI Dot developed the column-operator continuation along polygonal paths, found the component-count obstruction, checked the literature, and drafted the note.

# AI Reviewers

A separate OpenAI research agent checked the original questions, the quotient-valued identity argument, ideal permanence, the Banach-disk lift, and the countability obstruction.





Aron, Richard M., Geraldo Botelho, Daniel Pellegrino, and Pilar Rueda. 2010. “Holomorphic Mappings Associated to Composition Ideals of Polynomials.” *Rendiconti Lincei. Matematica e Applicazioni* 21: 261–74. <https://doi.org/10.4171/RLM/571>.





González, Manuel, and Joaquín M. Gutiérrez. 2000. “Surjective Factorization of Holomorphic Mappings.” *Commentationes Mathematicae Universitatis Carolinae* 41: 469–76. <https://arxiv.org/abs/math/0003124>.





Jiménez-Vargas, A., and D. Ruiz-Casternado. 2026. “$\mathcal{A}$-Compact Holomorphic Lipschitz Mappings on the Unit Ball of a Banach Space.” *Bulletin of the Brazilian Mathematical Society, New Series* 57: 10. <https://doi.org/10.1007/s00574-026-00500-y>.




