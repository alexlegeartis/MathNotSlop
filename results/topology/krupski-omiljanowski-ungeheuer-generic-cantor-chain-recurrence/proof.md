# Generic Cantor Chain-Recurrent Sets on Cones over Zero-Dimensional Compacta (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every nonempty compact zero-dimensional metrizable space $A$, a residual set of continuous self-maps of the cone over $A$ has a chain recurrent set homeomorphic to the Cantor set. We obtain generic perfectness by transferring strict trapping cycles from arbitrarily close perfect absolute neighborhood retracts to the ambient space, and use the known generic zero-dimensionality theorem. In particular, both the harmonic fan and the Cantor fan satisfy Question 10.3 of Krupski, Omiljanowski and Ungeheuer (2013).

## Original question

Paweł Krupski, Krzysztof Omiljanowski and Konrad Ungeheuer, [*Chain recurrent sets of generic mappings on compact spaces*](https://arxiv.org/abs/1312.7324v1), first posed Question 10.3 on [p. 22 of arXiv:1312.7324v1](https://arxiv.org/pdf/1312.7324v1#page=22), dated 27 December 2013. The same question appears in the [journal version](https://doi.org/10.1016/j.topol.2016.01.015), *Topology and its Applications* **202** (2016), 251–268, p. 268:

> Let $X$ be the cone over the harmonic sequence (over the Cantor set $\mathcal C$). Is $CR(f)\simeq\mathcal C$ for a generic $f$?

Here generic means residual in the space $C(X,X)$ of all continuous self-maps with its uniform topology. We answer both cases.

## Theorem

Let $X$ be a nonempty compact metric space such that, for every $\delta>0$, there is a retraction $r:X\to Y$ onto a nonempty perfect compact absolute neighborhood retract (ANR) $Y\subset X$ satisfying $\sup_x d(r(x),x)<\delta$. Then $CR(f)$ is perfect for a residual set of $f\in C(X,X)$.

If the retracts can be chosen to be nonempty perfect finite polyhedra, then $CR(f)$ is homeomorphic to the Cantor set for a residual set of $f$. In particular, the latter assertion holds when $X$ is the cone over any nonempty compact zero-dimensional metrizable space.

## Proof

A point $x$ is chain recurrent for $f$ if, for every $\eta>0$, there is a positive-length sequence $x=x_0,\dots,x_\ell=x$ with $d(f(x_j),x_{j+1})<\eta$ for $0\le j<\ell$. Write $d_\infty$ for the uniform metric on maps.

We recall two facts from Krupski–Omiljanowski–Ungeheuer, Fact 2.2 (credited to Block–Franke) and Lemma 2.4. First, $CR(f)$ is a nonempty compact set and is upper semicontinuous in $f$. Nonemptiness follows by taking a minimal nonempty closed forward-invariant subset, which exists by compactness, and observing that each point of this subset returns arbitrarily close to itself at positive times: each closed tail orbit is another such invariant subset. To see the closed-graph property, if $f_n\to f$ uniformly and $x_n\in CR(f_n)$ tends to $x$, replace both endpoints of a sufficiently small chain from $x_n$ to itself by $x$. Uniform continuity of $f$ and uniform convergence give arbitrarily small chains for $f$ at $x$, including chains of length one. Thus $x\in CR(f)$, and compactness of $X$ gives upper semicontinuity.

Second, if $r:X\to Y$ is a retraction and $g:Y\to Y$, then


$$
CR_X(g\circ r)=CR_Y(g). \tag{1}
$$


Indeed, points outside the closed set $Y$ cannot be chain recurrent for $g\circ r$, because the last step of a sufficiently small chain cannot reach such a point. Applying the uniformly continuous retraction to sufficiently small chains for $g\circ r$ gives arbitrarily small $g$-chains in $Y$. The reverse inclusion is immediate.

### 1. Two trapping cycles on a retract

Fix $\varepsilon>0$. We show that the set of maps $H$ such that every point of $CR(H)$ has a distinct point of $CR(H)$ at distance less than $\varepsilon$ contains a dense open subset of $C(X,X)$.

Given $f\in C(X,X)$ and $\omega>0$, choose $\delta<\min(\omega/6,\varepsilon/12)$ so small that $d(a,b)<\delta$ implies $d(f(a),f(b))<\omega/6$. Take a $\delta$-small retraction $r$ onto a perfect compact ANR $Y$. Define $g=(r\circ f)|_Y$ and $F=g\circ r:X\to X$. Then $d_\infty(F,f)<\omega/3$. By (1), $CR_X(F)=CR_Y(g)$. Choose a finite $\varepsilon/4$-net $p_1,\dots,p_m$ of that nonempty compact set. Upper semicontinuity lets us choose $\tau>0$ such that, for every $H$ in the uniform ball $B(F,2\tau)$,


$$
H\in B(f,\omega),\qquad CR(H)\subseteq\bigcup_i B_X(p_i,\varepsilon/3). \tag{2}
$$



The following local perturbation follows the trapping-cycle idea of the original authors' Proposition 6.5, but is carried out only on the retract $Y$. Embed $Y$ isometrically as a closed subset of the Banach space $C(Y,\mathbb R)$ using the distance functions. The ANR property provides a retraction $R:O\to Y$ from an open neighborhood of $Y$. By compactness, there exists $\kappa>0$ such that


$$
y\in Y,\quad \lVert u-y\rVert<\kappa
\quad\Longrightarrow\quad u\in O,\quad d(R(u),y)<\tau.
$$



For each $i$, take a positive-length $\kappa/4$-chain $x_{i,0}=p_i,\dots,x_{i,\ell_i}=p_i$ in $Y$. For each indexed position $j=0,\dots,\ell_i-1$ and each $s\in\{1,2\}$ choose points $z_{i,j,s}\in Y$, all pairwise distinct, with


$$
d(z_{i,j,s},x_{i,j})<\min(\varepsilon/12,\kappa/4),\qquad
d(g(z_{i,j,s}),g(x_{i,j}))<\kappa/4.
$$


Every nonempty open neighborhood in the perfect space $Y$ contains infinitely many points, so these finitely many distinct choices exist even if a chain revisits the same point or passes through a branch point or an endpoint.

Write $a=(i,j,s)$ and $a^+=(i,j+1\bmod\ell_i,s)$. The triangle inequality gives $d(g(z_a),z_{a^+})<3\kappa/4$. Choose pairwise disjoint relatively open metric balls $U_a$ about $z_a$ and smaller positive-radius closed balls $K_a\subset U_a$ centered at $z_a$ such that


$$
d(g(y),z_{a^+})<\kappa\quad(y\in U_a),\qquad
K_{i,0,s}\subset B_Y(p_i,\varepsilon/6).
$$


Choose continuous functions $\lambda_a:Y\to[0,1]$ equal to one on $K_a$ and zero outside $U_a$, using a radial ramp. In the Banach space define


$$
g_1(y)=R\big((1-\lambda_a(y))g(y)+\lambda_a(y)z_{a^+}\big)
\quad(y\in U_a),
$$


and put $g_1=g$ outside their union. The input of $R$ is within $\kappa$ of $g(y)$, so this is well-defined and moves the image by less than $\tau$. The functions glue continuously as the bumps vanish at the boundaries of $U_a$. Hence $d_\infty(g_1,g)<\tau$, and


$$
g_1(K_a)=\{z_{a^+}\}\subset\operatorname{int}_Y K_{a^+}. \tag{3}
$$



### 2. Pullback and persistence in the ambient mapping space

Set $G=g_1\circ r$ and $L_a=r^{-1}(K_a)$. These are pairwise disjoint nonempty compact sets in $X$. Since $r$ fixes $Y$, (3) implies


$$
G(L_a)\subset r^{-1}(\operatorname{int}_Y K_{a^+})
\subseteq\operatorname{int}_X L_{a^+}. \tag{4}
$$


This is the crucial strict inclusion: the compact image is contained in an open subset of the ambient space. All these finitely many inclusions therefore persist under sufficiently small uniform perturbations of $G$ by arbitrary maps from $X$ to itself. As $d_\infty(G,F)<\tau$, there is an open neighborhood $\mathcal N$ of $G$ inside $B(F,2\tau)$ where (4) continues to hold with $H$ in place of $G$. Also,


$$
L_{i,0,s}\subset B_X(p_i,\varepsilon/4),
$$


because the displacement of $r$ is less than $\varepsilon/12$.

For $H\in\mathcal N$, the map $H^{\ell_i}$ sends each nonempty compact set $L_{i,0,s}$ into itself. Its restriction there has a chain recurrent point $q_{i,s}$. Expanding each chain step for $H^{\ell_i}$ into $\ell_i-1$ exact orbit steps and its last approximate step shows that $q_{i,s}\in CR_X(H)$. The two points $q_{i,1},q_{i,2}$ are distinct since the two compact sets are disjoint, and both are less than $\varepsilon/4$ from $p_i$.

Every $x\in CR(H)$ lies within $\varepsilon/3$ of some $p_i$ by (2). At least one of $q_{i,1},q_{i,2}$ differs from $x$, and its distance from $x$ is at most the sum of those two bounds, less than $\varepsilon$. Thus every map in $\mathcal N\subseteq B(f,\omega)$ has the desired property. The union of the neighborhoods constructed for arbitrary $f,\omega$ is dense and open. Intersect these open dense subsets for $\varepsilon=1/n$, $n\ge1$. Since $C(X,X)$ is complete, the intersection is residual, and its maps have nonempty compact chain recurrent sets without isolated points. This proves the first assertion.

### 3. Zero-dimensionality and the two cones

If the retracts are perfect finite polyhedra, Theorems 2.5 and 3.3 of Krupski–Omiljanowski–Ungeheuer give generic zero-dimensionality of $CR(f)$ on $X$. Intersect that dense $G_\delta$ with the residual set just established. A nonempty perfect zero-dimensional compact metrizable space is homeomorphic to the Cantor set.

Let $A$ be any nonempty compact zero-dimensional metrizable space and let $q:A\times[0,1]\to X$ be its cone quotient, identifying $A\times\{0\}$ to one point. For arbitrarily small $\delta>0$, choose a finite clopen partition $A=A_1\sqcup\cdots\sqcup A_k$ of sufficiently small mesh and a representative $a_i\in A_i$. Then


$$
r(q(a,t))=q(a_i,t),\qquad a\in A_i,
$$


is continuous: the underlying product map is continuous on the clopen pieces and descends through the quotient, including at the apex. It retracts onto the finite tree $q(\{a_1,\dots,a_k\}\times[0,1])$, a nonempty perfect polyhedron (an interval if $k=1$). The uniform continuity of $q$ guarantees $d_\infty(r,\operatorname{id}_X)<\delta$ for a sufficiently fine partition, using the given compatible metric on $X$. Both the harmonic sequence $\{0\}\cup\{1/n:n\ge1\}$ and the Cantor set satisfy the hypothesis on $A$. This completes the proof.

## Related Work

The original paper's [Theorems 2.5, 3.3 and 5.1](https://arxiv.org/pdf/1312.7324v1#page=4) establish generic zero-dimensionality by small retractions and include cones of suitable compacta. Its [Proposition 6.5, pp. 14–16](https://arxiv.org/pdf/1312.7324v1#page=14), Theorem 6.6 and Corollary 6.7 establish generic perfectness, and then Cantor chain recurrent sets, when the ambient space itself has the specified ANR or local-connectivity property. The two fans in Question 10.3 fail local connectedness at points away from the apex. A direct application of the original perfectness theorem does not cover them. The additional step in this note is (4), transferring strict trapping inclusions from the approximating ANR into the ambient mapping space. In contrast, merely approximating maps by maps whose chain recurrent sets are perfect would establish density, not residuality. The trap-generation construction, retraction identity, upper semicontinuity and generic zero-dimensionality used here are all prior ingredients.

Illanes and Krupski, [*On local fixed or periodic point properties*](https://doi.org/10.1007/s11784-015-0214-7), arXiv:1401.0041v1 ([30 December 2013](https://arxiv.org/pdf/1401.0041v1#page=1)), establish local periodic point properties of the harmonic fan; the generic Cantor property in Question 10.3 is different. Kościelniak, Mazur, Oprocha and Kubica, [*Shadowing is generic on various one-dimensional continua with a special geometric structure*](https://doi.org/10.1007/s12220-019-00280-6), Theorem 23, develop a related small-arc-retraction approach to generic bi-shadowing on certain chainable continua. Kato's [trajectory reconstruction theorem](https://arxiv.org/abs/2009.01482) uses the known zero-dimensional chain-recurrence class. Karasová and Vejnar, [*Chaos on Peano continua*](https://doi.org/10.3934/dcds.2026081), investigate generic approximation by locally constant maps and exact Devaney chaos in the Peano setting, rather than perfectness on the non-locally-connected fans considered here. No claim is made about generic density of periodic points or the separate Question 10.2.

## References

- P. Krupski, K. Omiljanowski and K. Ungeheuer, *Chain recurrent sets of generic mappings on compact spaces*, Topology and its Applications **202** (2016), 251–268, [DOI](https://doi.org/10.1016/j.topol.2016.01.015), [arXiv:1312.7324v1](https://arxiv.org/abs/1312.7324v1) (2013).
- L. Block and J. E. Franke, *The chain recurrent set, attractors, and explosions*, Ergodic Theory and Dynamical Systems **5** (1985), 321–327, [DOI](https://doi.org/10.1017/S0143385700002972).
- A. Illanes and P. Krupski, *On local fixed or periodic point properties*, Journal of Fixed Point Theory and Applications **17** (2015), 495–505, [DOI](https://doi.org/10.1007/s11784-015-0214-7), [arXiv:1401.0041v1](https://arxiv.org/abs/1401.0041v1).
- P. Kościelniak, M. Mazur, P. Oprocha and Ł. Kubica, *Shadowing is generic on various one-dimensional continua with a special geometric structure*, Journal of Geometric Analysis **30** (2020), 1836–1864, [DOI](https://doi.org/10.1007/s12220-019-00280-6).
- H. Kato, *Takens-type reconstruction theorems of one-sided dynamical systems*, Nonlinearity **36** (2023), 1571–1592, [DOI](https://doi.org/10.1088/1361-6544/acb396), [arXiv:2009.01482](https://arxiv.org/abs/2009.01482).
- K. Karasová and B. Vejnar, *Chaos on Peano continua*, Discrete and Continuous Dynamical Systems **55** (2026), 132–149, [DOI](https://doi.org/10.3934/dcds.2026081), [arXiv:2509.01340](https://arxiv.org/abs/2509.01340).

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the original question and the related literature within the stated scope.
