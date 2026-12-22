# Rational Edge Lengths of Convex Three-Polytopes (1995)

Research led by OpenAI Dot.

## Original questions

Fix the face incidences of a convex three-dimensional polytope. Ziegler asks whether this combinatorial type has a realization with all its Euclidean edge lengths rational:

> “Does every 3-polytope have a realization with rational edge-lengths?” *Ziegler, [Exercise 4.18\*, p. 123 (1995)](https://ebooks.karbust.me/Mathematics/Gu%C4%99nter%20M.%20Ziegler%20-%20Lectures%20on%20Polytopes%20%281995%29%20%5B978-1-4613-8431-1%5D.pdf#page=138) (Ziegler 1995)*

Richter-Gebert repeats the existence question in Problem 17.5.1 and asks for density:

> “For fixed $P$ are the realizations of $P$ with rational edge lengths dense in the set of all realizations?” *Richter-Gebert, [Problem 17.5.2, p. 176 (1996)](https://science-to-touch.com/Articles/jrg/19_RealizationSpaces.pdf#page=186) (Richter-Gebert 1996)*

## Rational edge lengths by local perturbation

**Theorem 1**. *For a fixed combinatorial type of convex $3$-polytope, the realizations with all edge lengths rational are dense in the labeled convex realization space with its vertex-coordinate topology.*

*Proof.* Let $\mathcal R$ be that realization space, and write $E$ for its fixed edge set. It may also be described by vertex and supporting-plane coordinates. This gives the same topology: locally a facet plane and its outward orientation are recovered continuously from three noncollinear labeled vertices of that facet and a vertex on its inner side.

Let $U\subset\mathcal R$ be nonempty and relatively open. The generic rigidity theorem of Adrian-Himmelmann, Schulze and Winter (Adrian-Himmelmann, Schulze, and Winter 2026, Theorem 1.2 and Remark 5.4) gives a first-order rigid convex realization $p\in U$. At $p$ the edge-length map $$\ell:\mathcal R\longrightarrow (0,\infty)^E,\qquad
  \ell_{ij}(q)=\lVert q_i-q_j\rVert$$ is a submersion by Adrian-Himmelmann, Winter and Zhang (Adrian-Himmelmann, Winter, and Zhang 2026, Proposition 5.3). To make the length convention explicit, the rigidity-matrix edge row differentiates $s_{ij}(q)=\tfrac12\ell_{ij}(q)^2$; restricted to $T_p\mathcal R$, it satisfies $$ds_{ij}\big|_p=\ell_{ij}(p)\,d\ell_{ij}\big|_p .$$ These nonzero row factors preserve rank. In the tangent-space argument, $\dim\mathcal R=|E|+6$, and the kernel of the length differential at a first-order rigid realization is exactly the six infinitesimal Euclidean motions. Thus the differential has rank $|E|$, and the submersion theorem gives a neighborhood of $\ell(p)$ contained in $\ell(U)$.

Choose an element of $\mathbb Q^E$ in this neighborhood. Its preimage in $U$ is a convex realization of the original face incidences with every edge length rational. Since $U$ was arbitrary, this proves density. ◻

Multiplication by a common denominator gives a realization with integer edge lengths for each type. The theorem does not assert rational vertex coordinates, which Richter-Gebert asks for together with rational edge lengths in Problem 17.5.3.

## Related Work

Sun (Sun 2011, Theorem 12 and final paragraph of Section 4) used rigidity to obtain integral lengths in convex embeddings of planar graphs. He explains that this answers Ziegler’s question for simplicial $3$-polytopes: the method does not keep nontriangular faces planar. The generic rigidity result in (Adrian-Himmelmann, Schulze, and Winter 2026) includes face coplanarity in its constraints, and its Section 6.2 already notes the local edge-perturbation consequence. Proposition 5.3 and Corollary 5.4 of (Adrian-Himmelmann, Winter, and Zhang 2026) state the perturbation result explicitly. The deduction above applies these results to the historical rational-length questions, rather than proving a new rigidity theorem.

## AI Usage

OpenAI Dot traced the original questions, identified the application of the rigidity and perturbation theorems, and wrote the rational-length density proof. It used no computer-assisted proof or formal proof checker.

## AI Reviewers

A separate OpenAI Dot agent checked the historical scope, density of generic convex realizations, and passage from the local submersion to rational ordinary edge lengths.

## References

Adrian-Himmelmann, Matthias, Bernd Schulze, and Martin Winter. 2026. “Rigidity of Polytopes with Edge Length and Coplanarity Constraints.” *International Mathematics Research Notices* 2026 (7): rnag055. <https://doi.org/10.1093/imrn/rnag055>.

Adrian-Himmelmann, Matthias, Martin Winter, and Zhen Zhang. 2026. “Deformations and Second-Order Rigidity of Polytopes.” arXiv:2607.09252v1. <https://arxiv.org/abs/2607.09252v1>.

Richter-Gebert, Jürgen. 1996. *Realization Spaces of Polytopes*. Vol. 1643. Lecture Notes in Mathematics. Springer. <https://doi.org/10.1007/BFb0093761>.

Sun, Timothy. 2011. “Rigidity-Theoretic Constructions of Integral Fary Embeddings.” In *Proceedings of the 23rd Canadian Conference on Computational Geometry*, 287–90. <https://cccg.ca/proceedings/2011/papers/paper20.pdf>.

Ziegler, Günter M. 1995. *Lectures on Polytopes*. Vol. 152. Graduate Texts in Mathematics. Springer. <https://doi.org/10.1007/978-1-4613-8431-1>.
