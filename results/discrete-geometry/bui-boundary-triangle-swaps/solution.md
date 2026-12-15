# Bui’s Boundary-Triangle Swap Conjecture (2025)

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Hong Duc Bui asked whether repeatedly swapping the apices of two overlapping triangles, based on distinct edges of a convex polygon, always terminates. The product of the assigned heights strictly decreases at each swap. This proves Bui's Conjecture 8.1 for every choice of swaps. The same argument applies to pyramids based on distinct facets of a convex polytope.

## The swap rule

Let $K$ be a convex polygon with noncollinear consecutive vertices with edges $E_1,\ldots,E_m$, and let $p_1,\ldots,p_m$ be distinct points in its interior. A state assigns $p_{\pi(i)}$ to $E_i$ for a permutation $\pi$. If two assigned triangles have overlapping interiors, the rule permits interchanging their apices. [Bui (2025), §8.2, Conjecture 8.1](https://arxiv.org/html/2508.04602v1#S8.SS2) asks whether the digraph of states and permitted swaps is acyclic.

In general position, any intersection other than a shared hull endpoint gives positive-area overlap. A transverse crossing of sides yields a common open sector. A vertex on another side or overlapping sides would require three collinear vertices, since the triangles share at most one vertex. Counting a shared endpoint as a conflict would allow immediate two-cycles for adjacent bases, contrary to Bui's stated swap rule.

## A decreasing product

**Theorem 1.** Every sequence of permitted swaps terminates after at most $m!-1$ steps. The same holds for pyramids based on the facets of any full-dimensional convex polytope, with a swap permitted when the pyramid interiors overlap.

*Proof.* For each facet $E_i$, choose an inward affine height $h_i$, zero on its supporting hyperplane and positive in $\operatorname{int}K$. Consider distinct $i,j$ and suppose the pyramid over $E_i$ with apex $p$ and the pyramid over $E_j$ with apex $q$ have a common interior point $x$.

Write $x=(1-t)a+tp$ with $a\in\operatorname{relint}E_i$ and $0<t<1$. Then $h_i(x)=t h_i(p)$ and $h_j(x)>t h_j(p)$ because $h_j(a)>0$. Using the representation of $x$ in the second pyramid gives the reverse inequality with $q$, so

$$
\frac{h_i(q)}{h_j(q)}
<\frac{h_i(x)}{h_j(x)}
<\frac{h_i(p)}{h_j(p)}.
$$

Consequently $h_i(q)h_j(p)<h_i(p)h_j(q)$. The swap replaces exactly these two factors in the positive product

$$
\Phi(\pi)=\prod_{i=1}^{m}h_i(p_{\pi(i)}).
$$

No state can recur, giving the bound. For points in general position in the plane the terminal state is a noncrossing boundary-triangle matching under the convention above. $\square$

The same ratio bounds hold weakly on the closed pyramids where $h_j>0$. After swapping, the bounds are strictly separated. Any common point must therefore have $h_j=0$; in the pyramid over $E_i$ this forces its apex coefficient to be zero, so the point belongs to $E_i\cap E_j$.

**Scope.** The conclusion is acyclicity of Bui's swap procedure, not the general existence of compatible triangulations of two arbitrary point sets ([Open Problems Project #38](https://topp.openproblem.net/p38)).

## AI Usage

OpenAI Dot assisted with finding, checking, and writing the argument.

## Reference

Hong Duc Bui. *On existence of a compatible triangulation with the double circle order type*. [arXiv:2508.04602v1](https://arxiv.org/html/2508.04602v1#S8.SS2), 2025, §8.2.
