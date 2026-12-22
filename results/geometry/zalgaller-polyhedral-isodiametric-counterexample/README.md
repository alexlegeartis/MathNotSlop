# Zalgaller’s Polyhedral Isodiametric Conjecture (2009)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

Zalgaller proposed area-maximizing pyramids for convex polyhedra with an even number of vertices and a prescribed intrinsic diameter.

> For each $n=1,2,\ldots$, in the class of closed convex polyhedra with unit geodesic diameter and $2n+2$ vertices, the pyramid $M(n)$ has the greatest surface area.
>
> Viktor A. Zalgaller, [§2.4, p. 1075](https://www.emis.de/journals/SMZ/2009/05/1070.pdf#page=6) (2009), our translation from the Russian.

## Result

No. A regular nonagonal pyramid of height $1/20$ and base circumradius $1$, scaled to intrinsic diameter $1$, has greater surface area than Zalgaller's proposed ten-vertex maximizer $M(4)$. This refutes the fixed-vertex conjecture, not Alexandrov's separate double-disk conjecture.

## Related Work

[Zalgaller (2005)](https://www.mathnet.ru/eng/znsl293) had already proved the tetrahedral case. The [2024 AIM workshop background, p. 2](https://aimath.org/~farmer/tmp/Intro_P5Alexandrov.pdf#page=2) discusses the exact fixed-vertex conjecture as a possible route to Alexandrov's problem and notes the diameter identity for doubled convex planar sets. The [workshop report](https://aimath.org/pastworkshops/symmetrybreakingrep.pdf) lists Alexandrov's problem but reports no result on Zalgaller's pyramids. Alexandrov's global inequality $A/D^2\leq\pi/2$ and its double-disk equality case are separate. See [Freitas and Krejčiřík (2015)](https://arxiv.org/abs/1406.0811) for ellipsoids and [Shioya (2015)](https://arxiv.org/abs/1407.8275) for a general upper estimate. The present counterexample does not refute Alexandrov's inequality or identify the ten-vertex maximizer.


OpenAI Dot constructed the shallow-pyramid counterexample, derived the uniform intrinsic-diameter estimate, and proved the strict area comparison from the source equations. No Lean formalization is claimed.


An independent OpenAI reviewer checked the original conjecture, the lateral-development equations, the exact numerical inequalities, and the surface path and scaling arguments.

