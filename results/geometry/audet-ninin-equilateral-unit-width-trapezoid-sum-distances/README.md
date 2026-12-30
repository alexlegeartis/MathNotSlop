# The Trapezoid Maximizes the Sum of Vertex Distances in Equilateral Polygons of Fixed Width (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Jordan Ninin's [doctoral thesis (2010), Conjecture 5.1.10, p. 106](https://theses.hal.science/tel-00580651) asks whether the sum of all pairwise vertex distances in a convex equilateral $(2m+1)$-gon of unit width is maximized by a particular marked trapezoid. The question is restated as Conjecture 9 (Section 4, p. 11) of the [revised author manuscript](https://paperzz.com/doc/8868213/equilateral-unit-width-convex-polygons) of [Audet and Ninin, Journal of Global Optimization 56 (2013), 1007–1016](https://doi.org/10.1007/s10898-011-9780-4), published online in 2011.

## Result and scope

For every odd $n=2m+1\ge3$, the maximum is attained by the two rows

$$
(jc_*,0),\quad 0\le j\le m;\qquad
((i-\tfrac12)c_*,1),\quad 1\le i\le m,\qquad
c_*=\frac{2}{\sqrt3}.
$$

The explicit maximum is

$$
\frac{c_*m(m+1)(2m+1)}6+
\sum_{i=1}^{m}\sum_{j=0}^{m}
\sqrt{1+c_*^2(i-j-\tfrac12)^2}.
$$

The marked trapezoid (triangle if $m=1$) is the unique maximizer up to congruence and cyclic rotation or reversal of the marks. If collinear subdivisions are forbidden, this is the sharp supremum, with an explicit strictly convex approximation.

The argument bounds the horizontal deficits and mean displacement of the two boundary chains, uses convex majorization for the projected vertices, and compares the resulting convex functions of the common side length. A uniform estimate handles all larger parameters; eight small parameters require only finite rational comparisons using integer-square bounds.

The earlier maximal perimeter theorem and its equality case, the diameter and area extrema, and the numerical calculations for $n=5,7,9$ belong to Audet and Ninin. The result here proves the separate sum-distance conjecture for every odd order.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the complete proof, the exact finite comparisons and the relevant prior work.
