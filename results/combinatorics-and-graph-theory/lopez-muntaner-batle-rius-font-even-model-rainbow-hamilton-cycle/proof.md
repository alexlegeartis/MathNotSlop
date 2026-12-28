# Rainbow Hamilton cycles in even-order super edge-magic models (2011)

## Question and context

López, Muntaner-Batle and Rius-Font (López, Muntaner-Batle and Rius-Font (2011), Q4.1) ask whether, for even $n$, a super edge-magic $n$-model of order $n$ has a super edge-magic spanning 2-regular graph. A model is a proper coloring of $K_n$ with exactly $n$ colors and an arbitrary ordering of them. A spanning 2-regular graph has $n$ edges, so the condition is precisely that it be rainbow. The source already discusses the obstruction at $n=4$ and an example at $n=6$.

## Related Work

Known harmonious abelian groups (Beals et al. (1991)) supply $n$ divisible by four, $n\ge8$, using the addition coloring on $\mathbb Z_2\times\mathbb Z_{n/2}$. Almost all $(n-1)$-colorings of sufficiently large even complete graphs contain a rainbow Hamilton path (Gould et al. (2022)), whose closing edge can be recolored with a new color. The explicit construction here covers all even orders from six onward, without an unspecified threshold, using the known semi-harmonious path (Akbari and Zare (2007/2013)).

## Theorem

For even $n\ge2$, an $n$-model of order $n$ containing a rainbow spanning 2-factor exists if and only if $n\ge6$. In the positive cases the factor can be chosen to be a Hamilton cycle.

## Proof

Write $n=2m$, and take vertices and colors in $\mathbb Z_{2m}$. Color each edge $xy$ by $x+y$. This is proper. The known semi-harmonious spanning path is
$$
1,m+1,2,m+2,\ldots,m-1,2m-1,m,0.
$$
Its consecutive colors are $m+2,m+3,\ldots,3m$ modulo $2m$, hence it uses every color except $c=m+1$ once.

Suppose $m\ge3$. The four-cycle $0,1,m,m+1,0$ alternates colors $1,c,1,c$. Interchange these two colors on that cycle. Properness holds because each vertex of the cycle already has both incident colors on the cycle itself. No path edge changes: the two $c$-colored edges are absent, $01$ joins its ends, and $m(m+1)$ is absent since the path neighbors of $m$ are $2m-1$ and $0$, neither equal to $m+1$. The edge $01$ now has missing color $c$. Closing yields a rainbow Hamilton cycle, and all $2m$ colors occur.

At order two no simple 2-regular graph exists. At order four a spanning 2-factor is a four-cycle. A diagonal meets at least one endpoint of each cycle edge, so if the four edges were all differently colored, that diagonal could receive none of the four available colors.

This answers Question 4.1; the different maximum-number question 4.2 is not claimed.

## AI Usage
An OpenAI research agent derived the four-edge color interchange, verified the explicit all-order construction and screened the historical question and related literature.

## AI Reviewers
Independent OpenAI Dot mathematical and source/priority review checked the exact question, the four-edge interchange, the small exceptions, and the known harmonious and semi-harmonious constructions. No Lean formalization is claimed.
