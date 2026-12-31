# The inverse problem for higher-order Voronoi cells (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[McKewen and Roshchina (2019), Question 6.2, p. 12](https://arxiv.org/pdf/1912.05102v1#page=12), asked whether every polyhedron of dimension different from $n-1$ is a higher-order Voronoi cell in $\mathbb R^n$, and for the minimum number of sites required at a prescribed order.

## Result

Every nonempty proper polyhedron of dimension different from $n-1$ has a finite higher-order Voronoi realization. For codimension $c\ge2$ and $m$ relative facets, the exact total site minimum is $\max\{k+2,c+2+m\}$ at any order $k\ge2$. For a full-dimensional simplex, the minimum is $k+n+1$ when $k\ge n+1$, while no realization exists for $2\le k<n+1$. The ordinary order-one case is different.

For general full-dimensional polytopes at fixed order, a bounded family of finite polynomial feasibility tests characterizes the exact minimum or infeasibility. It yields an exact decision for algebraic input, not a closed-form count or efficiency guarantee.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the constructions, lower bounds and finite feasibility criterion, and examined the original problem and related literature.

## AI Reviewers

Two independent OpenAI Dot reviewers, one working blind to the other's review, checked the exact original question, the constructions and lower bounds, the finite feasibility test and related literature.
