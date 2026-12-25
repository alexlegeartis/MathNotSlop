# A dry characterization of arbitrary systems of pre-islands (2012)

## Original question

Let $U$ be finite nonempty, $U\in\mathcal C\subseteq\mathcal K\subseteq 2^U$, and $\mathcal C^*=\mathcal C\setminus\{\emptyset\}$. A nonempty $S\in\mathcal C$ is a pre-island for $h:U\to\mathbb R$ when $\min h(K)<\min h(S)$ for every cover $K$ of $S$ in the inclusion poset $\mathcal K$. In Section 6 of (Foldes et al. 2012), the authors ask for the analogue of their connective-domain characterization:

> “it remains an open problem to find an appropriate necessary and sufficient condition.”

## A witness-cycle criterion

Write $\operatorname{Cov}(S)$ for the covers of $S$. A prescribed $\mathcal H\subseteq\mathcal C^*$ is an exact pre-island system iff $U\in\mathcal H$ and the following choices can produce a directed graph without a directed cycle containing a strict edge:

- For each $S\in\mathcal H$ and $K\in\operatorname{Cov}(S)$, select $x\in K\setminus S$ and add strict edges $x\to s$ for every $s\in S$.

- For each $T\in\mathcal C^*\setminus\mathcal H$, select $K_T\in\operatorname{Cov}(T)$ and $t\in T$. Add weak edges $t\to k$ for every $k\in K_T$.

Necessity: for a realizing height, select a minimum point of each first cover; strict inequality places it outside $S$. A forbidden $T$ has a cover with equal minimum; its minimum point gives the weak edges. Heights forbid the stated cycles.

For sufficiency contract strongly connected components of the graph of all edges. No strict edge is internal to a component. Give each remaining edge weight 1 if strict, 0 otherwise. Assign each component the maximum path weight ending there, including length-zero paths. This integer height is weakly increasing along weak edges and strictly increasing along strict ones. Each required $S$ has a lower-minimum witness in each cover, while each forbidden $T$ has a cover whose minimum equals its own. Thus precisely $\mathcal H$ is realized. For fixed witnesses the minimum number of distinct levels is one plus the longest weighted path, which lower-bounds the levels and is attained by construction. Minimize over witness selections for the global minimum. Checking supplied witnesses is polynomial in the explicitly listed domain.

## A subset dynamic program

For $Y\subseteq U$ put $$M(Y)=\{S\in\mathcal C^*: S\subseteq Y,\
       \nexists K\in\operatorname{Cov}(S),\ K\subseteq Y\}.$$ Construct a DAG on subsets of $U$. Permit $X\to Y$ if $X\subsetneq Y$ and every $S\in\mathcal C^*$ newly contained in $Y$ (not contained in $X$) has $S\in\mathcal H$ exactly when $S\in M(Y)$. Then $\mathcal H$ is realizable iff a path goes from $\emptyset$ to $U$.

The upper level sets of any height, listed from highest to lowest threshold, form such a path: a set first becomes present at its minimum height, and is a pre-island exactly when no cover is present then. Conversely assign decreasing integer heights to successive differences of a path. This yields precisely the membership tested at first appearance. These maps are inverse on height weak orders, including ties. Shortest path and path counting therefore compute minimum levels and the number of realizing weak orders. The graph has $2^{|U|}$ vertices and fewer than $3^{|U|}$ edges; its tests use only explicit sets and covers, so recognition takes $O(3^{|U|}\operatorname{poly}(\text{input size}))$ time without enumerating all weak orders. No polynomial recognition is claimed.

## Related Work

The source gives necessary admissibility, realization by a containing system, maximal-family characterization and a dry criterion for connective domains. Its Example 2.11 shows why admissibility alone fails. The preprint and published version retain the unrestricted question. We add a strict-cycle criterion and bounded-state recognition algorithm, not a restatement of the existence of a real height map. Searches through December 2026 found no matching general criterion; priority is not asserted.

## AI Usage

OpenAI Dot derived the witness-cycle and subset-DAG characterizations and checked both directions and the counting bijection.

## AI Reviewers

The mathematical and source review was performed by OpenAI Dot; no human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-original" class="csl-entry">

Foldes, Stephan, Eszter K. Horváth, Sándor Radeleczki, and Tamás Waldhauser. 2012. “<span class="nocase">A general framework for island systems</span>.” <https://www.math.u-szeged.hu/~twaldha/cikkek/2015_4.pdf#page=13>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

</div>
