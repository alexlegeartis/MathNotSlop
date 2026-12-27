> DeVos's second question, posted 15 July 2008, asks whether every edge-colored tournament has either a rainbow directed cycle or a vertex reaching every other vertex by a monochromatic path. See the [dated source](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles); the question was repeated at REGS 2011.
>
> [Original question](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles)

# One changed color

The earlier four-color example of Galeana-Sánchez and Rojas-Monroy (Galeana-Sánchez and Rojas-Monroy 2004) (Figure 1) has no rainbow triangle but does have a rainbow directed cycle of length four. It has the following orientation and coloring after *one* change: the bold arc $2\to5$ is recolored from $4$ to $1$. All other arcs and colors are exactly those of the prior figure. $$\begin{array}{c|l}
\text{Color}&\text{Arcs}\\\hline
1&3\to4,\ 6\to1,\ 1\to4,\ 3\to6,\ \mathbf{2\to5}\\
2&2\to3,\ 5\to6,\ 6\to2\\
3&1\to2,\ 4\to5,\ 5\to1\\
4&1\to3,\ 2\to4,\ 3\to5,\ 4\to6
\end{array}$$ The fifteen arcs constitute a tournament, with labels considered modulo six.

The nontrivial monochromatic paths follow directly from the color classes: color one has $3\to6\to1\to4$ and $3\to4$, with the separate arc $2\to5$; color two has $5\to6\to2\to3$; color three has $4\to5\to1\to2$; color four has $1\to3\to5$ and $2\to4\to6$. In particular, vertex $i$ cannot reach its cyclic predecessor $i-1$, and can reach every other vertex, by a monochromatic path. There is neither a monochromatic source nor a monochromatic sink.

# Complete cycle certificate

Normalize each directed simple cycle to start at its least label. The table gives all directed triangles and quadrangles, with their color words. $$\begin{array}{c|c@{\qquad}c|c}
125&313&1235&3243\\
135&443&1236&3211\\
136&411&1245&3433\\
145&133&1246&3441\\
146&141&1256&3121\\
236&212&1345&4133\\
246&442&1346&4141\\
256&122&1356&4421\\
&&1456&1321\\
&&2346&2142\\
&&2356&2422\\
&&2456&4322
\end{array}$$ The lists are obtained by following the displayed outgoing arcs at each possible least vertex. Every word has a repeated color, and a longer directed cycle cannot be rainbow with four colors. Restoring the earlier color four on $2\to5$ restores the rainbow quadrangle $1256$ with color word $3421$. This explains exactly why the previous construction alone did not settle the arbitrary-cycle extension.

# Arbitrary orders and additional colors

Replace each vertex by a nonempty transitive tournament, coloring internal edges from the four colors in any way. Give all intercluster edges their base orientation and color. A monochromatic path between separate clusters projects to a monochromatic directed walk and hence a path in the base tournament, so it cannot reach the predecessor cluster from any vertex. A rainbow directed cycle entirely inside a cluster is impossible by transitivity. Any other such cycle projects, suppressing consecutive repetitions of cluster labels, to a nonempty directed closed walk of distinct-colored edges. This contains a rainbow directed simple cycle in the base, impossible. These blowups give examples for every order $n\ge6$. For any prescribed number of colors at least four, enlarge one cluster enough to assign each additional color to an internal edge. The projection argument is unchanged.

# Related Work

The exact second question of (DeVos 2008), repeated at ("Monochromatic Sources or Rainbow Cycles" 2011), was posed after the 2004 four-color no-rainbow-triangle result. The REGS 2011 results report other restrictions, not a fully colored no-rainbow-cycle counterexample. We credit the prior orientation and fourteen unchanged colors, and do not claim a new counterexample to the three-color conjecture of Sands, Sauer and Woodrow (Sands, Sauer, and Woodrow 1982). Exact contemporary searches, the catalogue and Left to Solve found no earlier published solution of the generalized question. No absolute historical firstness is asserted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot independently found the coloring by constrained finite search, retrieved and compared the 2004 publisher figure, derived complete cycle and reachability certificates and proved the transitive blowup extension. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent root-agent mathematical/source audit replayed all 8 directed triangles, 12 quadrangles, reachability sets and the earlier rainbow quadrangle.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale (Kravatskiy and Oseledets 2026).

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-devos2008 .csl-entry}
DeVos, Matt. 2008. "Monochromatic Reachability or Rainbow Triangles." <https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles>.
:::

::: {#ref-galeana2004 .csl-entry}
Galeana-Sánchez, Hortensia, and Rocío Rojas-Monroy. 2004. "A Counterexample to a Conjecture on Edge-Coloured Tournaments." *Discrete Mathematics* 282: 275--76. <https://doi.org/10.1016/j.disc.2003.11.015>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-regs2011 .csl-entry}
"Monochromatic Sources or Rainbow Cycles." 2011. <https://dwest.web.illinois.edu/regs/msourcyc.html>.
:::

::: {#ref-ssw1982 .csl-entry}
Sands, Bill, Norbert Sauer, and Robert Woodrow. 1982. "On Monochromatic Paths in Edge-Coloured Digraphs." *Journal of Combinatorial Theory, Series B* 33: 271--75.
:::
:::
