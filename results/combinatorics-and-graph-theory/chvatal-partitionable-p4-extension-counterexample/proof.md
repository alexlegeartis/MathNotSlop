::: slopquestion
Must each induced four-vertex path in a partitionable graph other than the five-cycle extend to an induced five-vertex path or its complement?
:::

A graph is partitionable if it has $rs+1$ vertices and deleting any vertex leaves a partition into $r$ cliques of size $s$ and one into $s$ stable sets of size $r$ [@c00].

::: theorem
**Theorem 1**. *Problem 3.3 is false under the ordinary induced-containment interpretation. There are counterexamples of every order $r^2+1$ for odd $r\ge3$.*
:::

First use the vertices of $\mathbb Z/10\mathbb Z$. Include all edges of difference $\pm3,\pm4$, and only one additional antipodal edge, $\{3,8\}$. This is precisely an instance of the rotational construction of Chvátal--Graham--Perold--Whitesides [@cgpw]. For any deleted vertex $w$, set $t=w+1$ modulo 10. The sets $\{t+a,t+a+3,t+a+6\}$ for $a=0,1,2$ give a clique partition; the sets $\{t+3b,t+3b+1,t+3b+2\}$ for $b=0,1,2$ give a stable partition. Neither uses antipodal pairs. The vertices $0,3,8,5$ induce a path in that order. Every outside vertex has two neighbors in the path, as the following exact table shows: $$\begin{array}{c|cccccc}
v&1&2&4&6&7&9\\\hline
N(v)\cap Q&8,5&8,5&0,8&0,3&0,3&3,5
\end{array}$$ All five-vertex extensions therefore have $3+2=5$ edges. A path has four edges; its complement has six. No extension is a five-cycle either, since that would require the new vertex to meet both endpoints $0,5$. This proves the literal counterexample.

# An infinite family

Let $r\ge3$ be odd, $n=r^2+1=2d$ with $d$ odd. In $\mathbb Z/n\mathbb Z$ impose edge differences $A=\{\pm jr:1\le j<r\}$ and nonedge differences $B=\{\pm j:1\le j<r\}$. These sets are disjoint, avoid $0,d$, and each is disjoint from its translate by $d$. For $B$ this follows from $2(r-1)<d$. For $A$, a difference congruent to $d$ would be an odd multiple of $d$ of magnitude at most $2r(r-1)<4d$; divisibility by $r$ and $\gcd(r,d)=1$ leave only $r=3$ and magnitude $3d$, which exceeds 12. The orbits of negation and translation by $d$ away from $0,d$ have size four, consisting of $\{x,-x,x+d,-x+d\}$ (since $d$ is odd). In each orbit select one opposite pair as edge differences and the other as nonedge differences, respecting $A$ and $B$. The disjointness properties just proved ensure consistency: neither pair has both forced labels, and opposing pairs cannot both be forced edges or both forced nonedges. Add arbitrary antipodal edges separately. The resulting graph is rotationally partitionable: after deleting $w$, the consecutive block starting at $t=w+1$ admits the clique columns $\{t+a+br:0\le b<r\}$ and the stable rows $\{t+br+a:0\le a<r\}$. Each antipodal pair consists of antitwins, meaning any other vertex sees exactly one of the pair. Choose the pair $\{r,r+d\}$ as an edge and $\{0,d\}$ as a nonedge. Then $(0,r,r+d,d)$ is an induced path. Each outside vertex has precisely two neighbors on it, one in each antipodal pair, giving the same obstruction without an exhaustive search.

# Scope

The classical rotational graphs and antitwins are not new [@cgpw; @maf; @ccgv]. The assertion on the problem webpage that every path extends to a path, antipath or five-cycle is likewise false under literal induced containment. This is not a counterexample to the actual 3-chaining theorem in [@c87]: consecutive induced four-vertex paths can share three vertices without their union inducing one of those three five-vertex graphs. The ten-vertex example already illustrates this by replacing the endpoint 5 by 1. The novelty claim is limited to the explicit path-extension answer; the full text of Maffray's paper was not available in our search.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the opposite-type antitwin obstruction and derived the unbounded family. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source definition and wording, exact ten-vertex partitions and neighbors, all odd-r orbits, and the distinction from 3-chaining.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
