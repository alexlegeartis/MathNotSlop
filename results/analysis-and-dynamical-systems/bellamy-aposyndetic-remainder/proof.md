# Original question

The signed New Scottish Book problem 924 [@bellamy manuscript PDF p. 53] asks whether $\beta M\setminus M$ is aposyndetic whenever $M$ is an open $n$-manifold, $n\ge2$, and this remainder is connected. The manuscript is dated 13 December 1975; the edited reproduction [@mauldin p. 320] gives 11 December. It is also Houston Problem 167, still listed as open in [@tbe]. We use usual Hausdorff second-countable manifolds without boundary.

::: theorem
**Theorem 1**. *For every connected noncompact topological $n$-manifold $M$ with $n\ge2$, if $M^*=\beta M\setminus M$ is connected then $M^*$ is aposyndetic: given distinct $p,q\in M^*$, there is a subcontinuum of $M^*$ containing a relative neighborhood of $p$ and avoiding $q$.*
:::

# Finite-colored perforations

Choose continuous $f:\beta M\to[0,1]$ with $f(p)=0$, $f(q)=1$, and put $A=\{x\in M:f(x)\ge2/3\}$. Then $q\in\overline A^{\beta M}$. Choose a locally finite open refinement $(U_i)$ of order at most $n+1$ of a cover by precompact coordinate charts subordinate to the two open sets $\{f>1/3\}\cap M$ and $M\setminus A$. This uses the covering dimension $n$ of a metrizable manifold. Take a subordinate locally finite partition of unity and its map to the nerve.

Pass to barycentric coordinates $\psi_\sigma$ on the first barycentric subdivision of the nerve; positive coordinates at a point correspond to a chain of at most $n+1$ faces. Set $$F_\sigma=\{\psi_\sigma\ge1/(n+1)\},\qquad
 W_\sigma=\{\psi_\sigma>1/[2(n+1)]\}.$$ Here $F_\sigma\subset W_\sigma\subset\bigcap_{i\in\sigma}U_i$, the closed $F_\sigma$ are compact, and both families are locally finite. The union of the $F_\sigma$ covers $M$, and $W_\sigma$ of the same face cardinality are pairwise disjoint. Retain the $F_\sigma$ meeting $A$; their corresponding $U_i$ all lie in $\{f>1/3\}$.

Inside a chart containing $W_\sigma$, cover the compact $F_\sigma$ by finitely many closed grid cubes $D_{\sigma j}$ strictly inside slightly enlarged closed cubes $E_{\sigma j}\subset W_\sigma$. This is possible by sufficiently small grid mesh. Color the grid centers by their residues modulo three in each coordinate and combine these colors with $|\sigma|$. Choose enlargement small enough that enlarged cubes in the same grid color are disjoint. Thus each of finitely many colors consists of pairwise disjoint, locally finite outer cubes. The inner cubes together cover $A$. For some color $q$ belongs to the $\beta M$ closure of the union of its inner cubes, since there are only finitely many colors. Retain this color, write $E=\bigcup_jE_j$, and set $$C=M\setminus\bigcup_j\operatorname{int}E_j.$$ The sets $C,E$ and $\bigcup_jD_j$ are closed by local finiteness. Normality of $M$ separates the disjoint closed sets $C$ and $\bigcup_jD_j$, so their $\beta M$ closures are disjoint; hence $q\notin\overline C^{\beta M}$. Since $E\subset\{f>1/3\}$, $p\notin\overline E^{\beta M}$. As $C\cup E=M$, $p$ lies in the interior of $\overline C^{\beta M}$. The bounded Tietze extension theorem identifies $\beta C$ with this closure, so it remains to show $C^*=\beta C\setminus C$ connected.

# Connected ends survive the perforations

We first recall the elementary tail property of the connected remainder. For each compact $K\subset M$, there is a compact $L$ such that all points outside $L$ lie in one component of $M\setminus K$. Otherwise split the open components of $M\setminus K$ into two unions $U,V$ neither relatively compact. If two components are not relatively compact this is immediate; if exactly one is not relatively compact, the union of the others must escape every compact. If all components are relatively compact, select distinct components successively outside an increasing compact exhaustion containing the closures of the earlier selected components, and divide them alternately. For a compact $L_0$ containing $K$ in its interior, $U\setminus\operatorname{int}L_0$ and $V\setminus\operatorname{int}L_0$ are disjoint closed subsets of $M$, both not relatively compact. They cover the complement of $\operatorname{int}L_0$, so their disjoint $\beta M$ closures split $M^*$ into two nonempty closed sets, a contradiction. The relevant components are path connected, since $M\setminus K$ is open in a manifold.

The set $C$ is path connected: join any two of its points by a path in $M$. Its compact image meets finitely many of the locally finite outer cubes. For each cube replace the portion between first and last contact with a path on its boundary, which is homeomorphic to $S^{n-1}$ and path connected. The cubes are disjoint, so these replacements enter no other cube. The path ends in $C$.

Now fix compact $K\subset C$. Enlarge it in $M$ to $K'$ by adjoining the finitely many outer cubes meeting it. The tail property of $M$ gives compact $L$ containing all points outside one path-connected component of $M\setminus K'$ in the sense that $M\setminus L$ is contained in that component. Any two points of $C\setminus L$ can be joined in $M\setminus K'$. Make the same finitely many boundary detours; these avoid $K$ because any cube meeting $K$ was excluded from the original path. Thus all far points of $C$ can be joined in $C\setminus K$.

This property implies $C^*$ connected. If it were split into two nonempty closed parts, continuous $h:\beta C\to[0,1]$ could take values zero and one on the parts. Its intermediate band $\{1/3\le h\le2/3\}$ is compact and contained in $C$. Both extreme neighborhoods in $C$ meet the complement of every compact set, since their closures contain points of the remainder. Far points in different extreme neighborhoods could not be joined by a path avoiding the intermediate band, contradiction. Consequently $C^*$ is a continuum. It contains a relative neighborhood of $p$ in $M^*$ and avoids $q$, proving the theorem.

For completeness, connectedness of $M^*$ is equivalent to absence of a two-point compactification: any compactification is a continuous image of $\beta M$ over $M$, while a disconnected remainder can be partitioned into two clopen parts and each collapsed to one point. This gives the equivalent Houston formulation.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the finite-color perforation and end-detour argument and screened the original question and related work.

# AI Reviewers {#ai-reviewers .unnumbered}

Separate mathematical review checked the local finiteness, nerve coloring, normality and tail arguments. A related 1981 paper [@vandouwen] could not be inspected in full; the 1995 and current problem catalogues retain the question. No absolute priority or external peer review is claimed.
