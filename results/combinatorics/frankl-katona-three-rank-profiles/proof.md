# Original question

For a family of subsets, its profile records the number of members of each size. A Sperner family is an antichain under inclusion. In (Frankl and Katona 1985, sec. 8, p. 242), Frankl and Katona ask about $k$-wise intersecting Sperner families:

> We conjecture that all dominating vertices have one or two non-zero coordinates.

Their Definition 1.1 uses coordinatewise domination by convex combinations of the dominating vertices. It is enough to find a nonnegative linear functional exceeding its maximum on all two-rank profiles.

# A three-rank witness

Work with complements, so no union of three members covers the ground. We use the convention allowing repetitions; for families of size at least three, this is equivalent to requiring the condition for distinct triples. Smaller families cannot meet the weight threshold below.

Split the eleven points into $A,B$ of sizes two and nine. Take $A$ itself, all sets $\{a\}\cup T$ with $a\in A$ and $T\in\binom B2$, and all of $\binom B4$. These form an antichain. A triple using $A$ covers at most eight points of $B$. A triple not using $A$ must use at least two of the 3-sets to cover both its points, and again covers at most eight points of $B$. Give sizes $2,3,4$ weights $42,42,31$ and all other sizes weight zero. This family has value $$42\left(1+2\binom92\right)+31\binom94=6972.$$

# The two-rank bound

Delete zero-weight ranks. For sizes 2 and 3, the LYM inequality bounds the size by $\binom{11}3=165$, giving value at most $6930$. Equality is possible: all 3-sets avoid a three-member cover.

Write $\mathcal F$ for the 4-sets and $m=|\mathcal F|$. Frankl’s 3-wise Erdős–Ko–Rado theorem (Frankl 1976) gives $m\le\binom{10}{6}=210$ on taking complements, since $11\ge3\cdot7/2$. For sizes 2 and 4, every 2-set must avoid the lower 2-shadow of $\mathcal F$. If $m=\binom x4>0$, then $4\le x\le10$ and the Lovász form of Kruskal–Katona (Lovász 1979) gives $$|\partial_2\mathcal F|\ge\binom x2
   = \frac{12m}{(x-2)(x-3)}\ge\frac{3m}{14}.$$ Thus the value is at most $42(55-3m/14)+31m=2310+22m\le6930$, also when $m=0$.

For sizes 3 and 4, the 3-sets avoid both $R=\partial_3\mathcal F$ and $$P=\{[11]\setminus(U\cup V): U,V\in\mathcal F,\ U\cap V=\varnothing\}.$$ The two forbidden families are disjoint: a 4-set containing a triple in $P$ would cover the ground together with a witnessing pair. The appendix verifies the inequality $$31m\le42(|R|+|P|).$$ Consequently the value is at most $31m+42(165-|R|-|P|)\le6930$. Complementing the ranks gives the stated counterexample.

# Related work and scope

The two-wise profile theorem of Erdős, Frankl and Katona (Erdős, Frankl, and Katona 1984) is unchanged. Gronau (Gronau 1980) studied the largest unweighted size for multiple intersection. Here the separating objective depends on rank; the claim is not a new unweighted maximum or a classification of the full profile polytope.

# AI Usage

OpenAI Dot selected and screened the question, found the three-rank family by exploring block profiles, then derived the two-shadow reduction and wrote and ran the exact integer branch certificate.

# AI Reviewers

A separate OpenAI research agent checked the original question, the witness, the shifting and shadow arguments, and independently replayed the certificate, obtaining $223$ nodes and $112$ bound leaves.

# Exact certificate for the 3- and 4-set case

An $ij$-shift, with $i<j$, replaces $j$ by $i$ in a member containing only $j$ of this pair if the replacement was absent. It preserves the no-three-cover property. If a cover appeared, undo all actual moves in a covering triple. This loses at most $i$. If it does lose $i$, some unchanged member $B$ contained $j$ but not $i$. Its $i$-replacement was present originally, or $B$ would have moved. Use that replacement and the undone members, which supply $j$.

Shifting does not increase $|R|$ or $|P|$. More precisely, the lower shadow of the shifted family is contained in the shifted lower shadow. For a triple containing neither or both of $i,j$, a new occurrence in the shadow was already possible. For one containing $j$ only, both versions occurred before, since its witnessing member either contains both or did not move. For one containing $i$ only, at least one version occurred before. The same statements hold for the family of 8-sets that can be expressed as disjoint-pair unions. In the case containing both $i$ and $j$, if one witnessing member moved, the other could not have moved and contains $j$ but not $i$. Undo the first move and use the previously present replacement of the second; the pair is still disjoint and has the same union. The $j$-only case uses the present replacement of the member containing $j$, and the $i$-only case just undoes a move if necessary. Complementation preserves the number of unions. Thus we may assume that $\mathcal F$ is shifted, i.e., an ideal in componentwise order on increasingly listed 4-sets.

Here is the complete mathematical recursion. Order the four-sets of $[11]$ first by the sum of their elements, then lexicographically. Write $\downarrow j,\uparrow j$ for the downset and upset of the $j$th four-set in componentwise order. Let $K(m)$ be the Kruskal--Katona lower bound for the three-shadow of an $m$-element four-uniform family, obtained by the canonical binomial expansion of $m$. Begin with $(A,E,R,P)=(\varnothing,\varnothing,\varnothing,\varnothing)$, where $A,E$ are the forced-in and forced-out four-sets and $R,P$ the forbidden triples described above.

At each node write $W=\binom{[11]}4\setminus(A\cup E)$, $a=|A|$, $r=|R|$, $p=|P|$ and $H=\min(210,a+|W|)$, using the cited three-wise intersection bound for 210. Verify $31a\le42(r+p)$. If
$
 31m\le42\bigl(\max(r,K(m))+p\bigr)\quad(a<m\le H),
$
end that branch. Otherwise choose the first $j\in W$ maximizing
$
 50\min\{|\downarrow j\cap W|,|\uparrow j\cap W|\}
             +|\downarrow j\cap W|+|\uparrow j\cap W|.
$
For the inclusion branch set $B=A\cup\downarrow j$, $R'=R\cup\partial_3(B)$, $P'=P$, and $E'=E$. For each pair of distinct members $u,v$ of $B$ with at least one outside $A$, let $q=[11]\setminus(u\cup v)$. If $|q|=3$ or $4$, add to $E'$ the upset of every four-set containing $q$; if $|q|=3$, also add $q$ to $P'$. Recurse on $(B,E',R',P')$ only when $B\cap E'=\varnothing$ and $|B|\le210$. Always recurse on $(A,E\cup\uparrow j,R,P)$ for the exclusion branch.

This finite recursion visits $223$ nodes, each passing the stated inequality at $a$, and has $112$ terminal bound leaves. All tests are cardinality comparisons and binomial expansion. Each possible shifted family follows a branch until its bound is proved or all decisions have been made, so the exact count verifies the desired inequality. For the witness, use $A_0=\{0,1\}$, $B_0=\{2,\ldots,10\}$, and the family consisting of $A_0$, every $\{a\}\cup t$ with $a\in A_0$, $t\in\binom{B_0}2$, and every member of $\binom{B_0}4$. Its distinct members form a no-three-cover antichain, and its weighted sum is $42(1+2\binom92)+31\binom94=6972$.







Erdős, Péter L., Peter Frankl, and Gyula O. H. Katona. 1984. “Intersecting Sperner Families and Their Convex Hulls.” *Combinatorica* 4: 21–34.





Frankl, Peter. 1976. “On Sperner Families Satisfying an Additional Condition.” *Journal of Combinatorial Theory, Series A* 20 (1): 1–11. <https://doi.org/10.1016/0097-3165(76)90073-X>.





Frankl, Peter, and Gyula O. H. Katona. 1985. “Polytopes Determined by Hypergraph Classes.” *European Journal of Combinatorics* 6 (3): 233–43. <https://doi.org/10.1016/S0195-6698(85)80033-0>.





Gronau, Hans-Dietrich O. F. 1980. “On Sperner Families in Which No $k$ Sets Have an Empty Intersection.” *Journal of Combinatorial Theory, Series A* 28 (1): 54–63. <https://doi.org/10.1016/0097-3165(80)90058-8>.





Lovász, László. 1979. *Combinatorial Problems and Exercises*. Amsterdam: North-Holland.




