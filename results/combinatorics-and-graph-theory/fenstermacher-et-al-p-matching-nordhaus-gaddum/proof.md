::: slopquestion
It would also be desirable to have Nordhaus-Gaddum type results for these parameters, i.e., to complete the following inequalities $$?\le\beta_P(G)+\beta_P(\overline G)\le?,
\qquad ?\le\beta_P(G)\cdot\beta_P(\overline G)\le?.$$
:::

# Definitions and sharp bounds

For a finite simple graph $G$, let $M$ be a matching of disjoint edges and $A$ its set of saturated vertices. We use the notation of [@fghl], taking each maximum to be zero when there is no nonempty matching of the specified kind:

-   $\beta_*$, induced or strong: $G[A]$ consists of disjoint matching edges.

-   $\beta_{\rm ur}$, uniquely restricted: $M$ is the only perfect matching in $G[A]$.

-   $\beta_{\rm c}$, connected: $G[A]$ is connected.

-   $\beta_{\rm if}$, isolate free: $M$ is a singleton or $G[A]$ has no $K_2$ component.

-   $\beta_{\rm dc}$, disconnected: $M$ is a singleton or $G[A]$ is disconnected.

-   $\beta_{\rm ac}$, acyclic: $G[A]$ is a forest.

-   $\beta_{\rm IR}^{v}$, vertex-irredundant: each edge has an endpoint with an outside vertex adjacent to precisely that endpoint among $A$.

-   $\beta_{\rm IR}^{e}$, edge-irredundant: each edge meets a nonmatching edge that meets no other matching edge, equivalently an edge to an unsaturated vertex.

-   $\beta_{\rm i}$, independent: one can orient the matching so that the first endpoints form an independent set.

-   $\beta_{\rm b}$, bipartite: both endpoint classes can be independent, equivalently $G[A]$ is bipartite.

-   $\beta_{\rm on}$, open-neighborhood: no open neighborhood contains both endpoints of two distinct matching edges.

-   $\beta_{\rm cn}$, closed-neighborhood: the same with closed neighborhoods.

The incidental total-matching definition concerns subsets of $V\cup E$, not ordinary edge matchings; separating matchings concern edge cuts with no specified $\beta_P$ convention in the survey; and $b$-matchings require a separate vertex-capacity input. These three variants are not among the twelve named maximum-size $\beta_P$ numbers above, and are not claimed here.

For $n\ge4$, write $k=\lfloor n/2\rfloor$ and $h=\lfloor(n-1)/2\rfloor$. The table gives the sharp minimum and maximum of $\beta(G)+\beta(\bar G)$ and maximum of $\beta(G)\beta(\bar G)$ over graphs on $n$ vertices; the minimum product is always zero. $$\begin{array}{c|c|c|c}
\beta&\min\text{ sum}&\max\text{ sum}&\max\text{ product}\\\hline
*&1&k+1&\lfloor(k+1)^2/4\rfloor\\
{\rm ac,b}&1&k+2&\lfloor(k+2)^2/4\rfloor\\
{\rm ur,i,cn}&1&2k&k^2\\
{\rm on}&1\ (2\text{ if }n=4)&2k&k^2\\
{\rm c,if}&k&2k&k^2\\
{\rm dc}&1&2k-1&k(k-1)\\
{\rm IR}^e&h&2h&h^2\\
{\rm IR}^v&0&S_v(n)&P_v(n)
\end{array}$$ Put $v=\lfloor n/3\rfloor$, $t=0$ for $n\le3$ and $t=\lfloor(n+2)/4\rfloor$ otherwise, and $b_j=\min(j-1,\lfloor(n-j)/3\rfloor)$ for $1\le j\le v$. Then the explicit formulas are $$S_v(n)=\max(2t,v+b_v),\qquad
 P_v(n)=\max(t^2,\max_{1\le j\le v}j b_j),$$ with the empty maximum and $v+b_v$ interpreted as zero for $v=0$.

For $n=0,1$ all values are zero. For $n=2$ the ten non-irredundance parameters have minimum and maximum sum $1$ and maximum product $0$, and both irredundance parameters vanish. For $n=3$ the ten non-irredundance parameters have minimum sum $1$, maximum sum $2$ and maximum product $1$; the edge-irredundance minimum and maximum sum are $1$, maximum product zero; vertex-irredundance has minimum sum zero, maximum sum one, maximum product zero. These follow from the three-vertex path and complement, the complete graph, and the requirement for an external witness. Complete/empty gives the lower product zero at every order.

# Proof of the bounds

Color edges of $G$ red and edges of its complement blue. If chosen red and blue matchings have sizes $a,b$, let $A,B$ be their endpoint sets and $X=A\cap B$.

#### Induced, acyclic, and bipartite.

For induced matchings both colors on $X$ have maximum degree at most one, so $|X|\le2$. Thus $a+b\le k+1$. For acyclic matchings both forests on nonempty $X$ give $\binom{|X|}{2}\le2(|X|-1)$; for bipartite matchings each part of a red bipartition of $X$ is a blue clique, of size at most two. Hence $|X|\le4$ in either case, and $a+b\le k+2$. The product bounds follow by maximizing the product of two integers of bounded sum.

On $2k$ vertices choose balanced integers $a,b$ summing to $k+1$ with $b\ge2$ in the induced case. Choose $A,B$ of sizes $2a,2b$ with overlap two vertices $x,y$. Prescribe red on $A$ to be a perfect matching containing $xy$ and blue on $B$ a perfect matching pairing $x,y$ separately to other vertices. Both prescriptions agree on $xy$. For acyclic and bipartite use balanced $a,b\ge2$ summing to $k+2$ with overlap four: prescribe a red $P_4$ there, whose complement is blue $P_4$, and extend each by disjoint matching edges outside the overlap. In each construction unspecified edges may be arbitrary. Append one arbitrary vertex for odd order. Complete/empty attains all three lower sums.

#### Uniquely restricted, connected and isolate free.

We first construct connected graphs with a unique perfect matching in both colors for all even $n\ge4$. Start with $P_4$ and its complement. Inductively suppose blue has a leaf $c$ with neighbor $w$. Add vertices $p,q$ with red $p$ adjacent only to $q$, and red $q$ adjacent to all old vertices except $w$. In red the edge $pq$ is forced. In blue the edge $qw$ is forced by the new leaf $q$, then $pc$ is forced, after which the remaining matching is the old unique matching with $cw$ removed. Both graphs remain connected. This proves sharpness of the upper sum and product for all three classes, also at odd order by retaining the even induced sets. The uniquely restricted lower sum comes from complete/empty.

For the other two lower sums we use Theorem 2 of Goddard et al. [@ghhl], also Theorem 3.3 of [@fghl], that connected graphs have their connected and isolate-free matching numbers equal to the ordinary matching number $\nu$. If both colors are connected, then a maximum matching of size $a$ in red leaves $n-2a$ unmatched vertices forming a blue clique, so blue has a matching of size at least $k-a$. If red is disconnected, blue is connected. Let $S$ be a largest component of red, with size $s$, and put $x=n-s$. For $s\le\lceil n/2\rceil$ the blue cross-complete multipartite graph has a matching of size $k$: at even order list the parts contiguously and pair positions $i,i+k$ (each part has at most $k$ vertices); at odd order delete one vertex so the largest remaining part has at most $k$ vertices. For $s>\lceil n/2\rceil$, take a maximum matching of size $a$ in red $S$, so $a\le\beta_{\rm c}(G)$. If $x\ge k-a$, blue has these many cross pairs. Otherwise the unmatched $U\subset S$ form a blue clique of size $s-2a\ge x$. Match all outside vertices into $U$, and pair the remaining vertices of $U$. The resulting blue size is $x+\lfloor(s-2a-x)/2\rfloor=k-a$. Thus the connected sum is at least $k$, and so is the isolate-free sum. Both lower bounds are attained by complete/empty.

#### Independent.

Take an independent set $C$ and a clique $D$ of size $k$ each in red, with cross edges exactly an identity matching. A derangement matching is blue, and the chosen independent endpoint sets are $C$ in red and $D$ in blue. This gives both upper bounds, also on appending an arbitrary vertex for odd order. Complete/empty attains the lower bound.

#### Open- and closed-neighborhood.

Every even $n\ge4$ is $4p+6q$. On blocks of size four use a red path $12,23,34$ with red matching $12,34$ and blue matching $13,24$; closed neighborhoods in either color have size at most three. On blocks of size six use a red triangular prism with triangles $\{0,3,4\},\{1,2,5\}$ and red cross matching $01,23,45$. Blue is a six-cycle with perfect matching $02,14,35$. In the prism every closed neighborhood consists of one triangle and a matched partner, so contains exactly one complete chosen red edge. In blue the closed neighborhoods have size three. On each block label vertices by $0,1$ so that every chosen red and blue edge has opposite labels; this is possible since the union of the two matchings is a union of even alternating cycles. Between distinct blocks declare an edge red precisely when labels coincide and blue otherwise. Each vertex sees just one endpoint of each chosen edge of its own color in other blocks. For odd order append one unmatched labeled vertex with the same cross-block rule. All chosen edges still qualify for the closed-neighborhood condition and hence also the open-neighborhood one. This proves both upper bounds. The complete graph gives value one in the closed case and in the open case when $n\ge5$; when $n=4$ the complete graph has open value two, and both colors nonempty also imply sum at least two.

#### Disconnected.

For $c\ge2$ let $\delta_c$ denote the maximum matching size with at least $c$ induced components, zero if nonexistent (the usual strict $c$-disconnected convention in [@gomes]). If both color values $a,b$ are positive, either $X$ meets at most one red component of red $A$, in which case $B$ misses at least $2(c-1)$ vertices of $A$, or else blue on $X$ is connected by the cross edges between red components. Then $A$ misses at least $2(c-1)$ vertices of $B$. Therefore $\min(a,b)\le k-c+1$. For $k<c$ both vanish; for $c\le k<2c-1$ at least one vanishes, and sum at most $k$, attained by $k$ disjoint edges (with possible isolate). If $k\ge2c-1$, maximum sum and product are $2k-c+1$ and $k(k-c+1)$. To attain them put $b=k-c+1$ and take $c-1$ isolated red edges and a red graph $J$ on $2b$ vertices. Partition $J$ into $c$ even blocks of size at least two, with all cross edges red. If the largest block has size at most $b$, use the contiguous-list cross pairing above. Otherwise match every outside vertex into the largest block, adding only red pairing edges for the remaining vertices in that block. Blue on $J$ is the disjoint union of even cliques, except that a matching may have been deleted in the large block. This block has size at least four, and deleting a matching leaves a connected graph with a perfect matching (swap any chosen forbidden pair with another pair using two cross edges). Consequently the red value is $k$ and the blue value at least $b$. The lower strict sum and product are zero by complete/empty.

For $\beta_{\rm dc}$ the source admits singleton matchings. If both values are at least two the strict argument for $c=2$ applies; if one is at most one, sum $\le k+1\le2k-1$ and product $\le k\le k(k-1)$. The strict construction gives equality for $k\ge3$; for $k=2$ use two red disjoint edges and a possible isolate. Complete/empty gives minimum sum one.

#### Edge-irredundant.

A qualifying nonempty matching leaves a vertex unsaturated; thus each value is at most $h$. For $n\ge5$ select $2h$ vertices split into two halves. Put identity cross edges in red and derangement cross edges in blue. Add a common witness vertex adjacent in red to all first-half vertices and in blue to all second-half vertices. In each color every selected edge has the required outside witness. One remaining vertex if necessary is arbitrary. For $n=4$ use the path $P_4$ and its complement.

For the lower sum, a monochromatic graph gives $h$ directly. Otherwise and $n\ge5$, there exist two disjoint pairs of opposite colors: the graph of all pairs joined when disjoint is connected, since two intersecting distinct pairs admit a common disjoint pair. Extend these two pairs to $k$ disjoint pairs, and over all mixed-color pair packings maximize the number of good pairs, where a good pair has an edge of its color to a vertex outside the set saturated by pairs of its color. A bad red pair and bad blue pair cannot coexist, since their cross edges would be forced to have both colors. If there are two bad red pairs $uv,u'v'$, use any blue pair $xy$ and replace $uv,xy$ by blue pairs $ux,vy$. They are blue by badness of $uv$. The retained red vertex $u'$ supplies a blue outside witness to the new blue pairs and all retained blue pairs, by badness of $u'v'$. Red good pairs remain good since red saturation shrank. The new mixed packing has more good pairs, a contradiction. So at most one bad pair remains. This proves at least $k-1$ good pairs when $n$ is even. When $n$ is odd, if a bad red pair $uv$ remains and $z$ is unmatched, replace $uv$ by the blue pair $uz$, leaving $v$ unmatched. The vertex $v$ witnesses every old blue pair and the new pair by the original badness of $uv$. Red good pairs persist, yielding $k$ good pairs; the last packing need not be mixed. Swapping colors handles the opposite bad color. Good submatchings qualify individually because deleting bad pairs only enlarges the outside set. For $n=3,4$ some triple has two adjacent edges of the same color, giving a qualifying singleton. All small orders and the lower equality on complete/empty follow.

# Exact vertex-irredundant feasibility

The key stronger assertion is that simultaneous values at least $a\ge b\ge0$ are feasible on $n$ vertices precisely under the following size conditions: $$\begin{array}{ll}
a>b:&n\ge\max(3a,a+3b),\\
a=b\ge2:&n\ge4a-2,\\
a=b=1:&n\ge4,\\
a=b=0:&\text{always}.
\end{array}$$ These are conditions for at least the two specified sizes, not necessarily for the pair of exact graph maxima.

#### Necessity.

Let $A,B$ be the red and blue saturated sets, of sizes $2a,2b$. Choose external private witnesses $P,Q$ of sizes $a,b$, one for each edge in its color. Witnesses in either color designate distinct endpoints, and $A\cap P=B\cap Q=\varnothing$. Put $$C=A\cap B,\quad T=P\cap Q,\quad
p=|P\cap B|,\quad q=|Q\cap A|,\quad \tau=|T|.$$ The overlap of $A\cup P$ with $B\cup Q$ is $I=|C|+\tau+p+q$, so $n\ge3a+3b-I$ and $n\ge3a$. If $p,q>0$, the red-adjacency matrix between $P\cap B$ and $Q\cap A$ has its ones a partial matching by the red private-neighbor condition and distinct designated endpoints. Its zeros likewise form a partial matching by the blue condition. Thus $pq\le2\min(p,q)$, so $p,q\le2$. If both $T,C$ are nonempty, a common witness sees at most one vertex of $C$ in each color, so $|C|\le2$; a fixed vertex of $C$ can be designated by at most one witness of each color, so $\tau\le2$.

For empty $T$ with one of $p,q$ zero, $I\le2a$. For empty $T$ with both positive, $|C|+p\le2b$ gives $I\le2b+2$, which is at most $2a$ if $a>b$. If $T$ is nonempty but $C$ empty, $p+\tau\le a$ and $q+\tau\le b$ imply $I\le a+b-\tau\le2a$. If both $T,C$ are nonempty but one of $p,q$ is zero, $I\le a+2\le2a$ when $a\ge2$. If all are nonempty then $I\le8$, sufficient for $a\ge4$; for $a=3>b$ we improve this to $I\le6$ using $q+\tau\le b\le2$ and $|C|+p\le4$; for $a=b=3$ the bound eight equals $2a+2$. This proves the claimed size conditions for $a\ge3$. When $a\le2$, $n\ge3a$ suffices for necessity except $a=b=1$ needs four vertices: on three vertices a qualifying matching exists only in $P_3$, whose complement has none.

#### Sufficiency: unequal sizes.

Choose $3b$ vertices for the blue matched endpoints and its private witnesses. Make the graph red-complete on those vertices except for the specified blue matching edges and the blue witness-to-designated-endpoint edges; the latter are exactly the blue adjacencies to the blue saturated set. Add universal fillers if needed so the core has $\max(2a,3b)$ vertices. Each vertex misses at most two red edges. For $a\ge3$ choose any $2a$ vertices $A$ of the core. Their red minimum degree is at least $2a-3\ge a$, so there is a perfect matching: if a maximum matching leaves two vertices unmatched, they have combined degree at most $2(a-1)$, since otherwise there is an augmenting path of length three. This contradicts the minimum degree. For $a=2,b=1$ the blue triple contains a red edge and its remaining vertex can be paired to the filler; if $b=0$ use a red clique directly. Append $a$ red witness vertices, each adjacent within $A$ only to a distinct designated endpoint, one per matching edge. These are outside the entire blue core and do not alter blue privacy. The order is $a+\max(2a,3b)$ as required.

#### Sufficiency: equal sizes.

For $a=b\ge2$ take disjoint sets $C,P_0,Q_0,P_1,Q_1$ of respective sizes $2a-2,2,2,a-2,a-2$. Let red endpoints be $C\cup Q_0$ with witnesses $P_0\cup P_1$, and blue endpoints $C\cup P_0$ with witnesses $Q_0\cup Q_1$. Prescribe the red adjacency matrix between $P_0,Q_0$ to be a permutation matrix. Put no red edges between $P_0,C$ and all red edges between $Q_0,C$. Match each $Q_0$ to distinct $C$ in red, and each $P_0$ to distinct $C$ in blue. Extend the matchings on the remaining $C$ without using the same edge in both colors. For $a=2$ nothing remains; for $a=3$ use different partner pairs in $C$ in the two colors, so each remaining pair is the other color's partner pair. For $a\ge4$ use the same two partner vertices and two edge-disjoint perfect matchings on the remaining even set of at least four vertices, obtained from alternating edges of an even cycle. The permutation matrix makes $P_0$ a set of red private witnesses and $Q_0$ a set of blue private witnesses to the distinct $Q_0$ and $P_0$ endpoints respectively. For the other $a-2$ edges of each color prescribe the private adjacencies from $P_1,Q_1$ respectively; these sets are outside both saturated sets, so their prescriptions do not conflict. This realizes balanced size $a$ on $4a-2$ vertices. For balanced size one use a red $P_4$, blue $P_4$, with a qualifying singleton edge in each. All constructions are preserved by adding arbitrary vertices.

Thus every actual pair of maxima satisfies the necessary constraints and every feasible pair is attained at least. The largest balanced sum/product are $2t,t^2$. The largest unbalanced sum is $\max_{1\le j\le v}(j+b_j)=v+b_v$, since $j+b_j$ is nondecreasing. The largest unbalanced product is the stated maximum of $j b_j$. Choosing the corresponding feasible sizes gives equality in the objective by necessity. Finally the complete and empty graphs both have vertex-irredundant number zero.

# Relation to earlier work

The classical ordinary matching Nordhaus--Gaddum bounds are surveyed in [@ah Theorem 2.101]. The connected-graph equality from [@ghhl] is used above. Our treatment of disconnected matchings distinguishes the source's singleton convention from the strict $c$-component model of [@gomes]. Results on total matchings predate the survey (see [@ah Theorem 2.119]) but concern a different type of vertex-and-edge matching. We do not claim a theorem for every graph property, or the other problems listed in the 2018 survey.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent checked the historical definitions, devised and proved the exact bounds, constructed simultaneous extremizers, and performed small exhaustive sanity checks. Priority searches included the current SLOP catalog, entire Left to Solve and VibeMathed exports, Evidence Press releases and targeted mathematical literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original roster scope, all overlap inequalities, complementary constructions, edge-irredundant exchange, and balanced and unbalanced vertex-irredundant witness feasibility, including small orders. No human peer review or machine proof verification is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
