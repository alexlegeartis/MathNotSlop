# Original question

In the two-type Richardson model, a vacant vertex acquires a type at rate equal to that type’s infection rate times its number of neighbors of that type. An infected vertex never changes type. Normalize the rates to $1$ and $\lambda\ge1$. Write $\mathrm{Coex}(G)$ for the set of $\lambda$ for which, from some finite seed configuration, both types occupy infinitely many vertices with positive probability.

Deijfen and Häggström constructed graphs realizing countably infinite sets without finite accumulation points. About that restriction they wrote:

> “we do not know whether it can simply be removed.” *[Deijfen and Häggström, §4, p. 341](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-11/issue-none/Nonmonotonic-Coexistence-Regions-for-the-Two-Type-Richardson-Model-on/10.1214/EJP.v11-321.pdf#page=15) (Deijfen and Häggström 2006)*

# Result and proof



**Theorem 1**. *For every relatively open $O\subset[1,\infty)$ and countable $C\subset[1,\infty)$ there is a countable connected simple graph $G$ of maximum degree three with $\mathrm{Coex}(G)=O\cup C$. Conversely every coexistence set on a connected bounded-degree graph is of this form.*



The converse is Theorem 4.1 of (Deijfen and Häggström 2006): the part of $\mathrm{Coex}(G)$ on its boundary is countable. We prove sufficiency.

## Bands and the graph

Write $O\cap(1,\infty)$ as a countable union of bounded open intervals with left endpoint at least one, and use singleton sets for the points of $C$, also treating $1$ as a singleton if it lies in $O$. Enumerate these sets, called bands, in any order. For an interval band $(a_i,c_i)$ use $$\beta_i=\frac{c_i-a_i}{1+a_i},\qquad
 \alpha_i=a_i(1+\beta_i)=c_i-\beta_i,\qquad \sigma_i=-1 .$$ In particular $\alpha_i\ge1+\beta_i$. For a singleton $\{\alpha_i\}$ put $\beta_i=0,\ \sigma_i=1$. If there are no bands, a ray has empty coexistence set.

Start from one vertex on the main spine. At every stage $n$ extend the main and all existing side spines from their old endpoints by paths of lengths $b_n$ and $\lceil\alpha_i b_n\rceil$, respectively. New paths have disjoint new interiors. In each round of three stages:

1.  Birth one side spine if any bands remain, starting its first path of length $\lceil\alpha_i b_n\rceil$ at the *old main endpoint*.

2.  Test one existing side $i$ by a bridge from the new main endpoint to its new endpoint, of length $\lceil\beta_i b_n+\sigma_i b_n^{7/8}\rceil$.

3.  Add neither a new side nor a bridge.

Choose any schedule that tests each side infinitely often. For example, in round $k$ choose the side $1+v_2(k)$, capped at the number of bands if finite, where $v_2(k)$ is the exponent of two in $k$. The bridge lengths are positive for sufficiently large $b_n$. Let $G_n$ be the graph through stage $n$ and $F_n$ its spine endpoints. All paths into later stages from $G_n$ use $F_n$. A main endpoint incident to a bridge does not also spawn a new side at the next stage. Thus the maximum degree is three.

## Good layers and the races

Give each undirected edge an independent rate-one exponential mark, activated at the first infection of one endpoint and divided by its type’s rate. This is the Richardson process by memorylessness. Bounded degree gives nonexplosion by comparison of the total rate with a linear pure-birth rate. For a path let $W$ denote its raw mark sum.

Take the deterministic $b_n$ large enough that the following event $E_n$ has probability at least $1-2^{-n-3}$: the total raw mark sum in $G_{n-1}$ is at most $b_n^{1/2}$; and every new path, including the bridge if present, has mark sum within $b_n^{3/4}$ of its length. This is possible by Markov’s inequality for the old graph and Chebyshev’s inequality for each of the finitely many new paths, whose lengths are $O_n(b_n)$. Also take $b_n\ge16$ and impose $$b_n/(2n)> b_n^{1/2},\qquad
 b_n^{7/8}/(2n)>10b_n^{3/4}.$$ If the tested side has $\alpha_i>1$, impose $(\alpha_i-1)b_n>10b_n^{3/4}$. The requirements are finite at each stage. Almost surely all sufficiently late stages are good, and the event that all stages after a specified level are good has positive probability.

Consider a stage $n>\lambda$ with seeds in $G_{n-1}$ and with $E_n,E_{n+1}$ both occurring. Every vertex of $G_{n-1}$ is infected by time $b_n^{1/2}$: infection of either type traverses each edge of any old path in at most its raw time unless the next vertex already has a type. The first hit of $F_n$ must traverse a whole new vertical path, taking at least $b_n/(2n)$. The same argument at stage $n+1$ rules out earlier infection of $F_{n+1}$ before $G_n$ is fully infected. A route through later stages between two points of $F_n$ would have to visit $F_{n+1}$, since new vertical paths have no links before their endpoints. Hence the future does not affect the races at $F_n$. Untested endpoints inherit their parental colors; this includes a newborn side, whose parent is the old main endpoint.

Write $t=b_n$. If the old main and the tested side have rates $r_0,r_i$, their potential direct arrival times are $$u=t/r_0+O(t^{3/4}),\qquad v=\alpha_i t/r_i+O(t^{3/4}).$$ The bridge mark sum is $w=\beta_i t+\sigma_i t^{7/8}+O(t^{3/4})$. Each error is at most $2t^{3/4}$. The first terminal receives its own parent’s color. The other terminal receives that same color if the first infection crosses the bridge before its own direct arrival, and its own parent’s color otherwise. There are no other routes.

If main has type 1 and the tested side type 2, both keep their colors if $u+w>v$ and $v+w/\lambda>u$. The leading coefficients of these differences, divided by $t$, are $$1+\beta_i-\alpha_i/\lambda,\qquad
 (\alpha_i+\beta_i)/\lambda-1.$$ At either zero coefficient the sign for all sufficiently late tests is $\sigma_i$, from the $t^{7/8}$ term. Thus a fixed side preserves both colors at its sufficiently late tests exactly when $\lambda$ lies in its band. Outside that band a test makes the two colors agree.

If main has type 2, a type-1 side cannot take it at any sufficiently late good test, uniformly over the tested sides: for $\lambda>1$ the direct time gap is at least $(1-1/\lambda)t$ up to the stated errors. At $\lambda=1$ outside the desired set all $\alpha_i>1$, and the extra condition imposed on $b_n$ ensures the same conclusion. Further, for any fixed type-1 side, the type-2 main takes it at a sufficiently late test when the parameter is outside all bands. Indeed its crossing advantage is $$v-(u+w/\lambda)=
 \left(\alpha_i-\frac{1+\beta_i}{\lambda}\right)t
 -\frac{\sigma_i}{\lambda}t^{7/8}+O(t^{3/4}).$$ The leading coefficient is positive unless $\lambda=1$ and $\alpha_i=1+\beta_i$. In the excluded set this equality can occur only for an open interval with left endpoint one, so $\sigma_i=-1$ makes the advantage positive.

## The coexistence set

If $\lambda$ lies in the band of side $i$, seed all the endpoints at a sufficiently late level, placing type 2 only on side $i$ and type 1 on all the rest. On the positive-probability event of good stages thereafter, the matching side and the main keep their different colors forever. Other sides all have type 1, including those subsequently born. This gives coexistence.

Now let $\lambda$ be outside every band, start from any finite seeds, and work after a level from which all stages are good and the type-2 main is permanent if it appears. If the main ever has type 2 thereafter, all new sides have type 2. Only finitely many older sides can retain type 1, and each is removed by a sufficiently late test. If the main stays type 1, any new side is type 1 and no side can acquire type 2 from the main. Only finitely many older sides can have type 2, and each loses it at a sufficiently late test, since the alternative of turning the main type 2 is excluded in this case. Thus some frontier is almost surely monochromatic. As that frontier separates all seeds from later vertices, the other type has finite range. This proves exclusion for every finite seed configuration.

# Related Work

The basic sparse-spine races and bridge corrections are in Deijfen and Häggström (Deijfen and Häggström 2006, sec. 2). Their simultaneous-bridge construction realizes discrete countable sets, and their Theorem 4.1 supplies the necessity for the classification here. In the new construction, the main spine supplies every newborn side and only one side is tested at a time; a type that does not take the main spine cannot move to newly introduced sides. This removes the need to keep an excluded rate uniformly separated from all prescribed rates. The hyperbolic competing-growth model in Candellero and Stauffer (Candellero and Stauffer 2021) instead uses dormant random seeds. No result is claimed here for the original lattice conjecture or for transitive graphs.

# AI Usage

OpenAI Dot developed the single-side testing and main-spine birth rule, established the good-layer comparison, and wrote the inverse classification proof.

# AI Reviewers

A separate OpenAI Dot review verified the exact original wording and prior obstruction, the two-layer argument excluding future shortcuts, the signed bridge comparisons at both endpoints, main-spine permanence and the finite-side elimination.





Candellero, Elisabetta, and Alexandre Stauffer. 2021. “Coexistence of Competing First Passage Percolation on Hyperbolic Graphs.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 57 (4): 2128–64. <https://doi.org/10.1214/20-AIHP1134>.





Deijfen, Maria, and Olle Häggström. 2006. “Nonmonotonic Coexistence Regions for the Two-Type Richardson Model on Graphs.” *Electronic Journal of Probability* 11: 331–44. <https://doi.org/10.1214/EJP.v11-321>.




