# Which Richardson coexistence sets can occur? (2005)

Note 807. Alexey Kravatskiy. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

## Abstract

We prove that every union of a relatively open and a countable subset of $[1,\infty)$ is the coexistence set of a connected graph of maximum degree three for the two-type Richardson model. This answers Deijfen and Häggström's 2005 question about countable sets with accumulation points and attains their necessary condition for coexistence sets on bounded-degree graphs. We use their spine and bridge races with a schedule that eliminates finitely many remaining incompatible sides after the main spine's color stabilizes.

In the two-type Richardson model, a vacant vertex acquires type $i$ at rate $\lambda_i$ times the number of its neighbors of type $i$, and retains that type forever. Normalize the two rates to $1$ and $\lambda\ge1$. For a countable connected graph $G$ of bounded degree, let $\operatorname{Coex}(G)$ be the set of $\lambda\ge1$ for which some deterministic finite initial configuration gives positive probability that the final vertex sets of both types are infinite. Both types must initially be present for coexistence; we allow arbitrary finite, not necessarily singleton, seed sets as in [3, p. 333].

Deijfen and Häggström [3, Propositions 2.1--2.2 and Theorems 3.1--3.2] realized any finite set, intervals with various endpoint conventions, and countably infinite sets without finite accumulation points.

> Can the restriction on accumulation points in the construction of countable coexistence sets be removed?
>
> Deijfen and Häggström, Section 4, [p. 14 (2005 preprint)](https://www.math.chalmers.se/Math/Research/Preprints/2005/45.pdf#page=18), [p. 342 (2006 journal)](https://gup.ub.gu.se/file/54427#page=12), paraphrased.

Their Theorem 4.1 also restricts coexistence sets by a countability condition on the boundary. We construct all the sets permitted by that condition, on graphs of uniformly bounded degree.

**Theorem 1.** For every relatively open $O\subset[1,\infty)$ and countable $C\subset[1,\infty)$, there is a countable connected simple graph $G$ of maximum degree at most three such that

$$
\operatorname{Coex}(G)=O\cup C.
$$

Conversely, every coexistence set of a countable connected simple bounded-degree graph is of this form. In particular every countable set of allowed rates, including sets with arbitrary finite accumulation points, is realized.

*Proof.* The converse is a direct consequence of [3, Theorem 4.1, pp. 342--343]: the intersection of $\operatorname{Coex}(G)$ with its boundary is countable. Write $S=\operatorname{Coex}(G)$, $O=\operatorname{int}(S)$, $C=S\setminus O$. The source uses the ambient real boundary, so $C\subset S\cap\partial S$ is countable and $O$ is in particular relatively open in $[1,\infty)$.

We now prove realization. Express $O=U\cap[1,\infty)$ for some open $U\subset\mathbb R$. Cover $O\setminus\{1\}$ by the bounded rational-endpoint intervals contained in $U$ with left endpoint at least one; such an interval can surround every point $x>1$ of $O$. Add singletons for $C$ and for $1$ if $1\in O$. The union of these bands is exactly $O\cup C$. If there are no bands, the one-way infinite ray suffices: for any finite nonempty seed set, every infection beyond its last initially infected vertex has the color of that vertex. Otherwise the earliest vertex of opposite color beyond that point would have to inherit from an earlier vertex of that color on the tail or cross the last seed. Thus one color occupies at most a finite prefix.

Otherwise enumerate the bands by $i=1,2,\ldots$ (repeating bands if the collection is finite). For a singleton $\{a_i\}$ put $\alpha_i=a_i$, $\beta_i=0$, $\sigma_i=1$. For an interval $(a_i,c_i)$ put

$$
\beta_i=\frac{c_i-a_i}{1+a_i},\qquad
\alpha_i=a_i(1+\beta_i)=c_i-\beta_i,\qquad \sigma_i=-1.
$$

In both cases $\beta_i\ge0$ and $\alpha_i\ge1+\beta_i$. The interval endpoints in these parameters are $\alpha_i/(1+\beta_i)$ and $\alpha_i+\beta_i$. These are the endpoint formulas of [3, Proposition 2.2 and its variations, pp. 337--338]; the signed correction in the bridge length below is also their idea. Set $\alpha_0=1$ for the main spine.

*The graph.* We retain the sparse spine and bridge races of [3, Sections 2--3]. The key modification is to test one side at a time and to let every new side be born from the old main. After the main's color stabilizes, this makes the set of mismatching sides finite and nonincreasing, so the rate need not be uniformly separated from all prescribed bands.

At frontier $n\ge0$, there is one main endpoint (index 0) and side endpoints indexed from $1$ to $A(n)=\lfloor(n+2)/3\rfloor$. Begin with just the main endpoint at level 0. For every transition $n\to n+1$, extend the main and each existing side by a vertical path to its endpoint at the next level. If $n=3r$, also create side $A(n+1)=r+1$, with its first vertical path starting at the old main endpoint. If $n=3r+1$, join the new main endpoint and the endpoint of side $i_r=1+\pi_1(\operatorname{unpair}(r))$ by a bridge. Here $\operatorname{unpair}$ is the inverse of the bijection

$$
\operatorname{pair}(a,b)=
\begin{cases}
 b^2+a,&a<b,\\
 a^2+a+b,&a\ge b
\end{cases}
\quad (a,b\in\mathbb N_0).
$$

In particular $i_r\le r+1$, and every fixed side $i$ is tested at the rounds $\operatorname{pair}(i-1,j)$ for all $j\ge0$, hence arbitrarily late. If $n=3r+2$, there is neither a birth nor a bridge.

All paths have disjoint new interiors. Call each such path a segment, and its stage $n$ the transition in which it was introduced. For a large real number $x_n\ge n+4$ to be chosen, the integer lengths of the vertical segments at stage $n$ are $\lceil\alpha_i x_n^8\rceil$, and the unique bridge, if present, has length $\lceil\beta_i x_n^8+\sigma_i x_n^7\rceil$. Require $\beta_i x_n\ge2$ when the tested band is an interval. This makes all lengths at least two; the interiors are distinct, so the graph is simple. Each old noninitial endpoint has its incoming and outgoing vertical paths. The main at a birth has the extra newborn path; a bridge contributes one extra edge at both its endpoints. No main endpoint acquires both extras, since a bridge ends at level $3r+2$ and a birth starts at level $3r$. Interior vertices have degree two. Vertical parental paths give connectedness, and the graph is countable. Each prefix through frontier $n$ has finitely many actual vertices and edges, including bridges ending at levels at most $n$. Every path from that prefix to its complement passes through a frontier-$n$ terminal.

*Clocks and good stages.* We use the standard edge-mark construction of the Richardson process [3, pp. 333--334, Proposition 2.1], with the following explicit rate convention. Assign independent $\operatorname{Exp}(1)$ marks $X_e$ to undirected edges; a countable product measure exists by [4, Theorem 2.1.21]. A mark is exposed when the first endpoint is infected. Its scheduled arrival time is the activation time plus its mark divided by the infecting type's rate. On p. 333 of [3] the rate is printed as a multiplier and activation time is omitted; division agrees with their equations (2)--(3) and the infection intensities.

Discard clocks whose other endpoint is already infected. Conditional on the infection history (elapsed survival times, not scheduled future marks), the active residual times are independent exponentials by memorylessness, and unactivated marks remain independent. Taking the earliest pending arrival therefore gives the stated continuous-time transition rates. With $k$ occupied vertices the total rate is at most $3\lambda k$ (or $d\lambda k$ for a graph of degree bound $d$). This comparison gives nonexplosion: the holding times can be bounded below using independent exponential variables of rates $d\lambda k$; their centered sum converges almost surely since the variances are summable, while the mean harmonic sum diverges. If the total rate vanishes, there are no further events. Every vertex is eventually infected, by following a finite path from a seed. Individual vertex-color events are measurable, since the finite active-clock minima and successive updates in a fixed countable enumeration are measurable; the events are countable unions over infection steps.

Write $T(v)$ and $c(v)$ for the infection time and color, and $r(1)=1$, $r(2)=\lambda$. On the probability-one valid outcomes, the following relations hold:

$$
T(v)\le T(u)+X_e/r(c(u))\qquad(e=uv),
\tag{1}
$$

in both orientations, and at every nonseed $v$ there is an actual predecessor $u$ on an incident edge with $c(v)=c(u)$ and equality in (1). Marks are positive and early infection sets finite. These are the only process properties used in the deterministic argument.

Write $W_s$ for the sum of the marks of the edges in segment $s$, and $L_s$ for its length. At stage $n$, let $Q_n$ be the number of old prefix edges, or equivalently the sum of lengths of all segments of stage less than $n$. For each new segment $s$ set $\gamma_s=\alpha_i$ for a vertical path and $\gamma_s=\beta_i+1$ for a bridge. Put $K_n=\sum_{s\,\mathrm{new}}(\gamma_s+1)$, which depends on $n$ and the bands, not the scale $x_n$. For $x_n\ge4$ with the required bridge-length condition, $L_s\le(\gamma_s+1)x_n^8$ for every new segment. Define the good event $E_n$ by

$$
\sum_{s\,\mathrm{old}}W_s\le \frac{x_n^4}{2(n+1)},
\qquad |W_s-L_s|\le x_n^6\quad(s\,\mathrm{new}).
\tag{2}
$$

The old sum has mean $Q_n$. Markov's inequality [4, Theorem 1.6.4] bounds the failure probability of the first condition by $2(n+1)Q_n/x_n^4$. Each segment of length $L_s$ has variance $L_s$ by independence on its distinct edges. Chebyshev's inequality [4, Theorem 1.6.4 and Section 2.2] bounds its failure probability by $L_s/x_n^{12}$. The union of these failures has probability at most $K_n/x_n^4$.

Here is an explicit recursive scale. Set $\varepsilon_n=2^{-n-3}$ and $b=1+\pi_1(\operatorname{unpair}(\lfloor n/3\rfloor))$, even at a stage without a bridge. Define

$$
\begin{aligned}
x_n={}&n+5+\frac{4(n+1)Q_n}{\varepsilon_n}
          +\frac{2K_n}{\varepsilon_n}\\
 &+\begin{cases}2/\beta_b,&\beta_b>0,\\0,&\beta_b=0,\end{cases}
  +\begin{cases}10/(\alpha_b-1),&\alpha_b>1,\\0,&\alpha_b=1.\end{cases}
\end{aligned}
$$

All summands are nonnegative and $Q_n$ uses only earlier scales. Then $x_n\ge n+4$, $\beta_b x_n\ge2$ when necessary, and $\alpha_b-1>10/x_n^2$ if $\alpha_b>1$. Since $x_n^4\ge x_n$, the two bounds on failures above are each at most $\varepsilon_n/2$. As $\sum_n\varepsilon_n=1/4$, all stages are good with probability at least $3/4$, and the first Borel--Cantelli lemma gives that almost surely all sufficiently late stages are good. No independence of the good events is used. The same deterministic scales serve every rate and seed configuration.

*Isolating a race.* We show why good events give local races in the full infinite graph, without assuming them as a property of the process. By (1), the absolute time difference along an edge is at most its raw mark, since both rates are at least one. Summing along a segment bounds the difference between its two terminal times by its raw sum, and similarly for partial paths. Every old terminal is joined to the original main endpoint by at most $n$ segments in the prefix; an interior vertex is reached from one such terminal by one extra partial segment. Thus the absolute time difference from the original endpoint for every old vertex is at most $(n+1)W_{\rm old}$, where $W_{\rm old}=\sum_{s\,\mathrm{old}}W_s$. If all seeds lie in that prefix, comparison to any seed (time zero) shows that $E_n$ implies every old vertex is infected by time $2(n+1)W_{\rm old}\le x_n^4$.

A seed-free segment can be treated as a single edge with raw length $W_s$. In fact, trace an interior vertex's actual predecessor backwards. Because the interior has degree two and no seeds, and times strictly decrease at predecessors, the chain cannot reverse and must end at one of the two terminals. It has that terminal's color and starting time plus the relevant partial raw sum divided by its rate. To prove the direct crossing bound from terminal $u$ to terminal $v$, suppose $T(v)>T(u)+W_s/r(c(u))$. Step along the segment from $u$: induction using (1) shows that the $k$th vertex is infected by $T(u)$ plus the partial raw sum through $k$, divided by $r(c(u))$. At every interior step it cannot have inherited from $v$, since it was infected before $T(v)$; hence it has color $c(u)$, which permits the next application of (1). The final step contradicts the assumed time of $v$. We have proved

$$
T(v)\le T(u)+W_s/r(c(u))
\tag{3}
$$

in both directions. Moreover, if the infection of a terminal comes through a seed-free segment, its actual predecessor chain traverses the whole segment from the other terminal, with equality in (3). These statements do not require any restriction on the other incident segments.

For $n\ge\lambda-4$, event $E_n$ implies that every new vertical sum is at least $x_n^8-x_n^6-1>\lambda x_n^4$. Indeed $x_n\ge4$, $\lambda\le x_n$, and $x_n^8\ge16x_n^6$. Consider a specified terminal beyond level $n$ and choose the earliest infected terminal beyond level $n$ among those infected no later than it. Finite early infection sets make this choice possible. Its actual compressed predecessor cannot be a future terminal, or a terminal at its own level, because the predecessor is earlier. It must come through a whole new vertical segment of stage $n$. Its arrival time thus exceeds $x_n^4$. All old vertices precede future terminals.

Applying the same argument to $E_{n+1}$ ensures all terminals of frontier $n+1$ precede any terminal in the future. Their actual terminal predecessors can only be the previous parental terminal, or, for the two tested terminals, the other end of the unique bridge. Untested terminals inherit their parental color; a newborn inherits the old main. If the two tested parents have the same color, both new terminals have that same color: both cannot inherit through the bridge in opposite directions, since each predecessor must be earlier.

*Signs of the tested race.* At a stage $n=3r+1$, write $i=i_r$, $t=x_n^8$, and $\delta=1/x_n$. Let $(u,v,w)$ be the two potential vertical arrival times and the raw bridge sum, all divided by $t$. The old main and side have rates $r_0$ and $r_i$, respectively. By (2), the old time bound, and the rounding error at most one,

$$
|u-1/r_0|\le2\delta^2,\quad
 |v-\alpha_i/r_i|\le2\delta^2,\quad
 |w-(\beta_i+\sigma_i\delta)|\le2\delta^2.
\tag{4}
$$

For example, unnormalized vertical error is at most $x_n^4+(x_n^6+1)/r_i\le2x_n^6$, since $r_i\ge1$ and $x_n\ge4$. The bridge estimate is immediate.

The predecessor description gives three possible outcomes: each terminal inherits its own parent (times $u,v$), the main is reached directly and crosses to the side (times $u,u+w/r_0$), or the side is reached directly and crosses to the main (times $v+w/r_i,v$). Crossing both ways is impossible by $w>0$. By (3), if $u+w/r_0<v$ then only the main-cross outcome is possible; similarly for the reversed inequality. If $v<u+w/r_0$ and $u<v+w/r_i$, then both keep their colors. All relevant later comparisons are strict; no tie convention is needed.

Suppose first that the main carries type 1 and the tested side type 2. By (4), the two differences needed to keep both colors are

$$
\begin{aligned}
 u+w-v&=1+\beta_i-\alpha_i/\lambda+\sigma_i\delta+E_1,\\
 v+w/\lambda-u&=(\alpha_i+\beta_i)/\lambda-1+(\sigma_i/\lambda)\delta+E_2,
\end{aligned}
$$

where $|E_1|,|E_2|\le6\delta^2$. For a fixed side and $\lambda$, the sign is eventually determined by the constant if nonzero, or by the linear correction if the constant vanishes. For intervals both signs are positive exactly for rates strictly inside the open band; at either boundary the corresponding correction is negative. For singleton bands, both constants vanish at $\lambda=\alpha_i$ and the positive corrections preserve both colors there; away from this rate one constant is negative. These statements hold for all sufficiently late tests of the particular band because $\delta\to0$ as the stage number increases.

If the main already carries type 2 while the side carries type 1, the potential direct time gap satisfies

$$
v-u\ge\alpha_i-1/\lambda-4\delta^2\ge1-1/\lambda-4\delta^2.
$$

For $\lambda>1$ this is positive at all sufficiently late good tests uniformly in $i$. For $\lambda=1$ outside the target, every $\alpha_i>1$: equality implies $\beta_i=0$ and the singleton $\{1\}$. Our scale condition $\alpha_i-1>10\delta^2$ again makes the gap positive. Thus outside the target the main cannot lose type 2 at sufficiently late good tests.

For a fixed side with reverse colors, the advantage for the main to cross onto that side is

$$
v-(u+w/\lambda)=\alpha_i-(1+\beta_i)/\lambda
                    -(\sigma_i/\lambda)\delta+E_3,
$$

where $|E_3|\le6\delta^2$. The constant is nonnegative, and if it is zero then $\lambda=1$ and $\alpha_i=1+\beta_i$. Outside the bands this can happen only for an interval with left endpoint 1. Its correction is $-\sigma_i\delta/\lambda=\delta>0$. Hence a fixed type-1 side is eventually taken by the type-2 main at a sufficiently late test outside the target.

*Membership and exclusion.* If $\lambda$ belongs to band $i$, choose a deterministic frontier $N$ past the thresholds for the two favorable strict signs for this fixed $i$, with $A(N)\ge i$ and $N\ge\lambda-4$. Seed exactly its endpoints, with type 2 on side $i$ and type 1 on every other terminal. On the positive-probability all-good event intersected with the probability-one valid outcomes, the main and that side preserve their types at every subsequent test of $i$, and at untested stages inherit their colors. Tests of other sides only join parents of the same type 1, and new sides are born with type 1. Induction therefore gives the pattern at every frontier. Distinct levels give infinitely many occupied vertices of both types.

Conversely, let $\lambda$ be outside every band, and take any finite nonempty initial configuration. Almost surely there is an $N$ after which the seeds lie in the prefix, $n\ge\lambda-4$, all stages are good, and a type-2 main can never revert to type 1. Consequently its color stabilizes at some later frontier $M$. Only finitely many side indices are present at $M$. Across a stage at which the main retains its color, a mismatching new terminal can only have come from an already mismatching old terminal on that very side: an untested endpoint inherits, a birth inherits the main, and equal parental colors produce equal tested colors. No new mismatch is created. Each fixed mismatching side has an arbitrarily late test; the sign comparisons just proved force that side to match the main then (if the main is type 1, the only other outcome would turn the main type 2, contradicting stability). Each of the finitely many mismatching sides is therefore removed by some finite stage. Every terminal of a later frontier has the same color.

The other color cannot occur beyond this frontier: otherwise choose an earliest offending vertex in the future, using finiteness of every early infection set. Its predecessor is either an earlier offending vertex in the future or a terminal of the monochromatic frontier, both impossible. Thus the other color occupies at most a finite prefix. The coexistence event has probability zero for every finite initial configuration. A color can occur only if it initially has a seed (its earliest infection must be a seed, by the same predecessor argument), so allowing configurations with only one initial type does not change $\operatorname{Coex}(G)$. This completes the proof. $\square$

## Related work and scope

The earlier individual band constructions [3, Propositions 2.1--2.2] thus extend to arbitrary combinations, attaining their Theorem 4.1 within degree three. Amir, Elboim and Kozma [1, Theorem 1 and Remark 1.1] state noncoexistence for unequal rates on $\mathbb Z^2$, relying on a strict-convexity result for exponential first-passage percolation that they report as unverified. Candellero and Stauffer [2] instead study competing growth with infinitely many dormant random seeds on hyperbolic graphs. Our theorem concerns neither the lattice conjecture nor the restriction to transitive graphs.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c90bc957f43c510b95117b74bcf4337722ddab97/results/probability-and-statistics/deijfen-haggstrom-richardson-coexistence-sets/lean) verifies the degree-three simple connected graph, both seed quantifiers, deterministic clock comparisons, scales, concentration, Borel--Cantelli, event measurability and the full classification. Two established results remain explicit theorem premises: the generic Richardson construction with its exponential product law, finite-sum Markov and Chebyshev bounds, almost-sure valid nonexplosive runs and measurable vertex-color events, as described above; and Deijfen and Häggström's Theorem 4.1 for the converse only. The process is not internally constructed; no graph-specific race or concentration premise is assumed. All 26 modules were independently replayed successfully; the eight main axiom reports list only standard Lean axioms.

Earlier generic Lean ingredients include [independence on product spaces](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Independence/InfinitePi.lean#L127) and [variance of an independent sum](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Moments/Variance.lean#L422) in Mathlib, and Tau Ceti's September 2026 [exponential moments](https://github.com/TauCetiProject/TauCeti/blob/8f9858476fcc1a6d0d8b88f2527ae3ae9b87e451/TauCeti/Probability/Distributions/Exponential/Basic.lean#L138) and [tail and memorylessness](https://github.com/TauCetiProject/TauCeti/blob/8f9858476fcc1a6d0d8b88f2527ae3ae9b87e451/TauCeti/Probability/Distributions/Exponential/Basic.lean#L202) theorems. These are generic ingredients, not the two-type process or its classification; no adapter discharging the full input is replayed.

## AI Usage

OpenAI Dot developed the graph schedule and proof, prepared the Lean formalization and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked sources, mathematics and formal correspondence and independently replayed Lean. This is AI verification, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/deijfen-haggstrom-richardson-coexistence-sets/note.pdf) gave a variable-layer argument with implicit scales and abbreviated race isolation. We specify the schedule, scales and edge-clock comparison to match Lean, credit the 2005 source, and clarify the conditional history. The theorem is unchanged.

## References

[1] Gideon Amir, Dor Elboim, and Gady Kozma. No coexistence in the two-type Richardson model when one side is stronger than the other, 2026. [arXiv:2611.30382v1](https://arxiv.org/abs/2611.30382v1)

[2] Elisabetta Candellero and Alexandre Stauffer. Coexistence of competing first passage percolation on hyperbolic graphs. *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques*, 57(4):2128–2164, 2021. [doi:10.1214/20-AIHP1134](https://doi.org/10.1214/20-AIHP1134) · [arXiv:1810.04593v2](https://arxiv.org/abs/1810.04593v2)

[3] Maria Deijfen and Olle Häggström. Nonmonotonic coexistence regions for the two-type Richardson model on graphs. *Electronic Journal of Probability*, 11:331–344, 2006. [Chalmers preprint 2005:45](https://www.math.chalmers.se/Math/Research/Preprints/2005/45.pdf). [doi:10.1214/EJP.v11-321](https://doi.org/10.1214/EJP.v11-321) · [arXiv:1509.06972v1](https://arxiv.org/abs/1509.06972v1)

[4] Rick Durrett. *Probability: Theory and Examples*. Cambridge University Press, 5th edition, 2019. [doi:10.1017/9781108591034](https://doi.org/10.1017/9781108591034)
