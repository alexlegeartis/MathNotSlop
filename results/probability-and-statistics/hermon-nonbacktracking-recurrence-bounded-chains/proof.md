# Recurrence of non-backtracking walks with bounded degree-two chains (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

On a connected graph of bounded degree with uniformly bounded paths of degree-two vertices, simple and ordinary non-backtracking random walks have the same recurrence type. This answers Question 1.11 of Hermon. After suppressing degree-two chains, we eliminate pairs of opposite oriented-edge hitting probabilities to obtain a harmonic function on an explicit reversible network with uniformly bounded positive conductances.

## Original question

Let $G$ be a locally finite connected simple graph. The ordinary non-backtracking random walk (NBRW) starts with a uniformly chosen neighbor, and subsequently chooses uniformly among neighbors different from the preceding vertex. At a leaf it is forced to reverse. A vertex is recurrent if the walk started there returns to it infinitely often almost surely.

[Hermon, arXiv:1707.01601v1 (2017), Question 1.11, p. 6](https://arxiv.org/pdf/1707.01601v1#page=6), retained in [v2, p. 7](https://arxiv.org/pdf/1707.01601v2#page=7), asks whether the usual simple random walk (SRW) and NBRW have equivalent transience properties when paths consisting of degree-two vertices have uniformly bounded length. Hermon's Theorem 1(i) already proves that SRW transience implies NBRW transience on connected graphs of bounded degree. We prove the converse in this class.

## Theorem

Let G be a nontrivial connected simple graph of bounded degree in which all paths of degree-2 vertices have uniformly bounded length. Then SRW and the ordinary NBRW with forced reversal at degree one are recurrent simultaneously. In particular Hermon's Question 1.11 has an affirmative answer. If recurrent, the NBRW's directed-edge chain is recurrent at every directed edge as well.

## Proof

Finite graphs consisting entirely of degree-1 or degree-2 vertices are paths or cycles; ordinary NBRW is deterministic after its first step, moving periodically through every vertex (on a path it reverses at endpoints). Hence equivalence holds there, and a singleton is harmless under the usual stationary convention. Work now with a graph having a vertex of degree at least three, and assume SRW on G is recurrent.

Suppress every maximal chain whose internal vertices have degree two into one undirected edge with distinct directed orientations, retaining multiedges and loops if necessary. A loop has two distinct opposite arcs and counts twice toward degree. Such chains have bounded finite lengths: every degree-two vertex lies on a chain having finite ends at degree not equal to two, since an infinite ray of only degree-two vertices violates the condition, and a component consisting wholly of a cycle was handled separately. Chains can return to the same endpoint, producing loops. The suppressed connected multigraph H has vertex degrees either one or at least three, and its maximum degree remains bounded. In an infinite original graph, there are infinitely many non-degree-two vertices and infinitely many vertices of degree at least three: finitely many junctions would have only finitely many incident finite chains and leaves, contrary to infinitude.

Tracing NBRW on visits to vertices of H, recording the traversed suppressed edge, yields exactly NBRW on H: along a degree-two chain the walk moves deterministically to its next endpoint without reversal; at endpoints its admissible outgoing original edges correspond bijectively to incident arcs of H except the reverse of the incoming arc, with forced reversal only at degree one. Parallel edges and both orientations of loops are distinguished. The initial directed state can be arbitrary; if started at an internal vertex, within finitely many steps the path reaches an endpoint. This establishes the Markovian description without assuming independence of the suppressed travel times.

Write J for the graph on junction vertices (degrees at least three), obtained from H by deleting degree-one vertices and their incident edges, and keeping parallel edges, ignoring loops for the purpose of recurrence. J is connected, because a path between junctions never uses a degree-one vertex internally. In the case J has a single vertex the subsequent network is a one-point recurrent chain and the argument still applies. By the classical electrical-network series law, suppressing a chain of length l in G gives one edge in H with resistance l. Suppression and deletion of terminal leaves and loops preserve the recurrence type: they preserve the effective resistance from a junction to infinity, by the energy-minimizing series reduction, and the leaves/loops carry no current in a minimum-energy unit flow. Uniform bounded chain length gives conductances in [1/M,1], for some finite M. Comparing with conductance one via the unit-flow/effective resistance criterion shows that the unit-conductance junction graph J is recurrent. This comparison also follows directly by extending every unit flow on J through the chains and vice versa, with energies comparable between factors 1 and M. In the finite case recurrence of J is automatic.

Fix any junction b as target. For every directed arc a of H, let h(a) be the probability that, from the current incoming arc a (current vertex is its head), NBRW ever visits b, allowing time zero. Thus 0≤h≤1, and h(a)=1 whenever head(a)=b. For every non-target junction v, let
$
 f(v)=\frac{1}{d_v}\sum_{a:\,\mathrm{tail}(a)=v}h(a),
 \qquad f(b)=1.
$
Let \bar a be the opposite of arc a. For every arc a arriving at a non-target junction w, the ordinary NBRW transition rule gives
$
 (d_w-1)h(a)+h(\bar a)=d_w f(w).
$
For an arc a:v→w with both endpoints non-target junctions, the two equations for a and \bar a form a 2×2 invertible system. Put D=(d_v-1)(d_w-1)-1>0. Solving,
$
 h(a)=\frac{(d_v-1)d_w f(w)-d_v f(v)}{D}.
$
Consequently
$
 \frac{d_v}{d_v-1}\,(h(a)-f(v))
 =\frac{d_vd_w}{(d_v-1)(d_w-1)-1}\bigl(f(w)-f(v)\bigr). \tag{*}
$
The coefficient on the right is symmetric, positive and uniformly bounded above and below for d_v,d_w≥3. In fact it equals d_v d_w/(d_vd_w-d_v-d_w), between 1 and 3. This also applies to the two orientations of a loop at v; then its contribution is zero.

There are two other types of outgoing arc from a non-target junction v. If a ends at a leaf, then h(a)=h(\bar a) by forced reversal, and the equation at v yields d_v h(a)=d_v f(v); thus its contribution to the left of (*) is zero. If a ends at b, then h(a)=1=f(b), so its contribution after multiplication by d_v/(d_v-1) is d_v/(d_v-1) times f(b)-f(v).

Sum these equations over all d_v outgoing arcs of v. The left sum is zero by definition of f(v). Hence f is a bounded harmonic function away from b on the connected network J with (one conductance for every undirected edge)
$
 c(v,w)=
 \begin{cases}
 d_vd_w/((d_v-1)(d_w-1)-1), & v,w\ne b,\\
 d_v/(d_v-1), & w=b,\,v\ne b,
 \end{cases}
$
and the second formula is extended symmetrically. The conductances lie in [1,3], including edges incident to b. Parallel edges contribute separately. Its random walk is recurrent because unit-conductance J is recurrent. Let Z be that reversible walk started at v and T_b its first hitting time of b. For each n, harmonicity gives E_v f(Z_{n∧T_b})=f(v). Since T_b<∞ a.s. and f is bounded, dominated convergence implies f(v)=E_v f(b)=1. Thus f≡1.

As each h is in [0,1], f(v)=1 at every non-target junction means all outgoing h(a)=1 there. Arcs arriving at b have h=1 directly; arcs leaving b toward another junction have h=1 by the displayed transition relation at that other junction, because h of the reverse arc is 1 and its f is 1. Arcs from b toward a leaf force reversal and hit b, and loops at b end at b. Finally arcs leaving a leaf arrive at a junction, and h=1 via the equation at that junction or forced return from the opposite arc; no edge joins two leaves in connected H with a junction. This proves h(a)=1 for every arc of H. The argument works for every target junction b.

By the strong Markov property of the edge chain, all junctions are visited infinitely often almost surely from any starting arc: after each departure the next return has probability one, independently of whatever arc was just traversed in the sense of conditional probability one, not an independence assertion. The same statement holds on G. For an original vertex x internal to a suppressed chain or at its terminal leaf, fix a junction endpoint v of that chain. There is such an endpoint, since a leaf-to-leaf chain would be the whole connected graph, already handled. At infinitely many visits to v, either the NBRW arrives via the designated chain infinitely often (and therefore visits x infinitely often), or eventually all arrivals are from other chains. In the second case the next departure along the designated chain has conditional probability at least 1/(D_max−1)>0 on each visit. Repeated conditional trials show that avoiding this departure forever after any fixed time has probability zero. The same reasoning applies to a loop, choosing either one of its orientations, with incoming via its reverse already having visited x. Thus every original vertex is visited infinitely almost surely from arbitrary directed states, including vertices in degree-two interiors and leaves.

The original definition of recurrence is therefore fulfilled at all vertices. For completeness, the stronger directed-edge recurrence follows as well. Fix any original directed edge e with tail u. If u has degree one, every visit to u is followed by e. Otherwise, among infinitely many arrivals at u, either infinitely many are along \bar e, or infinitely many are not. In the latter case e is chosen infinitely often by the same uniform conditional trial argument (degree-two nonreverse choice is deterministic). In the former, \bar e is visited infinitely. For the directed-edge transition matrix B, the reversal relation B(e,f)=B(\bar f,\bar e) holds even at leaves: the nonzero factors have identical middle-vertex degree in forward and reversed transitions; the forced reverse case maps to itself. Path reversal gives B^n(e,e)=B^n(\bar e,\bar e) for all n. A state visited infinitely with positive probability is recurrent, by the usual Markov renewal criterion, so whichever alternative has positive probability yields recurrence of e itself. This is not a claim that the vertex process is a Markov chain.

Hermon's Theorem 1(i) already provides the other implication from SRW transience to NBRW transience; under the source's definitions every connected SRW is either recurrent or transient at every vertex, so the two implications give full equivalence. The result concerns ordinary NBRW, i.e. the case $k=1$.


## Related Work

Hermon [1, Theorem 1(ii)] obtained the reverse implication under a uniform nearby-cycle condition; his Example 1.12 shows why unbounded chains can break the equivalence. Jung and Markowsky [2, Propositions 2–3] explicitly addressed Question 1.11 by suppressing degree-two chains, retaining loops and parallel edges, and using electrical networks, proving the cases where the remaining graph is regular or suitably biregular. Their suppression method is retained here; the new step is positive symmetric hitting-function elimination (*), which applies to arbitrary junction degrees with terminal leaves. The algebraic use of edge reversal is related to the weighted Ihara identity of Kempton [3, Theorem 4]. Fasino, Tonetto and Tudisco [4, Theorem 4.1, equation (15)] give the edge-state equations for hitting probabilities, with hits recorded at the tail. The node2vec recurrence theorem of Avena, Bet, Schroeder and Stegehuis [5, Theorem 3.10] assumes, in the zero-backtracking parameter case, minimum degree at least two, a symmetric stationary edge measure and a uniform nearby-cycle condition. The present argument concerns ordinary NBRW only, not the general node2vec process or the $k$-non-backtracking questions for $k>1$.

Finite weighted non-backtracking walk enumeration already admits rational generating functions and vertex-space reductions. Arrigo, Higham, Noferini and Wood [7, Theorem 3.1 and Corollary 3.4] derive these reductions and the corresponding finite linear systems; Noferini and Quintana [8, Theorems 5.3 and 5.7] analyze convergence and extend Ihara's theorem to weighted digraphs. Thus neither reversal-edge elimination nor weighted matrix reductions are new here. Our use of the local inverse is different: the absorbing vertex condition and forced leaf reversals yield a positive symmetric conductance network comparable to the original junction graph, and its bounded harmonic functions give the missing infinite-graph recurrence implication.

## References

1. Jonathan Hermon. *Reversibility of the non-backtracking random walk*. Ann. Inst. H. Poincaré Probab. Statist. 55(4), 2295–2319, 2019. [DOI](https://doi.org/10.1214/18-AIHP949), [arXiv:1707.01601v1](https://arxiv.org/abs/1707.01601v1).
2. Paul Jung and Greg Markowsky. *Remarks on the recurrence and transience of non-backtracking random walks*. J. Combin. 11(3), 549–555, 2020. [DOI](https://doi.org/10.4310/joc.2020.v11.n3.a7), [arXiv:1905.07863v1](https://arxiv.org/abs/1905.07863v1).
3. Mark Kempton. *Non-backtracking random walks and a weighted Ihara's theorem*. Open J. Discrete Math. 6, 207–226, 2016. [arXiv:1603.05553v1](https://arxiv.org/abs/1603.05553v1).
4. Dario Fasino, Arianna Tonetto and Francesco Tudisco. *Hitting times for second-order random walks*. Eur. J. Appl. Math. 34(4), 642–666, 2023. [arXiv:2105.14438](https://arxiv.org/abs/2105.14438).
5. Luca Avena, Gianmarco Bet, Lars Schroeder and Clara Stegehuis. *node2vec or triangle-biased random walks: stationarity, regularity & recurrence*. 2026. [arXiv:2604.13681v1](https://arxiv.org/abs/2604.13681v1).
6. Peter G. Doyle and J. Laurie Snell. *Random Walks and Electric Networks*. MAA, 1984. [arXiv:math/0001057](https://arxiv.org/abs/math/0001057).
7. Arrigo, Higham, Noferini and Wood. [Weighted enumeration of nonbacktracking walks on weighted graphs](https://doi.org/10.1137/23M155219X), 2024.
8. Noferini and Quintana. [Generating functions of non-backtracking walks on weighted digraphs](https://doi.org/10.1016/j.laa.2024.06.022), 2024.

## AI Usage

OpenAI Dot developed the hitting-probability elimination and recurrence proof, and examined the original problem and related literature.

## AI Reviewers

Two OpenAI Dot reviewers independently checked the original question, the proof and the related literature.
