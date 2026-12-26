# Robson's exact least vertex-addition multiplier: full Conjecture 2 (2008/2009)

Status: independent OpenAI Dot root mathematical and source review passed; no prize. This resolves the entire explicit Conjecture 2, not his separate Conjecture 1 on cyclomatic exponent or the concluding question on arbitrary cuts.

## Original question and Related Work

John Michael Robson, Spanning Trees of Bounded Degree Graphs, Dagstuhl Seminar Proceedings 8431 (2008), DOI https://doi.org/10.4230/DagSemProc.08431.4 ; expanded preprint arXiv:0902.2166 (12 February 2009), https://arxiv.org/pdf/0902.2166#page=3. In §3.2, exact short statement: “Conjecture 2: f_{c,d} is achieved when G is K_d.” Robson defines f(G)=SP(G')/SP(G), where G' adds a new vertex connected to c marked vertices of the connected graph G, and the degree bound d applies to G' (simple graph). He calculates f(K_d)=c((d+1)/d)^{c−1}. His Lemma proves the conjecture by finite computation for c≤d≤11, using an exterior clique limit and enumeration of induced graphs (including >10^9 graphs for c=11). He explicitly lists unrestricted mathematical proof as a desired result in §4 p8. Dagstuhl paper gives the same question.

Current actual MathNotSlop main README connector blob 2c14a990adc566babffdb47d79c22ca2f166d474 no Robson/cyclomatic/spanning-trees-of-bounded-degree match. Root direct full Left to Solve 92,719-entry snapshot 16:03 UTC, requested exact regex 0902.2166|Robson|spanning trees of bounded degree|cyclomatic.*spanning before attack; only unrelated opg-cyclic-spanning-subdigraph-with-small-cyclomatic-number, no match. Root receipt delivered before substantive derivation. Searches exact title and source ID with modern proof/vertex addition/Schur complement plus indexed aiXiv, Zenodo, Hexagon, ProbXiv, EulerSolve, TrueTuring: no same-scope proof found. This is a conservative search receipt, not absolute priority; direct archive APIs not independently accessible in this turn. Related classical ingredients are Kirchhoff's Matrix Tree theorem, Dirichlet-to-Neumann/Kron reduction, and the scalar Jensen inequality. Dörfler–Bullo 2013, Kron Reduction of Graphs with Applications to Electrical Networks, IEEE Trans Circuits Syst I 60, 150–163, DOI 10.1109/TCSI.2012.2215780 (https://arxiv.org/abs/1102.2950) gives general Schur complement graph theory, not this extremal spanning-tree multiplier in checked source. Robson already uses electrical arguments and obtains equality examples with same exterior neighbors; no priority claimed for that example or for the classical tools.

> Conjecture 2: $f_{c,d}$ is achieved when $G$ is $K_d$.
> — Robson (2009), p. 3, §3.2.

## Theorem

Let d≥1 and 1≤c≤d be integers. Let H be a finite connected simple graph, U a set of c distinct vertices, and H^+ the graph obtained by adjoining one new vertex adjacent exactly to U. Suppose degrees in H^+ are at most d. Then
\[
  \frac{\tau(H^+)}{\tau(H)}\ge c\left(1+\frac1d\right)^{c-1}.
\]
Equality holds for H=K_d (choose any c vertices). For c≥2, equality holds precisely when (a) U is a clique, (b) every u∈U has degree d−1 in H, and (c) all vertices of U have identical sets of neighbors outside U. Thus the original minimum f_{c,d} is exact for every d,c. For c=1 every H gives equality, because the new edge is forced.

## Proof

Write N=V(H)\U, L the combinatorial degree-minus-adjacency Laplacian. Every component of N has an edge to U by connectedness, so if N is nonempty then L_NN is positive definite: the associated quadratic form is the sum of internal edge squares and squared endpoint values along edges to U; only zero vector has zero form. Let
\[
  S=L_{UU}-L_{UN}L_{NN}^{-1}L_{NU}
\]
and use S=L_{UU} when N is empty. This is the Schur-complement Dirichlet-to-Neumann matrix. It has kernel exactly constants: minimizing the nonnegative full edge energy over N given U proves positivity and shows zero energy only for globally constant extension. In particular S=P S P for P=I_c-J_c/c. Its nonzero eigenvalues λ_1,...,λ_{c−1} are positive.

Adding a star center and eliminating that vertex increases the Schur matrix by P: the center diagonal is c, columns to U are minus ones, and the added terminal diagonal is I. Choose a root u0∈U for both tree cofactors. Kirchhoff's theorem and block determinant identity first give
\[
  \tau(H)=\det(L_{NN})\det(S^{\widehat u_0}).
\]
The analogous cofactor for H^+ includes the star center, whose elimination multiplies determinant by c, leaving S+P after eliminating N. Hence
\[
  \frac{\tau(H^+)}{\tau(H)}
  =c \frac{\det((S+P)^{\widehat u_0})}{\det(S^{\widehat u_0})}
  =c\prod_{i=1}^{c-1}(1+1/\lambda_i).
\]
The final equality uses the elementary cofactor identity for a rank-(c−1) symmetric matrix with kernel span{1}: each principal cofactor is the product of positive eigenvalues divided by c. For c=1 the product is empty and the ratio is one. Empty N determinant convention is one.

Since L_NN^{-1} is positive definite, S≼L_UU. Taking traces after projection,
\[
\begin{aligned}
 \sum_i\lambda_i&=\operatorname{tr}(PSP)
 \le \operatorname{tr}(PL_{UU}P)\\
 &=\left(1-\frac1c\right)\sum_{u\in U}\deg_H(u)+\frac{2e_H(U)}c\\
 &\le (c-1)(d-1)+(c-1)=d(c-1).
\end{aligned}
\]
Indeed trace(PL_UU P)=trace L_UU−1^T L_UU 1/c; the latter quadratic form equals total degree minus twice the internal edge count. Each distinguished vertex has degree ≤d−1, and e_H(U)≤c(c−1)/2 by simplicity. This trace bound, rather than a false pointwise bound on each λ_i, is the key.

For t>0, φ(t)=log(1+1/t) is strictly decreasing with φ'=-1/[t(t+1)] and strictly convex with φ''=(2t+1)/[t²(t+1)²]. Jensen and the trace bound give
\[
 \sum_i\phi(\lambda_i)
 \ge(c-1)\phi\!\left(\frac{\sum_i\lambda_i}{c-1}\right)
 \ge(c-1)\phi(d).
\]
Exponentiate and apply determinant ratio. For H=K_d the terminal complement consists of d−c shared neighbors, and S=dP (as also follows from direct Schur elimination). Equality follows.

For completeness c≥2, equality in the bound implies every trace upper bound is attained because φ is strictly decreasing. Thus degrees of U are all d−1 and e_H(U)=binom(c,2), so U is a clique. Equality in the Schur trace term is equivalent to P L_UN L_NN^{-1} L_NU P having trace zero, hence to L_NU P=0 by positive definiteness. Each row of L_NU contains entries 0 or −1, so that row is constant on U exactly when that exterior vertex is adjacent to either all U or none. This is (c), vacuous for empty N. Conversely (a),(b) give L_UU=dI_c−J_c, and (c) gives L_NU P=0; hence S=P S P=dP, attaining equality. For c=2 Jensen equality is automatic but all trace equality arguments still apply. The c=d case under equality forces H=K_d because U already saturates the degree bound and H is connected. For d=c=1, H is a singleton if a neighbor has room, ratio one. The result holds with only the marked-vertex degree constraints in H and c≤d; no upper bound elsewhere was needed.

## Scope and limits

The other original questions concern a lower bound τ(H)≥(d+1)^{2μ/d} for every graph and the ratio across arbitrary edge cuts of size c. The present theorem does not prove either. The cut consequence is immediate when one side's endpoints are distinct (contract the other side's chosen spanning tree, as Robson notes); when endpoints repeat on both sides, the general determinant combines two noncommuting projected Green matrices and the terminal trace argument alone is insufficient. No claim for general cuts or global cyclomatic bound. No prize in source. No computation is needed for the proof, and no experimental or absolute-priority claim is made.

## Independent AI review
Root verified exact original statement, all degree bounds, cofactor trace and Jensen argument, and equality conditions. No human or Lean review claimed.


## AI Usage
OpenAI Dot developed the matrix-tree and projected trace proof and checked the sources.

## AI Reviewers
An independent OpenAI Dot review verified the exact statement, proof, and equality cases. No Lean or human review is claimed.
