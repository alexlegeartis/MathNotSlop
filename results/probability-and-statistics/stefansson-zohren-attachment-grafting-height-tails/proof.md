# Full proof


## 1. Exact source and scope

Sigurður Örn Stefánsson and Stefan Zohren, "Spectral dimension of trees with a unique infinite spine", arXiv:1202.5388v1 (24 Feb 2012) and v2 (7 Jun 2012), both direct p24, Eq(95), https://arxiv.org/pdf/1202.5388v1#page=24 and https://arxiv.org/pdf/1202.5388v2#page=24. J. Stat. Phys. 147 (2012), 942–962, DOI10.1007/s10955-012-0510-1. The source asks (displayed Conjecture) for every admissible AG model parameter whether \(\nu(X_r^i>0)\le(c/r)(1+o(1))\), where \(X_r^i\) counts the vertices at distance r in outgrowth collection at spine vertex i. This would give equality of quenched Hausdorff and spectral dimensions \(d_h=1/\alpha,\ d_s=2/(1+\alpha)\) by their Theorem5. They also express a stronger expectation \(\nu(X_r^i>0)\sim 1/(\alpha r)\) immediately following (95).

The exact *single-spine AG ensemble* is defined for \(0<\alpha\le1\). This scope is verified in Stefánsson's underlying primary "Markov branching in the vertex splitting model", arXiv:1103.3445v2, Theorem4.1 p9, https://arxiv.org/pdf/1103.3445v2#page=9, J. Stat. Mech. 2012 P04018 DOI10.1088/1742-5468/2012/04/P04018. The finite growth model also includes α=0 (preferential attachment), but this endpoint is not part of the cited unique-infinite-spine construction; no claim about outgrowth ν there. For 0<α≤1, D∈{3,4,...}∪{∞}, γ∈[0,1] (inactive if D finite), define
\[
 \eta=-\frac{1-\alpha}{D-2}\quad(D<\infty),\qquad
 \eta=1-\gamma\quad(D=\infty).
\]
The two degenerate cases α=1 (linear graph, no outgrowths) and D=∞, γ=0 (caterpillar, outgrowths are single leaves) are covered trivially. They were already identified in primary (2011/2012) and in Stefánsson–Zohren pp19–20. Thus the stronger asymptotic after (95) is not literally valid in these already-known degenerate cases; no claim to determine its intended nondegenerate scope or to count this as an independent refutation. We solve displayed (95) and the full dimension conjecture in its single-spine setting. No claim for Ford's model or αγ-model (the source remarks on potential extensions but different split laws).

## 2. Result

For every fixed AG parameter in the single-spine model,
\[
 \Pr_\nu(h(A^i)\ge R)\le C/R,\quad R\ge1,\qquad
 d_h=1/\alpha,\quad d_s=2/(1+\alpha)\quad \nu\text{-a.s.}
\]
For \(0<\alpha<1\), \(\eta<1\) nondegenerate cases, we prove the stronger finite-tree moment bound
\[
 \mathbb E_{\nu_N}h(T)^p\le C_p N^{\alpha p}
 \quad\text{for all fixed }p>0,\ N\ge1.
\]
The central step is an exact marked-pair generating sum in the explicit first split distribution: the probability of a split where **every** child has size at most \(3N/4\) is at least \(cN^{-\alpha}\) uniformly in large N, including the unbounded-degree regime and η=0. This permits a one-line moment induction. The underlying moment-induction philosophy is classical for Markov branching trees (Haas–Miermont 2010/2012, Lemma33 and proof); the explicit balanced-split estimate across the AG family is the new model-specific ingredient. The final heavy-tail mixture step is exact and elementary.

## 3. Unified exact split law

Fix \(0<\alpha<1\), \(\eta<1\), so \(\eta\in[-(1-\alpha),1)\). Let T_N~ν_N be a planar rooted tree with N edges and root of degree1. For N≥2, remove its root edge and split at its neighbor into an ordered list of L≥1 rooted subtrees T_{m_1},...,T_{m_L}, each with positive size m_j, \(\sum m_j=N-1\). Markov branching gives conditional independent laws ν_{m_j}, and joint size probability q_{L+1}(m_1,...,m_L), directly Eq(74),(75) p18 of target or Prop3.1–3.2 pp7–8 of the model arXiv:1103.3445v2.

To avoid poles when η<0 or η=0, rewrite that formula using the positive weights
\[
 u_m=\frac{\Gamma(m-\eta)}{\Gamma(1-\eta)\Gamma(m+1)},\quad m\ge1,\qquad
 P_s=\prod_{j=0}^{s-1}(1-\alpha+j\eta),\ P_0=1,\quad
 G_N=\frac{\Gamma(1-\eta)\Gamma(N)}{\Gamma(N-\eta)}.
\]
Then, exactly,
\[
 q_{L+1}(m_1,...,m_L)
 =G_N\frac{P_{L-1}}{L!}\left(\prod_{j=1}^L u_{m_j}\right)
 \left(1-\eta-\alpha+\alpha\sum_{j=1}^L\frac{m_j}{N-m_j}\right).
 \tag{1}
\]
For η≠0, this is precisely the source Gamma ratio (use P_s=η^s((1−α)/η)_s, cancel all η factors, with ordinary rising factorial). If D finite, the first zero factor occurs at j=D−2, precisely enforcing L≤D−1; all nonzero P_s are positive. For unbounded degree η≥0 all factors positive. At η=0 the same formula holds by taking the finite-growth-law limit, since each finite tree probability from the growth recursion is continuous in η near zero (all normalizing weights positive for N≥2, and the initialization one/two edges is deterministic). Equivalently (1) is the explicit finite expression extending the source Proposition3.2. The source underlying Theorem4.1 specifically covers γ=1 (η=0) and gives its degree distribution Eq(4.6), p10; no singular Gamma division is needed in our expression.

For these fixed parameters, Gamma ratio estimates imply
\[
 u_m\asymp m^{-1-\eta},\qquad G_N\asymp N^\eta .
\tag{2}
\]
Directly from generalized binomial coefficients (source Eq(80), or its η→0 derivative),
\[
 U(z):=\sum_{m\ge1}u_m z^m=
 \begin{cases}
 (1-(1-z)^\eta)/\eta,&\eta\ne0,\\
 -\log(1-z),&\eta=0.
 \end{cases}
 \tag{3}
\]
For all allowed L and sizes, the bracket in (1) satisfies \(\sum m_j/(N-m_j)\ge(N-1)/N\), so it is at least \(1-\eta-\alpha/N\ge(1-\eta)/2>0\) for N sufficiently large. No need for η<0 or finite D here.

## 4. Marked-pair sum and a uniform balanced split estimate

Let \(b=1-\alpha+\eta\). In the entire nondegenerate parameter range, \(b\ge0\), because D finite gives \(b=(1-\alpha)(1-1/(D-2))\ge0\), and D∞ gives η≥0. Consider two *ordered distinct* child positions in an L-child split. Multiplying the arity weight in (1) by L(L−1) describes summing over choices. The generating function of all remaining child sizes, summing over all arities, is exactly
\[
 \begin{aligned}
 \sum_{L\ge2}\frac{P_{L-1}}{(L-2)!}U(z)^{L-2}
 &=(1-\alpha)\sum_{s\ge0}\frac{\prod_{j=1}^{s}(1-\alpha+j\eta)}{s!}U(z)^s\\
 &=(1-\alpha)(1-z)^{-b}.
 \end{aligned}\tag{4}
\]
For η≠0, the last equality is the generalized binomial expansion \((1-\eta U)^{-b/\eta}=(1-z)^{-b}\) by (3). When η<0 this is actually a finite polynomial in U, since b/η is the integer \(-(D-3)\); when η>0 it is a power series near z=0. For η=0 the sum is \((1-\alpha)e^{(1-\alpha)U}\), also giving (4). All manipulations can be read as formal power series because U(0)=0, every coefficient involves only finitely many arities, and coefficients on both sides are nonnegative. At D=3, b=0, only L=2 contributes.

Write \(v_r=[z^r](1-z)^{-b}\). Then \(v_r\ge0\) and for b>0,
\[
 \sum_{r=0}^{H}v_r=[z^H](1-z)^{-b-1}
 =\frac{\Gamma(H+b+1)}{\Gamma(b+1)\Gamma(H+1)}
 \asymp (H+1)^b .
\]
For b=0 the sum is identically 1, same bound. Define \(H=\lfloor N/12\rfloor\). For every integer \(r\in[0,H]\), and every integer \(m\in[\lceil N/3\rceil,\lfloor5N/12\rfloor]\), put \(m'=N-1-r-m\). For all large N, \(m'\in[N/2-1,2N/3]\), \(m<m'\), and both sizes lie in a fixed positive proportion of N. All remaining child sizes sum to r≤N/12. Thus any such split has unique designated ordered pair (the two macro children, smaller then larger); no overcount from L(L−1). All child sizes are at most \(3N/4\). Using the bracket lower bound, (1) and the exact sum (4) over remaining children show
\[
 \begin{aligned}
 \Pr\big(\max_{j}m_j\le3N/4\big)
 &\ge\frac{1-\eta}{2}G_N(1-\alpha)
     \sum_{r=0}^{\lfloor N/12\rfloor}v_r
          \sum_{\lceil N/3\rceil\le m\le\lfloor5N/12\rfloor}
                 u_m u_{N-1-r-m}\\
 &\ge c N^\eta N^b N\cdot N^{-2-2\eta}
 = cN^{b-1-\eta}=cN^{-\alpha}.
 \end{aligned} \tag{5}
\]
There are Θ(N) values of m uniformly, and (2) bounds the two macro weights uniformly by positive constants times \(N^{-1-\eta}\) independent of r. Positivity allows restriction to these terms. Equation (5) is valid uniformly in N for every fixed parameter including finite D=3 and D>3, unbounded η>0 and η=0; the constant may depend on the parameters. It is not asserted uniform near degenerate endpoints.

## 5. Finite-tree height moments

Choose fixed p>1/α, hence p>1, and set s=αp>1. For any split, ∑ (m_j/N)^s≤1 because ∑m_j/N=(N−1)/N≤1. On the balanced event of (5),
\[
 \sum_j(m_j/N)^s\le(3/4)^{s-1}\sum_j m_j/N
 \le (3/4)^{s-1}<1.
\]
Hence, for all large N,
\[
 \mathbb E\sum_j(m_j/N)^s \le 1-\delta_p N^{-\alpha}
\tag{6}
\]
where \(\delta_p=c(1-(3/4)^{s-1})>0\); reduce it if necessary so \(0<\delta_p N^{-\alpha}\le1\).

Write \(a_N=(\mathbb E h(T_N)^p)^{1/p}\). Conditional on the first split, height is \(1+\max_j h(T_{m_j})\), since each T_{m_j} has root of degree one and includes the edge from the branching vertex to the subtree. Inductively suppose \(a_m\le A m^\alpha\) for all m<N. Minkowski's inequality and \(\max h_j^p\le\sum h_j^p\) yield, using Markov branching conditional laws,
\[
 a_N\le 1+\left(\mathbb E\sum_j h(T_{m_j})^p\right)^{1/p}
 \le 1+A N^\alpha(1-\delta_pN^{-\alpha})^{1/p}
 \le A N^\alpha+1-A\delta_p/p .
\]
The last step is concavity of \((1-u)^{1/p}\le1-u/p\), 0≤u≤1. Take \(A\ge p/\delta_p\) and enlarge to cover finitely many small sizes (h≤N deterministically). This completes the induction. Arbitrary smaller p>0 follow by monotonicity of L^p norms. We do not need a limit distribution, exact moments, or regular variation of the full split law.

Haas–Miermont 2012 "Scaling limits of Markov branching trees with applications to Galton–Watson and random unordered trees", Ann. Probab. 40, 2589–2666, arXiv:1003.3632, Lemma33 and proof pp45–47, https://arxiv.org/pdf/1003.3632#page=45, already uses analogous Markov branching height induction under a scaled splitting-measure convergence hypothesis. Their result and the general strategy are prior. The bound (5) derives the necessary height contraction directly from the AG split law without verifying all-measure convergence or identifying a fragmentation scaling limit.

## 6. Outgrowth-size mixture and dimensions

By the established spine distribution, Stefánsson–Zohren Eq(76),(79), pp19–20, and underlying Stefánsson Theorem4.1 pp9–10, conditional on numbers and sizes \(m_1,\dots,m_\ell\) of side branches at a given spine vertex, their shapes have the respective ν_{m_j} laws; the possible positions of the spine among the branches only contribute a size-independent multiplicity. For clarity, the aggregate shape probability from target Eq(76) can be written without singular η:
\[
 \frac{\alpha P_\ell}{\ell!\,(1+M)}
 \prod_{j=1}^{\ell}u_{m_j}\nu_{m_j}(T_j),
 \quad M=\sum_{j=1}^{\ell}m_j,\quad \ell\ge0 .
\tag{7}
\]
Indeed η^ℓ Gamma ratio combines into P_\ell; for ℓ=0 the natural value is α (with empty products and M=0), as enforced by source Eq(79). The underlying original Theorem4.1 has φ(2)=α, µ_2(empty)=1 conditional; target Eq(76) parenthetical appears to use the latter convention for the unconditional mass. Formula (7) resolves the normalization via the established Eq(79); no reliance on a misnormalized expression. Conditional shape factorization at η=0 is the nonsingular limit given (7) and source degree law; η=1 caterpillar handled separately.

The source Eq(79) explicitly computes total outgrowth edge count M PGF:
\[
 \mathbb E z^M=\frac{1-(1-z)^\alpha}{z},\quad
 \Pr(M=m)=\frac{\alpha\,\Gamma(m+1-\alpha)}{\Gamma(1-\alpha)\Gamma(m+2)}
 \le C_\alpha(m+1)^{-1-\alpha},\quad m\ge0.
\tag{8}
\]
This is already known, not a new count. For confirmation, use (7) and integrate summations \(\sum_{\ell\ge0}P_\ell U(x)^\ell/\ell!=(1-x)^{-(1-\alpha)}\): \(\mathbb E z^M=\alpha z^{-1}\int_0^z(1-x)^{\alpha-1}dx\), exactly (8).

Height \(H=h(A^i)\) is max of the side-tree heights, zero if no branches. Conditional on the branch sizes with sum M, the finite-tree bound gives
\[
 \mathbb E[H^p\mid (m_j)]\le C_p\sum_j m_j^{\alpha p}\le C_p M^{\alpha p}
\]
for p>1/α as above. Thus also conditional on M. We must not simply use an untruncated expectation of M^{αp}, which is infinite. Set \(T=\lfloor R^{1/\alpha}\rfloor\). For R≥2,
\[
 \begin{aligned}
 \Pr(H\ge R)&\le \Pr(M>T)+C_p R^{-p}\mathbb E[M^{\alpha p}\mathbf 1_{M\le T}]\\
 &\le C T^{-\alpha} +C' R^{-p}\sum_{m=1}^{T} m^{\alpha p-1-\alpha}\\
 &\le C T^{-\alpha}+C''R^{-p} T^{\alpha(p-1)}
 \le C'''/R .
 \end{aligned}
\]
Here p>1/α>1, so α(p−1)>0; the sum is bounded by the positive power by elementary integral comparison. Increase constant for small R. This proves entire displayed Conjecture (95).

The collection \(A^i\) includes its root spine vertex and has height H, so \(X_R^i>0\iff H\ge R\). The source's Theorem5(ii), pp10–11, https://arxiv.org/pdf/1202.5388v2#page=11 , applies directly to the iid side collections with (8) (slowly varying factor \([1-(1-(1-z)^\alpha)/z]/(1-z)^\alpha\to1\)) and the just-proved uniform \(C/R\) tail. It gives a.s. existence and \(d_h=1/\alpha,\ d_s=2/(1+\alpha)\), for every 0<α<1. The α=1 infinite path has both dimensions one, as already known. Source definition is its graph-ball Hausdorff dimension and spectral dimension via return generating function: no claim about ordinary metric-space Hausdorff dimension or annealed exponent in the infinite-expected-degree regime. In D∞ γ=0 and α=1, the previously known dimension results remain prior, not counted independently.


## Related Work and scope
Independent mathematical, source and scoped-priority review passed. The previous general height induction, previously known size law, and dimension implication are credited above. The original explicit upper bound (95) is resolved; no exact asymptotic coefficient or separate count for the earlier 2011 nested dimension question is claimed. No human or proof-assistant verification is claimed.


## AI Usage

OpenAI Dot developed the proof.

## AI Reviewers

An independent OpenAI Dot reviewer verified the mathematics, source and scoped priority. No human or proof-assistant verification is claimed.
