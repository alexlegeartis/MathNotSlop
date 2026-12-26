## Theorem
Let X be a real Banach space and A a nonempty bounded open convex set. Then the following are equivalent:
(1) A is uniformly rotund;
(2) every uniformly continuous quasiconvex f:A→R has a uniformly continuous quasiconvex extension to X;
(3) every Lipschitz quasiconvex f:A→R has a uniformly continuous quasiconvex extension to X.
The forward implication (1)⇒(2) is prior theorem 5.5, (2)⇒(3) trivial, and we prove (3)⇒(1) by constructing a Lipschitz counterexample on every non-UR body. Non-LUR handled by prior theorem3.3; genuinely missing LUR/non-UR case proved below.

## Paired separation lemma
Let (u_n),(v_n) be bounded sequences in any real Banach space and ||u_n−v_n||≥ε>0. After taking an infinite subsequence and interchanging the two members independently in each chosen pair, write the pairs as (x_i,z_i). There is η>0 and for each i a norm-one g_i∈X* with
\[
 g_i(z_i)\ge\sup_j g_i(x_j)+\eta.
\]
In particular the z_i are uniformly separated from the closed convex hull L of all the x_j.

Proof: fix a free ultrafilter U on N. The coordinatewise (scalar) ultrafilter limits of the bounded sequences define p,q∈X** by p(g)=lim_U g(u_n), q(g)=lim_U g(v_n); weak* ultralimits. If p≠q, choose unit g with p(g)>q(g), reversing the names if needed. Restrict to a U-large infinite subset where both scalar evaluations are within one quarter of their limiting difference from their limits. Set high z_i=u_i and low x_i=v_i, and g_i=g; all gaps at least half the limiting difference.

Assume p=q. Suppose previous low points x_1,...,x_{i−1} and functionals g_1,...,g_{i−1} selected. In X** set E=span(p,x_1,...,x_{i−1}) (canonical embedding of X). Write d_n=u_n−v_n. The norm distance dist(d_n,E)>ε/3 on a U-large subset. Indeed, otherwise on a U-large set choose e_n∈E with ||d_n−e_n||≤5ε/12 (possible from dist≤ε/3), and boundedness of e_n plus finite dimensionality give a norm ultralimit e∈E. Since d_n converges weak* to zero, weak* lower semicontinuity of the norm yields ||e||≤5ε/12. But ||d_n||≥ε and the norm triangle inequality along U give ε≤5ε/12+||e||≤5ε/6, contradiction.

The finite-dimensional subspace E is weak*-closed; hence for d∈X**, dist(d,E)=sup{|d(g)|: g∈X*, ||g||≤1, e(g)=0 for all e∈E}. This follows by restriction from X** to the dual of the preannihilator E_perp and Hahn–Banach extension of that restriction; its kernel is E and extension preserves norm. Now choose a new index n in this U-large set, above all previous chosen indices and in all earlier U-large restrictions |g_j(u_n)|,|g_j(v_n)|<ε/12. Choose unit g_i annihilating E and |g_i(d_n)|>ε/3. Change sign and select one member to be z_i, the other x_i, so that g_i(z_i)>ε/6 and g_i(z_i)−g_i(x_i)>ε/3. This is possible: either the larger of the two evaluations (with difference positive) exceeds ε/6, or the smaller is below −ε/6, and then reverse sign and labels. Earlier low evaluations are zero by construction. Because g_i(p)=0, the restriction that both future evaluations have absolute value <ε/12 is U-large. Induct. For every i, all prior and future low evaluations are at least ε/12 below g_i(z_i), and same-pair low is even lower. Take η=ε/12. This proves the lemma including all nonseparable/nonreflexive X.

## Geometry of almost-flat support pairs
Assume C=closure A is LUR but not UR. All its support functionals strongly expose their support point (source Lemma2.6). By failure of UR, select u_n,v_n∈∂C with ||u_n−v_n||≥ε>0 and dist(m_n,∂C)→0, m_n=(u_n+v_n)/2. At a boundary point w_n with ||w_n−m_n||→0 choose a unit support functional ℓ_n of C, by Hahn–Banach. Then h_C(ℓ_n)−ℓ_n(m_n)≤||w_n−m_n||→0; nonnegative deficits of both u_n and v_n are each at most twice this quantity.

We need to choose either member as high after paired separation, with a genuine support functional attached to both. Use the Brøndsted–Rockafellar approximation theorem for the proper lower semicontinuous convex indicator δ_C: if x∈C and h_C(ℓ)−ℓ(x)≤b, b>0, then ℓ∈∂_b δ_C(x), hence there are x'∈C and ℓ'∈∂δ_C(x') satisfying ||x'−x||≤sqrt b and ||ℓ'−ℓ||≤sqrt b. Here choose b_n→0 strictly positive bounding both deficits. Apply to both endpoints, with same ℓ_n, then normalize ℓ' to unit (norm tends to one), giving genuine supporting functionals at both approximate endpoints u'_n,v'_n∈∂C. For each of these two normalized functionals, the deficit of the other endpoint tends to zero: if ℓ' before normalization supports at u'_n then
\[
 \ell'(u'_n-v'_n)\le \ell_n(u_n-v_n)+2\sqrt{b_n}+
 \sqrt{b_n}\operatorname{diam}(C),
\]
and ℓ_n(u_n−v_n)≤b_n; divide by norm ℓ'→1. Pair distances remain ≥ε/2 after deleting finitely many indices and midpoint distances to ∂C still→0 by distance Lipschitzness. Rename the approximated endpoints. The paired separation lemma selects oriented pairs (x_i,z_i), with dist(z_i,L)≥η>0, L=closed convex hull{x_i}. Let s_i be the norm-one *support functional of C at z_i* obtained by approximation, so
\[
 \Delta_i=h_C(s_i)-s_i(x_i)\longrightarrow0.
\]
Do not confuse the separation functionals g_i, used only to establish distance from L, with the supporting s_i.

The z_i have no norm-convergent subsequence: if z_i→z∈∂C, the midpoint between z and x_i stays arbitrarily close to ∂C whilst ||z−x_i||≥ε/3 eventually, contradicting LUR at z. Because X is complete, an infinite sequence with no convergent subsequence has an infinite uniformly separated subsequence (otherwise total boundedness gives Cauchy subsequence). Retain such subsequence, still write L for closed convex hull of all chosen low points; then the previous separation remains valid.

## Forced slices and nonextension
Choose ρ>0 small enough that 4ρ<η and 4ρ<inf_{i≠j}||z_i−z_j||. Since s_i strongly exposes C at z_i, choose positive h_i so small that the **closed** cap
\[
 C\cap\{s_i\ge h_C(s_i)-h_i\}\subset B(z_i,\rho)
\]
where the ball is open; this follows by first choosing a sufficiently thin strict slice and halving its width. Define the relatively closed convex set
\[
 W=A\cap\bigcap_i\{s_i\le c_i\},\qquad c_i=h_C(s_i)-h_i .
\]
All closed caps are in pairwise separated ρ-balls and at distance >η−ρ>3ρ from L. In particular W contains every x∈A with dist(x,L)≤2ρ, and is nonempty since A is dense in C and low points belong to C. For any x∈A, define the single function
\[
 f(x)=\min\{1,\operatorname{dist}(x,L)/\rho\}+\operatorname{dist}(x,W).
\]
Distance to a nonempty set is 1-Lipschitz and distance to a convex set is convex. Hence f is (1+1/ρ)-Lipschitz, nonnegative. It is quasiconvex: for 0≤b<1, its sublevel is A∩{dist(x,L)≤ρb}, since these points lie in W and all points outside W are already at distance >2ρ from L. For b=1 it is exactly W, using relative closedness in A; for b>1 it is A∩{dist(x,W)≤b−1} (inside W trivially f≤1, outside W first term equals 1). Negative sublevels empty.

Suppose F:X→R is a uniformly continuous quasiconvex extension. By continuity and density of A in C, F(x_i)=0: along points of A converging to x_i∈L, the distance to L tends to zero and those points belong to W. Write D={F≤1}, a closed convex set, D∩A=W. We claim D⊂{s_i≤c_i} for every i. Choose any point w∈A with dist(w,L)<ρ, which satisfies strict s_i(w)<c_i because every closed cap is at distance >3ρ from L. The segment [z_i,w] crosses {s_i=c_i} at t_i∈A (all nonendpoint points toward w are interior). That cut point lies inside the small ball B(z_i,ρ) by the closed-cap property. By uniform separation of high points, all other closed caps are a positive distance from that ball, and locally near t_i the set W equals A∩{s_i≤c_i}. Therefore t_i∈W⊂D. If any y∈D had s_i(y)>c_i, the initial segment from t_i toward y would remain in A and in the local neighborhood but on the excluded side, contradicting convexity of D and D∩A=W. This proves the claim without any global smoothness or boundedness of D.

Finally x_i∈D so s_i(x_i)≤c_i. The nonnegative gap c_i−s_i(x_i) is at most Δ_i→0. Pick a unit q_i∈X with s_i(q_i)>1/2 by norm-one property. Then
\[
 y_i=x_i+3(\Delta_i+i^{-1})q_i
\]
lies strictly on the excluded side s_i(y_i)>c_i, and ||y_i−x_i||→0. Consequently F(y_i)>1 whereas F(x_i)=0, contradicting uniform continuity. Thus no such F exists. The construction is global on A, not just locally defined. It also extends continuously and quasiconvexly to C by closure, so the closed-body formulation in the explicit March2026 restatement follows immediately.


## Source and context
De Bernardi and Veselý, J. Convex Analysis 30 (2023), 329–342, [Problem 4.3, p. 341](https://journalofconvexanalysis.com/articles/jca30018/jca30018.pdf#page=13). Their Theorem 3.3 gives the non-LUR case and Lemma 2.6 the strong exposure property. Their Proc. AMS (2023) Theorem 5.5 proves sufficiency of UR. Their March 2026 preprint [arXiv:2603.05206v1, p. 2](https://arxiv.org/pdf/2603.05206#page=2) explicitly identifies the remaining LUR but non-UR case as open. Its arXiv metadata title is Extending quasiconvex functions from uniformly convex sets. The paired separation lemma and moving low-level set L supply the missing necessity. This result is only about uniformly continuous quasiconvex extensions on bounded open convex sets, and does not settle mere continuous extendability of LUR bodies.

## AI Usage
OpenAI Dot identified the source and developed the separation argument, variation of the cap construction, and complete proof, and researched relevant priority.

## AI Reviewers
A separate OpenAI Dot root agent independently checked the original and 2026 restatement, paired separation, support approximation, cap construction and sublevel trapping. No formal check claimed.
