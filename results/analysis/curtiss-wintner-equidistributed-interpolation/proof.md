# Analyticity forced by equidistributed polynomial interpolation

[Original question](https://msp.org/pjm/1962/12-3/pjm-v12-n3-p09-p.pdf#page=14), Curtiss (1962), p. 875. The first, all-strongly-equidistributed clause is answered; the fixed-powers clause is not.

## Theorem

Let f belong to the disk algebra A(D). The following are equivalent:
1. f is holomorphic on an open neighborhood of the closed unit disk.
2. For every strongly equidistributed sequence of finite interpolation node sets S_n (each with n distinct nodes on T), the degree ≤n−1 interpolants L_n(f;z) converge to f(0) at z=0.
3. The same as 2 but requiring S_n={ζ_1,…,ζ_n} for one sequence of pairwise distinct points (every prefix strongly equidistributed).

Moreover 1 implies uniform convergence on the closed disk for every such array (Fejér's classical direction). If 1 fails, a nested array as in 3 can be chosen with limsup_n |L_n(f;0)|=∞. The short proof of 2⇒1 is logically independent of the nested companion.

## Basic row lemma and proof

We use a slightly general lemma to permit the nested companion: g is bounded holomorphic in D and continuous from D to T except at a finite set E of boundary points, and has no holomorphic extension across the entire closed disk. For every fixed finite forbidden set E'⊃E, arbitrarily large n admit a row S of n distinct points disjoint from E' with discrepancy o(n), |L_n(g;0)| arbitrarily large, and S consisting of one rotated regular N-gon plus m=o(n) further nodes. The asymptotic statements refer to a sequence of such rows.

Write g(z)=Σ_{k≥0} a_k z^k. Its series radius is exactly one, so there is a subsequence of k→∞ with a_k≠0 and r_k=max(0,−log|a_k|)=o(k). Set n=floor(2k/3), j=k−n, m=ceil(sqrt(n(r_k+log n))), and N=n−m. Then m→∞, m/n→0, r_k/m→0, and 0≤j<N for large k. For arbitrary rows of n distinct unit-circle points λ_i, let ω(w)=∏_{i=1}^n(w−λ_i) and h_j be the complete homogeneous symmetric polynomial of degree j in them. The Lagrange formula at zero gives
 L_n(z^{n+j};0)=−ω(0) Σ_i λ_i^{n+j−1}/ω'(λ_i)=−ω(0) h_j(λ).
The second equality is the coefficient of w^{−n−j} in the partial fraction identity 1/ω(w)=Σ_i[ω'(λ_i)(w−λ_i)]^{−1}, using 1/ω(w)=w^{−n}∏(1−λ_i/w)^{−1}. In particular |L_n(z^{n+j};0)|=|h_j(λ)|. Here |ω(0)|=1.

Initially take a confluent row of the N-th roots of unity and m copies of a single point ξ∈T. The polynomial h_j is defined and continuous even for coincident nodes, since its generating function is ∏(1−λ_i t)^{−1}. In this confluent row that is (1−t^N)^{−1}(1−ξt)^{−m}; because j<N, h_j=ξ^j binom(j+m−1,m−1). Keep the regular N-gon fixed and perturb only the m extra nodes to be pairwise distinct on T and different from all existing nodes. By continuity of the polynomial h_j they can be chosen to preserve at least half the binomial's modulus. No interpolation at coincident nodes is used, only symmetric-polynomial continuity. Since j/(m−1)→∞, the product formula for the binomial yields
 log binom(j+m−1,m−1) ≥ (m−1)log(j/(m−1)),
which tends to ∞ and dominates r_k because r_k/m→0. Consequently |a_k| |h_j(λ)|→∞.

For the fixed perturbed row rotate all nodes by e^{iθ}; the Lagrange coefficients c_i for evaluation at 0 are unaffected, because each is ∏_{l≠i}(−λ_l)/(λ_i−λ_l). Thus I(θ)=Σ_i c_i g(e^{iθ}λ_i) is a bounded measurable function on the angular circle outside finitely many forbidden rotations; define arbitrary values on the null exceptional set. Its k-th Fourier coefficient is exactly
 (1/2π)∫ I(θ)e^{−ikθ}dθ = a_k Σ_i c_i λ_i^k = a_k L_n(z^k;0).
Indeed the Fourier coefficient of g on T is a_k: use the Cauchy formula for circles of radius ρ<1, then dominated convergence as ρ↑1, since g is bounded in D and extends continuously to each nonexceptional point. The finite Lagrange combination can be integrated term by term; no absolute boundary Taylor convergence is assumed. The coefficient identity implies ess sup |I|≥|a_k||h_j(λ)|. Choose a rotation outside the finitely many hitting E' and with magnitude >half this bound. (For the unexceptional disk algebra case I is continuous, but that is not needed.) This proves the claimed divergent row construction.

For every angular interval the regular N-gon count differs from N times normalized arc length by at most 2, uniformly in its rotation; the m additional nodes contribute absolute error ≤m. Hence the resulting rows are strongly equidistributed as n→∞. For a nonnested array, choose this subsequence with distinct increasing n, and fill every missing row size by regular roots. This gives one full array with limsup |L_n(f;0)|=∞, proving 2⇒1.

## Sufficiency, classical direction

If f is analytic on a neighborhood of the closed disk, choose R>1 such that f is holomorphic on |z|≤R. For any fixed r>1 strong equidistribution implies
 n^{−1}log|ω_n(w)|→log r uniformly on |w|=r.
This follows by weak convergence of node measures to Haar measure, uniformity from compactness/equicontinuity of the continuous family log|w−λ| with |w|=r, and the log expansion log|w−λ|=log r+Re log(1−λ/w) whose angular mean equals log r. Fix 1<r<R. Maximum modulus gives sup_{|z|≤1}|ω_n(z)|≤(r+ε)^n for large n, whereas inf_{|w|=R}|ω_n(w)|≥(R−ε)^n. The ordinary Cauchy interpolation-error formula
 f(z)−L_n(f;z)=(1/2πi)∮_{|w|=R} [ω_n(z)/ω_n(w)] f(w)/(w−z) dw
then proves uniform convergence on the closed disk, taking ε small enough that r+ε<R−ε. This is the already known Fejér implication.

## Nested companion

We now choose a single sequence of distinct boundary nodes, proving 3⇒1, not merely a subsequence of unrelated rows. Suppose f does not extend. At a finite stage let P be the set of old points, |P|=M; let p interpolate f on P (zero for empty P), and W(z)=∏_{ζ∈P}(z−ζ) (1 if P empty). Then
 g=(f−p)/W
is holomorphic in D and continuous to T\P, and cannot extend holomorphically to the entire closed disk (otherwise f=p+Wg would extend). For any new disjoint row S of size n,
 L_{M+n}(f;z;P∪S)=p(z)+W(z)L_n(g;z;S)
by interpolation and degree, also when P empty. At zero |W(0)|=1.

If g is bounded on T\P, say by B, then it is bounded throughout D by B. To prove this without assuming continuity at P, replace W by W_R(z)=∏(z−Rζ), R>1. On T one has |z−Rζ|≥|z−ζ|, since the difference of the squares is (R−1)(R+1−2 Re(z\barζ))≥0. Thus |(f−p)/W_R|≤B on T\P and, since its numerator vanishes at P, also on P. This quotient belongs to the disk algebra, so maximum modulus bounds it throughout D; let R↓1. Apply the row lemma with E'=P to get arbitrarily large n and S of the required form with |L_n(g;0)|>s+|p(0)| at stage s, as well as m/N≤1/s.

If g is unbounded on T\P, there is a sequence t∈T\P approaching an old point ζ∈P along which |g(t)|→∞; away from P compactness gives boundedness. Fix any large regular N-gon whose rotated nodes are disjoint from P. Add the further point t near ζ (different from all base vertices). The Lagrange weight for t at zero tends to a nonzero finite number, since each factor (−λ)/(ζ−λ) is nonzero and finite; all weights for the fixed base nodes stay bounded as t→ζ, because the limiting full node list consists of distinct nodes. Their g values are fixed finite. Hence the magnitude of the interpolant at zero tends to ∞. Choose t to meet the same bound, with m=1 and N as large as desired. In both cases choose the new row size n≥s(M+1) and m/N≤1/s. The enlarged endpoint satisfies |L_{M+n}(f;0)|>s.

It remains to order each new regular polygon so that every intermediate prefix, not merely each stage endpoint, is strongly equidistributed. For any N, take Q=2^r the smallest power of two ≥N. List indices from 0 to Q−1 in binary bit-reversal order b_i, deleting those with b_i≥N. The retained order b_i/N gives the regular N-gon. For any prefix of q original indices, its decomposition into O(log(q+2)) aligned dyadic blocks gives, after bit reversal, equally spaced grids with offsets on [0,1). Each block's count in any interval differs from expected cardinality times interval length by ≤2. Thus original prefix interval discrepancy is ≤C log(q+2) with absolute C. For a retained prefix of length k, let q be the original prefix through its last retained index (the k=0 case is trivial). Its retained count k differs from qN/Q by ≤C log(q+2); since N/Q>1/2 unless N=Q, q≤C'(k+1), increasing C' to handle the finitely many small q. For each interval [a,b)⊂[0,1), the retained count of b_i/N in it equals the original count of b_i/Q in [a N/Q,b N/Q), hence differs from (b−a)k by ≤2C log(q+2)=O(log(k+2)). The same bound holds for rotated angular intervals by splitting at the seam (at most two intervals). This proves the desired uniform prefix discrepancy.

Append the m extra nodes after the entire new regular polygon. Write D_M for the largest absolute angular-interval discrepancy of old prefix P. At a stage endpoint,
 D_{M+n}≤D_M+C log(N+2)+m.
Since D_M≤M, n≥s(M+1), and m/N≤1/s, D_{M+n}/(M+n)→0 with stage s. During the first k regular nodes of a new stage the normalized discrepancy is at most [D_M+C log(k+2)]/(M+k). Its supremum over k tends to zero as M→∞ because D_M/M→0 and sup_{k≥0} log(k+2)/(M+k)→0 (split k≤M and k>M). During the extra-node segment it is at most [D_M+C log(N+2)+m]/(M+N), also tending to zero. Therefore every prefix of the single infinite sequence is strongly equidistributed. The sequence has distinct nodes by construction and its stage endpoints have divergent interpolant magnitudes. This proves the nested companion.


## Scope and related work

Curtiss's 1961 symposium paper, p. 82, attributes the broader question to Wintner. Its reference 13 lists AFOSR TN 60-1424, a same-title antecedent whose text was not recovered. Fejér (1918) sufficiency is credited. The Kalmár converse and Boche disk-algebra interpolation criteria address different quantifiers, namely a fixed array for every analytic function; Boche's exact full texts were not accessible. See [references](refs.bib).

Research led by OpenAI Dot; a separate root mathematical review independently passed the proof and source scope. No formalization claim.
