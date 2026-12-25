# Automatic continuity fails in Wiener variation (2011/2019)

Appell–Guanda–Merentes–Sánchez (2011), [§4 p.173 and Table7 p.179](https://www.dynamicpublishers.com/CAA/CAA2011/103-Appell.pdf#page=21), and Appell et al. (2019), [§3.4 p.58](https://publications.mfo.de/bitstream/handle/mfo/1403/OWP2019_04.pdf?isAllowed=y&sequence=1#page=60), ask whether acting autonomous composition on WBV_p implies norm continuity. The acting criterion is already known to be local Lipschitz continuity of the generator. We resolve this exact automatic-continuity question negatively, not the broader classification of all continuous generators.

## Theorem

For every real p>1 there is an increasing bi-Lipschitz homeomorphism h of R for which C_h(f)=h∘f acts on the Wiener p-variation space WBV_p[0,1] but is not continuous in its norm. More strongly, a **single** h with
y−x ≤ h(y)−h(x) ≤ 2(y−x) for y≥x
works simultaneously for every p>1. For each p, failure is already at a continuous 1/p-Hölder function f_p:[0,1]→R, along constant translates f_p+δ_{p,j}, with δ_{p,j}→0. In particular the input differences have zero p-variation and the output difference p-variation has a uniform positive lower bound along these translates (depending on p and the chosen spatial window).

Write V_p(f)=sup_{0=t₀<...<t_n=1} Σ |f(t_i)−f(t_{i−1})|^p. The norm is |f(0)|+V_p(f)^{1/p}. If h is 2-Lipschitz, then V_p(h∘f)≤2^p V_p(f), so h acts on the entire space and is bounded on bounded sets. The work is to exhibit discontinuity. 

### 1. Critical Hölder traversals with prescribed biased digit energy

Fix an integer b≥2. Consider all p with b^p≥b+2. (For every p>1, sufficiently large b satisfies this.) Set B=b^p. Choose the integer m_- of parity b immediately below or equal to B and m_+=m_-+2 immediately above, except that if B is an integer of the correct parity we may use the constant M_n=B. In the noninteger/parity-mismatch case, choose M_n among m_-,m_+ so that P_n=∏_{i=1}^n M_i stays at bounded multiplicative distance from B^n: put D_0=1, D_n=P_n/B^n; take M_n=m_- if D_{n−1}≥1 and M_n=m_+ otherwise. Direct induction gives
0<c_{b,p}:=m_-/B ≤ D_n ≤ m_+/B=:C_{b,p}<∞.
Here m_-≥b+2, since B≥b+2. Constant exact case D_n=1. Thus every M_n−b is an even integer ≥2.

Start f_0(t)=t on [0,1]. At step n, subdivide each time interval of level n−1 into M_n equal subintervals. Its two endpoint values are the endpoints of a spatial b-adic interval of length b^{-(n−1)}. For an ascending traversal, split that spatial cell into b equal subcells. Perform (M_n−b)/2 back-and-forth loops across its first (lowest) subcell, then traverse all b subcells monotonically from left to right. This makes exactly M_n steps of magnitude r_n=b^{-n}, ends at the original high endpoint and stays within the parent interval. For a descending traversal, reverse precisely the time order of that ascending walk on the same spatial interval. The result f_n is piecewise linear at the uniform time grid t_i=i/P_n, agrees with all preceding endpoint data, and stays within each parent spatial cell. Nested refinement produces a uniform limit w_p: the change at step n is at most r_{n−1}, a summable geometric series. The limit inherits all grid endpoint values and spatial confinement.

For t−s>0 choose n with P_{n+1}^{-1}<t−s≤P_n^{-1} (use n=0 for large spacings, P₀=1). The two times meet at most two level-n cells of the time grid except possibly an endpoint of a third, so spatial confinement and continuity at their common endpoint give
|w_p(t)−w_p(s)|≤2r_n≤2b C_{b,p}^{1/p}|t−s|^{1/p}.
Here P_{n+1}≤C_{b,p} b^{p(n+1)}. Thus w_p is 1/p-Hölder, and V_p(w_p) is finite. At the exact level-n time partition, the p-sum is P_n r_n^p=D_n≥c_{b,p}. This lower bound does not decay at fine scales.

More importantly, the multiplicity law of the spatial cells traversed at level n is a product law. In each parent traversal the number of steps using its first spatial subcell is M_n−b+1 and the number using each of the other b−1 subcells is one. Reversing time for descending traversals leaves these multiplicities unchanged. Therefore if I is the nth-level b-adic cell with digit word d₁,...,d_n, its number of traversals divided by P_n equals
ν_p(I)=∏_{k=1}^n π_k(d_k), where π_k(0)=(M_k−b+1)/M_k and π_k(d)=1/M_k for d≠0.
These define a Borel probability measure ν_p on [0,1] using the base-b digit coding. It has no atoms because each fixed p admits a finite upper bound on M_k, giving max_{k,d}π_k(d)<1; individual digit sequences and the two possible codings of division endpoints have probability zero. Interpret I as half-open cells, with the last endpoint added, or as closed cells (they carry no endpoint mass). The multiplicity identity holds exactly at all levels.

Uniformly over these p, π_k(0)≥3/(b+2)=:q_b>1/b. Let θ_b=(q_b+1/b)/2. There is a compact **Lebesgue null** set E_b⊂[0,1] such that ν_p(E_b)≥0.99 for every such p. Indeed choose N_b large so that Σ_{n≥N_b} exp(−2n(q_b−θ_b)^2)≤0.01. In the compact space of digit sequences, let F_b consist of all sequences whose proportion of zero digits is at least θ_b for every initial word of length n≥N_b. This is a closed intersection of clopen cylinder events and hence compact. Its continuous image under base-b coding is E_b. Hoeffding's inequality for the independent, possibly nonidentically distributed, zero-digit indicators gives digit-law mass at least 0.99, by the union bound. Under the uniform independent digits, the probability of the event is zero by the strong law, since θ_b>1/b. Equivalently, E_b can be covered at every n≥N_b by the b-adic intervals of length b^{-n} whose digit proportion is at least θ_b; the total Lebesgue length is exactly the corresponding finite uniform-digit probability, which tends to zero. This last argument avoids any ambiguity of two base-b expansions. Hence E_b is compact null and has the claimed uniform ν_p mass.

### 2. A Lipschitz generator which detects this singular energy

For this fixed b, abbreviate E=E_b, choose η=1/100, and start with U₀=(-1,2). Construct nested bounded open sets U_j containing E, strictly increasing integer levels n_j and positive ε_j as follows. Given U_{j−1}, choose
0<ε_j< min(1/j, dist(E,R\U_{j−1})/4).
By compact nullness of E, choose open U_j with E⊂U_j, closure U_j⊂U_{j−1}, |U_j|≤η ε_j and, for j≥2, also |U_j|≤η b^{-n_{j−1}}. One may take a finite union of small intervals with closure inside U_{j−1}; use compactness to pass to finite subcover of an arbitrarily small open neighborhood. Now choose n_j>n_{j−1} (n₀=0) large so that r_j=b^{-n_j}<min(ε_j, dist(E,R\U_j)/2). Let ℐ_j be all spatial b-adic closed cells of length r_j meeting E. Then I⊂U_j and I+δ⊂U_{j−1} for every I∈ℐ_j and 0≤δ≤ε_j, by the distance conditions. No p is used in this construction.

Put a_j=0 for even j and a_j=1 for odd j. Define the Borel g_b:R→{0,1} by g_b=a_j on U_j\U_{j+1} for j≥0, zero on the intersection of all U_j and outside U₀. (Only the annular values are used. The intersection is null.) Let H_b(x)=x+∫₀^x g_b(u)du, with the usual oriented integral on negative x. It is an increasing 1–2-bi-Lipschitz homeomorphism.

Fix any p in the present range, and write ν=ν_p. For I∈ℐ_j define S(I)=r_j^{-1}∫_I g_b, and S_δ(I)=r_j^{-1}∫_{I+δ} g_b. Since I⊂U_j, |S(I)−a_j|≤|U_{j+1}|/r_j≤η. Since I+δ⊂U_{j−1}, |S_δ(I)−a_{j−1}|≤|(I+δ)∩U_j|/r_j. Fubini gives, for every such I,
(1/ε_j)∫₀^{ε_j} |(I+δ)∩U_j|/r_j dδ
=(1/(ε_j r_j))∫_I ∫₀^{ε_j} 1_{U_j}(x+δ)dδ dx
≤|U_j|/ε_j≤η.
Weight by ν(I) and sum over ℐ_j; endpoint overlaps carry zero ν mass. Thus there is δ_{p,j}∈(0,ε_j) with
Σ_{I∈ℐ_j}ν(I) |(I+δ_{p,j})∩U_j|/r_j ≤2η.
Indeed the average is ≤η, so the set with value ≤2η has positive measure (if all values equal η the assertion is immediate). Let m_j=Σ_{I∈ℐ_j}ν(I)≥ν(E)≥0.99. As |a_j−a_{j−1}|=1, triangle inequality gives
Σ_{I∈ℐ_j}ν(I)|S_{δ_{p,j}}(I)−S(I)| ≥ (1−η)m_j−2η > 0.95.
Weighted Jensen (m_j≤1) then gives
Σ_{I∈ℐ_j}ν(I)|S_{δ_{p,j}}(I)−S(I)|^p ≥ 0.95^p.
This is the key uniform lower bound on slope differences for the singular digit energy. The translation δ may depend on p; the generator does not.

### 3. Norm discontinuity

At the level-n_j time grid of w_p, every increment is a traversal in one direction or the other of a spatial b-adic cell I=[x,x+r_j]. For D_j(t)=H_b(w_p(t)+δ_{p,j})−H_b(w_p(t)), the increment along an ascending traversal is
[H_b(x+r_j+δ)−H_b(x+δ)]−[H_b(x+r_j)−H_b(x)]
= r_j [S_δ(I)−S(I)],
since the linear x part cancels. Descending traversals negate this value, so absolute increments are the same. Therefore the exact grid p-sum, using the multiplicity identity and restricting to ℐ_j, is
V_p(D_j) ≥ P_{n_j}r_j^p Σ_{I∈ℐ_j}ν_p(I)|S_{δ_{p,j}}(I)−S(I)|^p
≥ c_{b,p} 0.95^p >0.
On the input side, w_p+δ_{p,j}−w_p is constant, and has norm |δ_{p,j}|≤ε_j→0. Both inputs and outputs are continuous and have finite Wiener p-variation, since w_p is 1/p-Hölder and H_b Lipschitz. Thus C_{H_b} is not norm continuous at w_p despite acting on all of WBV_p and boundedness on bounded sets. This proves the exact no answer for each p>1 (choose b large).

### 4. A single generator for all p>1

For every integer b≥2 perform §2 independently to obtain the fixed g_b. Take mutually disjoint open real windows W_b=(2^{-b},2^{-b+1}), and let A_b:(−1,2)→W_b be the increasing affine bijection
A_b(x)=2^{-b}+ℓ_b(x+1), ℓ_b=2^{-b}/3.
Define the single bounded Borel function G on R to equal g_b(A_b^{-1}(x)) for x∈W_b, and 0 otherwise. Put
h(x)=x+∫₀^x G(u)du.
Since 0≤G≤1, h is an increasing bi-Lipschitz homeomorphism of R with the specified constants. On W_b translated differences of h are exactly ℓ_b times translated differences of H_b: for u,v∈(−1,2),
h(A_b(v))−h(A_b(u))=ℓ_b[H_b(v)−H_b(u)].
Fix p>1, choose b with b^p≥b+2, and put f_p=A_b∘w_p. The inputs f_p and f_p+ℓ_b δ_{p,j} stay in W_b because w_p∈[0,1], δ<1; the latter converge to f_p in the same norm. Their output differences have p-variation at least ℓ_b^p c_{b,p}0.95^p, by the affine identity and §3. Thus this same h works for every p>1. 

No characterization of all h for which C_h is continuous is asserted. The result settles automatic continuity itself, completing the missing Wiener entry of the earlier table, with a robust all-p and single-generator strengthening. Ordinary BV and Riesz/AC positive cases are existing results credited above.



## Earlier work and verification

The ordinary Jordan BV positive theorem was proved by Morse (1937), and revisited by Bugajewski–Gulgowski–Kasprzak (2016, DOI10.1007/s10231-015-0526-7, Remark 5), Maćkowiak (2017, DOI10.1007/s00010-017-0491-x), Appell et al. (2019, Thm3.1.7), and Reinwand (2021). The AC case follows by restriction. The Riesz-p case reduces to Sobolev composition, as explained in the 2019 source Thm3.4.2. The established BV→WBV_p continuity is a different result; neither it nor prior uniform-continuity characterizations resolve the same-space Wiener automatic-continuity question. Targeted literature checks did not locate an exact earlier counterexample; the full 2021 expanded survey remained unavailable.

**AI Usage.** OpenAI Dot developed the proof, checked historical sources and related work, and drafted the note.

**AI Reviewers.** A separate OpenAI Dot review independently verified the original question, critical Hölder traversal bounds, multiplicity product law, common compact null set, translation averaging, weighted Jensen estimate and simultaneous generator rescaling. This is not a Lean formalization.
