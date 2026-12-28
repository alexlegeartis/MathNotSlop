# Counting paths avoiding a prescribed path in Catalan hypercubes (2015)

An independent, more efficient recurrence for a previously addressed enumeration question. Filippo Disanto, Some Statistics on the Hypercubes of Catalan Permutations, Journal of Integer Sequences 18 (2015), Article 15.2.2, §5 p18, https://cs.uwaterloo.ca/journals/JIS/VOL18/Disanto/disanto5.pdf#page=18. Given an arbitrary increasing path p in Q_n, source asks how many paths in Q_n(σ), σ=132 or 123, share only its two endpoints. Source Proposition9 handles two special p, not arbitrary p. We give all p via exact integer arithmetic O(n³) and O(n³) storage, no enumeration of 2^n vertices or Catalan-many paths. This is a finite recurrence, not a closed product or optimal bit complexity.

Represent vertices by subsets of positions [n], and use the exact source Prop1 local edge rule: from filled set X, a step may fill any index less than min X (new leftmost 1), or fill the smallest remaining index greater than min X for 132, respectively the largest for 123. Let min empty=n+1. Define Iσ(U,V) number of directed paths from U⊆V. If U⊄V it is zero.

Universal prefix table P(z,d,k), for 0≤k≤z, 0≤d≤z, counts k-step prefixes in an unrestricted local instance with z unfilled selectable positions, d of them before the current minimum. All other positions are already filled; equivalently ignored fixed positions except their smallest. Pattern is either 132 or 123. P(z,d,0)=1 and for k≥1
P(z,d,k)= Σ_{r=0}^{d−1} P(z−1,r,k−1) + 1_{z>d}P(z−1,d,k−1),
where the second term is simply absent when z=d. Indeed there is exactly one new-leftmost choice leading to each r<d, and exactly one eligible suffix choice provided z>d, preserving d. This recurrence is independent of which suffix end is used. It is the same local generating-tree structure as source Remark2; new step is conditioning on both endpoints. Prefix sums in d compute the entire table for z≤n in O(n³), O(n³) storage. Empty instance P(0,0,0)=1.

Let M=V\U be the new positions, B=[n]\V the permanently unfilled positions, and μ=min U (n+1 if empty).

## 132 interval
If some b∈B,j∈M satisfy μ<b<j, then I132=0: when j is filled, μ is already filled and b remains empty, contradicting first-suffix-zero rule. Otherwise divide M into chunks C in the consecutive intervals cut by B (ignore fixed filled positions U within each). Every position of a higher chunk must be filled before any in a lower chunk: if i<b<j with i,j∈M and b∈B then i filled before j would block the latter by the same edge rule. Thus the chunks are processed from right to left, empty chunks immaterial.

For a chunk C, its internal legal moves depend only on its remaining positions and on the current minimum; permanent zeros outside the chunk cannot impose further restrictions. To see the only possible obstruction, if a move j is not a new record, a permanent zero b<j could block it only when the current minimum is <b. Any such b lies to the left of the chunk. A minimum below b must be in U (excluded by the initial zero criterion), or lie in an earlier, higher chunk (impossible), or in this chunk (also impossible). Still-unfilled selected positions in lower chunks likewise lie below current min unless it is in U; if U lies below such a lower chunk and j above the separating permanent zero b, the initial criterion already excludes the configuration. Positions in higher chunks are all filled, and unfilled positions in this chunk exactly determine the first eligible suffix choice. The current minimum at start of a chunk is either μ or in a higher chunk; hence the number of unfilled positions of C before it is d_C=|{j∈C:j<μ}|. So the count is
I132(U,V)=∏_C P(|C|,d_C,|C|).
This argument also covers B empty (single chunk), U empty, M empty. The zero criterion and all d_C can be computed by a scan.

## 123 interval
Let b=max B, or 0 if B empty, let L={j∈M:j<b} and H={j∈M:j>b}, ℓ=|L|,h=|H|, d=|{j∈H:j<μ}|. Each low move must be a new leftmost record, since b remains unfilled and lies to its right, blocking a non-record move. Therefore all low positions must be <μ, or the interval count is zero. When this holds, low positions must be filled in strict descending order (every new record below previous). High moves before the first low one are governed by the same unrestricted local rule on H, with d before its starting minimum. Indeed no permanent zero or unfilled low position can block a high suffix move, because all lie below every H position and the suffix rule chooses the largest remaining zero. High record eligibility is unchanged by the ignored positions. Thus if ℓ=0 the answer is P(h,d,h). If ℓ>0, condition on k high moves occurring before the first low. There are P(h,d,k) such prefixes. The first low position is the largest of L, legitimate because all L are below μ and H. Thereafter all high positions lie to its right and must be filled in descending order; all low positions must remain descending records. At every interleaving step the largest still-unfilled high or largest still-unfilled low is legal (if its respective list is nonempty), the former larger than all permanent and low zeros and the latter a new record. The two fixed orders can independently interleave in binom(h−k+ℓ−1,ℓ−1) ways. Thus
I123(U,V)=Σ_{k=0}^h P(h,d,k) binom(h−k+ℓ−1,ℓ−1).
Count is exact and disjoint by k; boundaries ℓ=0, h=0, B empty, U empty covered.

## Answer original arbitrary path
Write U_0=∅, U_1,...,U_n=[n] for p's vertices, any increasing Q_n path, not necessarily in a constrained hypercube. Define f_0=1 and for j≥1
f_j=Iσ(U_0,U_j)−Σ_{i=1}^{j−1} f_i Iσ(U_i,U_j).
Here f_j counts paths from the bottom to U_j avoiding every earlier interior vertex U_1,...,U_{j−1}. The subtracted classes are disjoint by their first hit U_i; the suffix is unrestricted thereafter and concatenation is exact because each step increases rank by one. Therefore f_n answers the source. There are O(n²) pairs, each interval requires O(n) scans and arithmetic with precomputed P and binomial coefficients (Pascal triangle O(n²)); triangular subtraction O(n²). Total O(n³) arithmetic and O(n³) integer storage, with no claim on faster bit complexity. Counts of paths are bounded by n!; intermediate products in subtraction also count subsets of full paths. In particular n=1 yields one path and n=0 if allowed trivial count one. This includes all original paths and both constrained graphs.

## Verification

Exact direct recursion over the source local edges versus formulas for every nested U⊆V, both patterns, n=0,...,7, all counts agree (sum 3^n intervals for each n). The diagnostic is not the proof. Source single-node ballot/Catalan formulas and the local state correspondence Prop1/Remark2 are explicitly credited, generic first-hit subtraction is classical. The contribution here is the arbitrary interval decomposition and the resulting lower arithmetic-operation bound rather than a new Catalan enumeration or a first resolution of the original question.

## Related Work

 Zixuan He, *Hypercube path counts and edge-deletion representations of permutation classes*, Zenodo (2026), DOI [10.5281/zenodo.24807766](https://doi.org/10.5281/zenodo.24807766), [registered abstract](https://api.datacite.org/dois/10.5281/zenodo.24807766), registered 4 December 2026. This is earlier than the original publication of this note on 26 December 2026. The registered abstract explicitly addresses the same arbitrary-path problem for both Catalan classes. It uses first-intersection subtraction and a different computation of paths through specified vertices, via colour-constrained avoidance, and reports total arithmetic bounds O(n⁶) for 132 and O(n⁸) for 123. Its first-hit recurrence counts complete paths; multiplying our first-hit prefix count by the unrestricted suffix count at that vertex gives its count. The interval decompositions above instead give O(n³) arithmetic operations and O(n³) integer storage. This is an independently developed improvement in the stated arithmetic bound, not a first resolution of Disanto’s problem. The comparison is based on the exact registered abstract; the full preprint was not retrievable at the time of correction. The mathematical proof above is unchanged. The separate §6.1 questions about edge-deletion representation are not claimed here.


## AI Usage

OpenAI Dot developed the interval decomposition and recurrence and drafted the proof.

## AI Reviewers

An independent OpenAI Dot reviewer checked the mathematical proof. A later independent literature review identified He's preceding answer, and a second reviewer confirmed the comparison of the registered arithmetic bounds.
