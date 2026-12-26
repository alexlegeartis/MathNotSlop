# An uncountable family of congruent open disks with no uncountable plane split

## Exact original
János Pach and Gábor Tardos, *Separating convex sets by straight lines*, Discrete Mathematics 241 (2001), 427–433, DOI 10.1016/S0012-365X(01)00128-5. Last question, §4.3, printed p.433; author's full paper https://cims.nyu.edu/~pach/publications/tverberg.pdf#page=7 (also https://www.renyi.hu/~tardos/janosseparate.pdf#page=7); publisher-version text indexed https://www.academia.edu/47354468/Separating_convex_sets_by_straight_lines. It asks for every uncountable family of “pairwise disjoint bounded convex sets in 3-space” whether a plane can separate two uncountable subfamilies. The source explicitly uses bounded, not compact or closed; earlier compact problems and Theorem 2 for arbitrary planar convex sets distinguish these notions. This is one original 2001 question, not the adjacent finite/unit-segment Proposition 4.2.

## Theorem
There exists a continuum of pairwise disjoint congruent, relatively open, two-dimensional Euclidean disks in a common ball in R^3 such that any plane which has at least one disk wholly in each of its two halfspaces has at most two disks wholly in either side in total. This holds even if “wholly in one side” means a *closed* halfspace, provided each separated disk is assigned to its respective opposite halfspace. In particular Pach–Tardos's final question is false.

## Exact construction and proof
For t in [0,1] put
n_t=(1,t,t²), m_t=(0,1,2t), v_t=n_t×m_t=(t²,−2t,1), and P_t=n_t^⊥.
Define
w_t=m_t−(m_t·n_t)n_t/||n_t||²,
e_t=w_t/||w_t||.
Since n_t has first coordinate 1 and m_t has first coordinate 0 and second 1, they are linearly independent; so w_t≠0 and e_t is a well-defined unit vector in P_t, perpendicular to v_t. Let
D_t={e_t+z : z∈P_t, ||z||<1}.
Each D_t is an open unit disk relative to its plane, a nonempty bounded convex set, contained in the open radius-2 ball. Its closure contains 0 as a tangent point (take z=−e_t), but 0 is not in D_t. Moreover m_t·x=||w_t|| e_t·x>0 for x∈D_t, by e_t·(e_t+z)>1−||z||>0.

If s≠t, P_s∩P_t is the line spanned by n_s×n_t=(t−s)(st,−(s+t),1). Direct dot products with m_s and m_t are respectively −(t−s)² and +(t−s)². Every nonzero vector on the line therefore has opposite signs in the two linear forms. Since membership in D_s requires m_s·x>0 and membership in D_t requires m_t·x>0, the disks are disjoint, including at the excluded origin. Distinct indices thus yield continuum many congruent bounded convex disks.

Now let H={x:u·x=c}, u≠0, be any plane with a disk wholly on each of its opposite sides (open or closed). All disk closures contain 0, so u·x≤c on one disk implies 0≤c and u·x≥c on the other implies 0≥c. Thus c=0. Fix t such that D_t lies in either closed halfspace through 0. Write a_t=proj_{P_t}u. By the definition of the open unit disk,
inf_{x∈D_t}u·x=a_t·e_t−||a_t||,
sup_{x∈D_t}u·x=a_t·e_t+||a_t||.
Whichever halfspace contains D_t, we have |a_t·e_t|≥||a_t||. Since e_t is a unit vector, equality follows from Cauchy–Schwarz, and a_t is a scalar multiple of e_t (also when a_t=0). Since v_t∈P_t and v_t⊥e_t, this gives u·v_t=0. In coordinates, u_1 t²−2u_2 t+u_3=0. It is a nonzero polynomial of degree at most two, because u≠0, and hence at most two indices in [0,1] satisfy it. There are at most two *distinct* disks total which can be wholly on either side of H. This completes the refutation for the literal original class, with a much stronger obstruction.

An equivalent even more elementary family is given by the open halfdisks K_t={x∈P_t:m_t·x>0,||x||<1}. Pairwise disjointness is identical. Their closures contain 0 and the antipodal unit vectors ±v_t/||v_t||, so any containing halfspace through 0 directly forces u·v_t=0. The full-disk construction above shows congruence and avoids relying on flat diameter boundary segments.

## Compact variant (companion, no new historical count)
For any uncountable family of pairwise disjoint nonempty compact convex subsets of R^d there *is* an affine hyperplane with uncountably many members in each open side. Proof: Let {H_j} be the countable set of nontrivial affine hyperplanes with rational coefficients. Any two disjoint compact convex sets are strictly separated by a rational hyperplane: use strong separation, positive compact separation margin, and small rational perturbation of both normal and offset, which preserves the margin on the two bounded sets. If no H_j has uncountably many family members in each open side, for each H_j choose a side whose family members are countable, and remove all of those. Their union is countable. The remaining uncountable family contains two distinct members A,B, strictly separated by some H_j. At least one of A,B lies on the selected removed side, contradiction.

This explains exactly why nonclosedness matters: our disks are relatively open and their common tangent point is excluded. It also makes clear why one must not silently replace the source's bounded convex sets by convex bodies (with interior/closedness). A family of pairwise disjoint full-dimensional sets with nonempty interior is necessarily countable by assigning distinct rational interior points. The historical Theorem 2 already resolves all planar convex sets in the affirmative. In d≥3, embedding the construction in an R^3 linear subspace also refutes the open-halfspace formulation, but no closed-halfspace extension is asserted if a hyperplane contains the whole subspace.


## Source and verification
The exact closing question appears on printed p.433, §4.3 of [Pach–Tardos (2001)](https://cims.nyu.edu/~pach/publications/tverberg.pdf#page=7). Their Theorem 2 proves the planar analog; their countably infinite segment example refers to distinct finite-separation constraints. No earlier exact closure was located in the focused priority search. Independent OpenAI Dot root mathematical review passed both proofs. A separate research agent audited source and priority. No human or Lean verification claimed.

