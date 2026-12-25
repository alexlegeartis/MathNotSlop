# The endpoint rate in monotone best approximation

**Question.** Sun (1989), Section 3, p. 243, conjectures that even under a positive uniform lower secant slope, the endpoint rate E_n(f)=O(n⁻²) permits infinitely many nonmonotone unrestricted best uniform polynomial approximants. His Theorem 2.1 proves eventual monotonicity for little-oh instead. [Original paper](https://doi.org/10.1016/0021-9045(89)90038-5).

**Theorem.** There is f in C¹[-1,1] with 1 ≤ f′ ≤ 3, E_n(f)=O(n⁻²) for every degree n, and infinitely many degrees n_j with p_{n_j}(f)′(1)<−1 and E_{n_j}(f)>2/n_j².

**Proof.** Fix a smooth cutoff χ equal to one on [−1/2,1/2], supported in (−3/4,3/4), between zero and one. For a polynomial F with 3/2 ≤ F′ ≤ 5/2 and n≥max(2,deg F), set P=F−4T_n/n² and u=4χ(cos(2π(n+2)x)−T_n)/n², using the Chebyshev polynomial T_n. The error F+u−P is a convex combination of T_n and the cosine, times 4/n². It has at least n+2 alternating extrema on the central interval, so alternation makes P the unique best polynomial and E_n(F+u)=4/n². At x=1, P′(1)=F′(1)−4≤−3/2. Interior Chebyshev derivative bounds give ||u||≤8/n², ||u′||≤C/n, ||u'''||≤Cn. By continuity of the unique best approximation in its finite-dimensional range and of E_n, some radius δ>0 ensures the strict derivative and lower error assertions for every uniform perturbation within δ.

Start F_0=2x. Choose n_j>deg F_{j−1}, n_j≥2n_{j−1}, C/n_j≤2^(−j−2), and 9/n_j²<2^(−(j−i+2))δ_i for each i<j. Apply the construction and obtain u_j, δ_j. Approximate u_j in C³ by a polynomial U_j within min(n_j⁻²,2^(−j−2),δ_j/4), by approximating the third derivative and integrating with matching jets. Set F_j=F_{j−1}+U_j. The sum of derivative norms is at most 1/2, so the derivative bounds needed at every stage hold. Also ||U_j||≤9/n_j² and ||U_j'''||≤C′n_j.

The series f=2x+ΣU_j converges in C¹ with derivative in [3/2,5/2]. For each i, its uniform distance from F_{i−1}+u_i is at most δ_i/4+Σ_{j>i}9/n_j²<δ_i, proving the desired strict inequalities. For every m≥3, Jackson's estimate yields E_m(U_j)≤C″n_j/m³. Together with the trivial bound 9/n_j² and lacunarity, E_m(f)≤C″m⁻³Σ_{n_j≤m}n_j+9Σ_{n_j>m}n_j⁻²=O(m⁻²). QED.

**Scope and priority.** Classical alternation and Jackson are credited. Sun discusses earlier Roulier–Fletcher examples. The full text of Wu–Zhou (1992), DOI 10.1016/0021-9045(92)90143-C, was not accessible; later citations discuss constrained monotone approximation. Absolute historical priority is not asserted.

**AI Usage.** OpenAI Dot developed the cutoff–alternation construction and stability induction.

**AI Reviewers.** Separate OpenAI Dot review checked the primary question and proof. No human or formal verification is claimed.
