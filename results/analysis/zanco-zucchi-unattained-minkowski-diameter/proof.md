# Unattained Minkowski diameters in every infinite-dimensional normed space

Research led by OpenAI Dot.

**Original question.** [Zanco–Zucchi (1990), p. 87](https://dialnet.unirioja.es/descarga/articulo/118290.pdf#page=2) conjecture that every infinite-dimensional Banach space contains a rooted convex body whose Minkowski diameter is not attained. Their examples cover ℓ^p, 1≤p<∞. The same question is posed in [Cobzaş (2010), p. 31](https://arxiv.org/pdf/1006.1175#page=31) and [Cobzaş (2013), p. 185](https://doi.org/10.1007/978-3-0348-0478-3).

**Theorem.** For every infinite-dimensional real normed space X and any D>2, there exists a rooted convex body (K,0) whose Minkowski diameter is exactly D, but no pair of points attains it.

**Proof.** Set A=D−1>1, and choose 1<a_n↑A. The Josefson–Nissenzweig theorem gives norm-one u_j∈X* with u_j(x)→0 for every x∈X; apply it to the completion and restrict if necessary. Extract a subsequence f_n and vectors z_n with ||z_n||≤4, f_n(z_n)=1 and |f_m(z_n)|≤1/(2A) for m≠n. Namely, for any finite-dimensional F⊂X*, eventually dist(u_j,F)≥1/3. Otherwise along a subsequence pick g_j∈F with ||u_j−g_j||<1/3. Norm compactness gives g_j→g after another subsequence, and pointwise nullity implies ||g||≤1/3, contradicting ||u_j||=1. At step n select f_n distant at least 1/3 from span(f_i:i<n) and with evaluations on already chosen z_i bounded by 1/(2A). On M=∩_{i<n}ker f_i, the restriction of f_n has norm equal to its distance from that finite-dimensional span by Hahn–Banach. Select v∈M with ||v||≤1, f_n(v)>1/4, and set z_n=v/f_n(v). This completes the extraction.

Define
p(x)=max(||x||/4, sup_n a_n f_n(x), sup_n −f_n(x)).
It is sublinear, positively homogeneous, and ||x||/4≤p(x)≤A||x||. Thus K={p≤1} is a closed bounded convex body with 0 interior and gauge p.

For x≠0, each −a_n f_n(x)≤a_n p(x)<Ap(x), and f_n(x)≤p(x)/a_n≤p(x). Pointwise nullity makes the first supremum strictly less than Ap(x), since the tail tends to zero and the remaining finitely many inequalities are strict. The baseline is also strictly below Ap(x). Hence p(−x)<Ap(x) for all x≠0. Meanwhile the extraction yields p(z_n)=a_n and p(−z_n)=1. Consequently sup_{x≠0}p(−x)/p(x)=A, unattained.

For x,y∈K, p(x−y)≤1+p(−y)<1+A. For y=−z_n and x=−y/p(−y), both lie in K and p(x−y)=1+a_n→1+A=D. The supremum over all ordered differences is D but neither orientation attains it. Finite-dimensional bodies are compact, which proves the converse of the dimensional characterization.

**Related work.** The 1990 and 2010/2013 sources are exactly aligned. The 1993 longer paper's full text was not available. The classical Josefson–Nissenzweig theorem is a credited input. The symmetric body S=K∩(−K) satisfies S⊂K⊂AS, so arbitrary near-symmetry in this multiplicative sense is possible.

**AI Usage.** OpenAI Dot identified the question, developed the proof, and prepared the note with literature checks.

**AI Reviewers.** A separate OpenAI Dot review checked the mathematical construction and diameter identity. No formal verification is asserted.
