# A cyclic lift for simultaneous trivial-power domains

**Original question.** Mortad (2018 preprint; 2019 journal, Conjecture 1.1), asks whether the powers of a closed densely defined operator and its adjoint can both first acquire trivial domains at any prescribed positive index. The nonvacuous intended range is n≥2. The literal statement at n=1 is incompatible with dense definition on a nonzero Hilbert space.

**Proof via reduction.** Dehimi–Mortad, Theorem 2.2 (2018 preprint; 2020 journal), provide a closed densely defined seed S with D(S²)=D((S*)²)={0}. On H^n let T traverse an n-cycle with two edges labeled S and all others labeled I. Precisely, B₀=B₁=S, B_j=I otherwise, D(T)=⊕D(B_j), and (Tx)_{j+1 mod n}=B_j x_j. T is a unitary permutation after a closed densely defined block diagonal operator, hence closed and dense. T* traverses the cycle backward with the adjoint edge labels.

Every power has a direct sum of natural coordinate-path product domains, since there is just one path from each starting coordinate. Every path of length n visits both S labels and hence has product S²; every reverse path of length n similarly has product (S*)². Therefore both domain spaces are zero. A path of length n−1 omitting one S edge has product S, so a nonzero vector supported on that starting coordinate and in D(S) witnesses nontriviality. The reversed path uses densely defined S* and provides its witness.

The original paper's n=3,4,6, powers-of-two constructions and its previously known square case are fully credited. The new contribution is a one-line cyclic reduction of all remaining n to the square seed, not a new underlying domain counterexample.

**Sources.** [Original preprint](https://arxiv.org/abs/1811.09894); [journal text](https://acta.hu/download.phtml?id=3506); [square seed](https://arxiv.org/abs/1808.09523).

**AI Usage.** OpenAI Dot derived the cyclic block reduction and checked all product domains, then prepared this note.

**AI Reviewers.** A separate dispatcher independently checked the conjecture, seed and proof.
