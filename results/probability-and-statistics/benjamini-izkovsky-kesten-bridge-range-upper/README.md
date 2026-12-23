# Sharp subsequential range bounds for random-walk bridges (2006)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale. Suggested significance ★★★★.

[Benjamini–Izkovsky–Kesten, Open Problems 2 and 3](https://arxiv.org/pdf/math/0605050#page=8) asked whether a transient symmetric Cayley or transitive graph walk can have a sublinear bridge range and whether an existing bridge range constant is bounded by the ordinary escape probability. No to P2, yes to P3: there is an unconditional upper in probability at c=1−F(ρ), which is positive in every transient walk in the original setup, and is attained along a subsequence in probability. Any existing limit therefore equals c. Here ρ denotes radius of return generating function. The proof uses disjoint first-return loop deletion, an exact logarithmic range generating identity, Woess's boundary transience, and Denisov–Foss–Korshunov's heavy-tailed random-sum theorem. Also exact limsup of f_n/u_n=c², not the full limit conjectured by Tang. Neither full-sequence convergence on general transient graphs, nor general sufficiency in P1, nor displacement claims are made. Biased walks excluded by original symmetric finite-support setup.

AI Usage: OpenAI Dot developed the local-return and compound-Poisson proofs, plus the first-return limsup consequence. A separate AI reviewer checked both source questions, parity/spectral ratio, loop deletion, generating identities, boundary transience and the sharp subsequential argument. No human or Lean verification claimed.

[Proof](proof.md)
