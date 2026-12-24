# Three rank-interval conjectures of Readdy for the octahedron

[Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

**Status:** Proof of Conjectures 3.1 and 3.2; proof of Conjecture 3.3 in every dimension at least two, with the exact literal dimension-one exception. The author’s 1995 Conjecture 4.0.5 restates 3.1 and is not a fourth question.

[Readdy (1992), p. 120](https://fpsac-archive.github.io/FPSAC92/POSTERS/Readdy_proc.pdf#page=12) asked for the maximizing interval of ranks, the unimodality and maxima at each fixed interval length, and the strict unimodality of those maxima as length varies. The proof represents the absolute Möbius numbers as signed-permutation integrals. It gives all adjacent comparison signs, and the unique maximizing interval has endpoints floor((2n+5)/5) and floor((4n+1)/5), except for two singleton maximizers when n=2.

[Readdy (1995), pp. 379–380](https://doi.org/10.1016/0012-365X(94)00141-5) reports her proof for n≡0,2,4 mod 5 and reduction to two candidates in the other residues. This note does not claim that the inaccessible 1993 thesis lacks a full proof. It does not address arbitrary rank sets or the lower ideal problem.

- [Mathematical note](note.tex)
- [Exact finite smoke test](verify.py) (Python standard library; run `python3 verify.py`)
- [References](refs.bib) · [SLOP citation](CITATION.bib)

**AI Usage.** OpenAI Dot developed the integral proof and exact recurrence check. **AI Reviewers.** An independent OpenAI reviewer checked the three source statements, the proof and the recurrence through dimension 150.
