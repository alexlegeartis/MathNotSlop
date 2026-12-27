# One occurrence and arbitrarily large permutation Möbius values

[Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

**Status:** Counterexample to [Burstein–Jelínek–Jelínková–Steingrímsson (2011), Question 29](https://doi.org/10.1016/j.jcta.2011.06.002), also [preprint Question 28, p. 19](https://arxiv.org/pdf/1102.1611v1#page=19).

Does the number of occurrences of the bottom pattern bound the absolute Möbius function of a permutation interval? No. For every m≥1, we give endpoints of lengths 24m and 32m, with one occurrence and Möbius value 2^m. A verified pinned interval of size 197 becomes an ordinary interval by replacing its pins with blocks that any occurrence must use. Skew sums then take Cartesian products of this interval.

The source's result for separable top permutations and Smith's bound for equal descent counts are credited. The result answers only the occurrence-bound question, not the nearby questions on principal intervals or topology.

- [Mathematical note](note.tex)
- [Exact finite verifier](verify.py): run `python3 verify.py` (standard library only)
- [References](refs.bib) · [SLOP citation](CITATION.bib)


**AI Usage.** OpenAI Dot found the exact integer seed, developed the product argument and drafted the note. **AI Reviewers.** An independent OpenAI reviewer checked source scope, the 197-pattern certificate and the amplification proof.

The independent review recomputed the pinned interval by exact Python enumeration.
