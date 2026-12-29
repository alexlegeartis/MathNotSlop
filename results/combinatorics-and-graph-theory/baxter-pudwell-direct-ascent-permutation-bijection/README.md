# A Direct Bijection for the Baxter–Pudwell Pattern Classes (2014)

## Original question

Andrew M. Baxter and Lara K. Pudwell, [*Ascent sequences avoiding pairs of patterns*, arXiv:1406.4100v1](https://arxiv.org/pdf/1406.4100v1#page=21), 2014, p. 21, following Proposition 12; [The Electronic Journal of Combinatorics 22(1) (2015), P1.58](https://doi.org/10.37236/4479), [p. 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p58/pdf#page=16). They proved that ascent sequences avoiding 021 and 102 and permutations avoiding 123 and 3241 are equinumerous, but asked for a direct combinatorial bijection.

## Result

An explicit reversible, length-preserving map for every length n. Encode a permutation by successive maximum-insertion slots (two ordinary slots and at most one extra slot). Its valid insertion words are binary or have one of four disjoint forms. In the nonbinary cases the runs determine the first two nonzero increments and the terminal zeros of the ascent sequence, and the remaining binary word supplies the remaining increments. The inverse reads these parameters and reconstructs the insertion history.

The known common count \(3\cdot2^{n-1}-\binom{n+1}{2}-1\) for \(n\ge1\) is not a new enumeration. This answers the single direct-bijection question, not Egge's distinct Fishburn enumerative conjecture.

## Source and context

- [Baxter–Pudwell (2014), arXiv:1406.4100v1](https://arxiv.org/abs/1406.4100v1) and [2015 journal article](https://doi.org/10.37236/4479): original question and generating-tree enumeration.
- [Egge (2022), arXiv:2208.01484v1](https://arxiv.org/pdf/2208.01484v1#page=37), p. 37: reiterates that the known proof does not give a bijection.
- [Baril–Khalil–Vajnovszki (2021), DOI 10.46298/dmtcs.6002](https://doi.org/10.46298/dmtcs.6002); [arXiv:1912.10447v3](https://arxiv.org/pdf/1912.10447v3#page=7), Corollary 1 and Proposition 11: the ascent-sequence normal form through equivalent Catalan words.
- [The Omega Institute, *Fishburn permutations avoiding 1243 and 2134* (2026)](https://the-omega-institute.github.io/trureturing-mdbook/Problems/egge-fishburn-conjecture-10-11.html): the [classical active-slot lemma at an archived revision](https://github.com/the-omega-institute/trureturing/blob/9450ba74f4e40aaf5505fa6ac25628eeface1ac9/D5/S3/Combinatorics/Fishburn/FishburnTenElevenClassicalSites.lean#L19) gives the same insertion-site criterion on the classical permutation side, for Egge's different counting problem.
- [Liu–Kitaev–Zhang (2026), DOI 10.46298/dmtcs.17977](https://doi.org/10.46298/dmtcs.17977), Theorem 3.4: equivalent ascent-sequence avoidance class and known count.

The original 2014 and 2015 statements and Egge's 2022 discussion were checked directly. The two structural ingredients are credited, and the four-case bijection is the contribution. No absolute novelty guarantee is made.

## Files

- [Mathematical proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage and Reviewers

OpenAI Dot developed the explicit bijection and its inverse. A separate OpenAI Dot researcher independently audited the source wording, the mathematical proof, and related work; the review identified the earlier credited structural ingredients.
