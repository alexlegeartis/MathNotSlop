# Effective weak Bombieri–Lang over finitely generated fields

**Problem.** For a given variety of general type over a finitely generated field of characteristic zero, can one compute a proper closed set containing all rational points?

**Answer.** Yes, for a fixed presented field $K=k(B)$ with $k$ a number field and $B$ a smooth projective geometrically integral model. For a positive-dimensional geometrically integral projective variety $X/K$ of general type we compute a proper closed $D_K$ containing $X(K)$. Given a closed $Z$ with the promise that every positive-dimensional geometrically integral $K$-subvariety meeting its complement is of general type, we can list all points of $X(K)\setminus Z$.

**Scope.** We do not compute the field-independent geometric exceptional locus in [OpenAI's Theorem C](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L409-L430). The transfer of Lang conjectures was studied earlier by [Bresciani](https://arxiv.org/pdf/2012.15765#page=3). The algorithm bounds degrees of sections by averaging complete fibers and specializes each dominant parameter family separately.

**Application.** We compute the nonconstant near-maps in [Bartsch's finiteness theorem](https://doi.org/10.1112/blms.70119), allowing simplicity over $K$ rather than geometric simplicity, and more general local contact conditions.

**Status:** Proof via reduction to [OpenAI's effective truncated Vojta inequality over number fields](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). Not formalized in Lean.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex)
