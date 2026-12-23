# A faster longest 231-avoiding subsequence algorithm (2007)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

[PDF](note.pdf) · [Proof guide](proof.md) · [TeX](note.tex) · [References](refs.bib) · [BibTeX](CITATION.bib)

Michael Albert asked for a faster algorithm than the $O(n^5)$ dynamic program for finding a longest 231-avoiding subsequence of an arbitrary permutation. See [Problem 8 in the 2007 workshop list](https://citeseerx.ist.psu.edu/document?doi=d9facc66ae9cfee611bea779ac0c6996c40bb6a7&repid=rep1&type=pdf#page=3) and [Problem 5.1 in the 2010 printed chapter](https://doi.org/10.1017/CBO9780511902499.017).

A rectangular row-monotone min-plus product computes a whole upper-value layer of the established dynamic program at once. The result is a deterministic $O(n^{4.63})$ algorithm, including witness retrieval. A separate elementary implementation uses bit tables in $O(n^5/\log n)$ time. Neither exponent is asserted optimal.
