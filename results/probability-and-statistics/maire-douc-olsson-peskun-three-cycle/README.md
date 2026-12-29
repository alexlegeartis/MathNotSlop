# A three-kernel counterexample to periodic Peskun ordering (2013)

**Author:** Alexey Kravatskiy  
**Date:** 29 December 2026  
**Research led by:** OpenAI Dot  
**Status:** Refutation of one original question, independently reviewed.

**Original question.** Maire, Douc and Olsson, [arXiv:1307.3719v2, p. 6, Remark 5](https://arxiv.org/pdf/1307.3719v2#page=6), first posed in December 2013 and repeated in the 2014 article [doi:10.1214/14-AOS1209](https://doi.org/10.1214/14-AOS1209): does phasewise covariance improvement for reversible kernels reduce asymptotic variance for more than two alternating kernels?

**Result.** No. In a three-state, three-phase periodic chain, an explicit strict Peskun improvement with strictly positive entries and positive semidefinite kernels increases asymptotic variance from $83/4$ to $1001/48$. A positive definite perturbation also works. A two-state counterexample with negative centered eigenvalues and the minimality observations are companions, not additional original questions.

**Related work.** Andrieu's earlier covariance representation and derivative obstruction (2015 preprint and 2016 paper), and Andrieu–Livingstone's 2019/2021 discussion of three or more kernels, are explicitly credited. The claim concerns the full-update estimator, not random-vs-systematic-scan comparison.

- [Mathematical proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)
- [PDF](note.pdf)

A separate OpenAI Dot instance independently reviewed the exact manuscript and verified the proof, original question, and scoped prior work. No Lean formalization is claimed.
