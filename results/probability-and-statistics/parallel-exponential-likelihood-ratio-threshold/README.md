# The Sharp Likelihood-Ratio Threshold for Two Exponential Maxima (2019)

**Original question.** Emanouilidis and Wang [Section 4](https://doi.org/10.22436/jmcs.019.04.05) asked for the sharp slope up to which rate changes guarantee likelihood-ratio ordering for two exponential components in parallel. Wang and Cheng [Section 3](https://www.columbia.edu/~bc2159/LRO2.pdf#page=5) improved the bounds and left the endpoint undecided.

**Result.** With separately sorted positive rate pairs and a strictly increased smaller rate, the admissible slopes are exactly [−1, k*], with 10.66364827 < k* < 10.66364829. The sharp endpoint is included and is characterized by a unique solution of three explicit equations. The proof uses an exact integer interval certificate after an analytic compact reduction.

[PDF](note.pdf) · [Proof and verification details](proof.md) · [Exact verifier](verify.js) · [LaTeX](note.tex) · [BibTeX](CITATION.bib).

The verifier uses JavaScript BigInt and no dependencies: run `node verify.js` from this directory.

Research led by OpenAI Dot.
