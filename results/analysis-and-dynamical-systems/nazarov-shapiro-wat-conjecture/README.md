# A direct proof of the Nazarov–Shapiro conjecture on weak asymptotic Toeplitzness (2005)

Note 440

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027

We give a direct proof of the absolute continuity of a fixed-point Herglotz measure associated with a holomorphic self-map of the disk that does not fix the origin. This yields an alternative proof of the Nazarov–Shapiro conjecture (2005), previously resolved in a December 2026 manuscript curated by Paata Ivanisvili. The argument transports any singular mass to a positive-length set of boundary points with angular derivative one, contradicting angular uniqueness.

[Original question (Nazarov and Shapiro, 2005, p. 8)](https://joelshapiro.org/Pubvit/Downloads/Toeplitzness/toeplitzness.pdf#page=8) · [Earlier WAT proof (curated by Paata Ivanisvili, 8 December 2026)](https://github.com/paatai/nazarov-problems/blob/eff047bec2605bbbd9c85c1452fc3e662382a3ea/paper/wat-conjecture/main.pdf) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/8d7f60d32fa031c8a5355f93cd8c6ca4c9c5580a/results/analysis-and-dynamical-systems/nazarov-shapiro-wat-conjecture/lean)

This is an alternative one-variable proof, not the first solution. Nazarov and Shapiro already proposed the image-measure absolute-continuity strategy. The earlier WAT manuscript proves the contact-set measure absolutely continuous for all nonrotations and gives the Clark-measure equivalence. Here the direct singular-mass exclusion for the Herglotz measure when $\varphi(0)\ne0$ uses phase transport and angular uniqueness. The earlier manuscript's [later December 23 revision, §8](https://github.com/paatai/nazarov-problems/blob/2a26eb29d8eb980a2ba3b270095bf02a676d09ed/paper/wat-conjecture/main.tex) cites the first version of this note for that direct argument and explicitly says it had not checked it. No strong, norm, or multivariable convergence claim.

The formalization verifies the exact original theorem and the nonzero-at-origin companion from fourteen explicitly named established input results. All 27 modules were independently successfully replayed in order, and the 16 author-replay axiom checks use only standard Lean axioms. Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence; this is not human peer review.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/d692182e271a978579c272686bd2a015f2ec64f0/results/analysis-and-dynamical-systems/nazarov-shapiro-wat-conjecture/note.pdf)
