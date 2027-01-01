# The two sharp digamma thresholds in Matejíčka’s problem (2018)

Note 877. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

We prove that the sharp reverse-inequality cutoff in Matejíčka's digamma-mean problem equals the unique positive zero $c$ of $5\psi'(x)+3x\psi''(x)$. Alzer and Kwong (2023) established the root and the same sharp forward cutoff. Exact ratio comparisons and convexity give both interval signs without local Taylor expansion. The unique transition at each fixed ratio $q>1$ also follows from earlier results; we locate it in $(c/q,c)$.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, §3.5 Open Problem 2, p. 11](https://link.springer.com/content/pdf/10.1186/s13660-018-1936-z.pdf#page=11)
- [Alzer and Kwong (2023), earlier critical root and positive cutoff](https://doi.org/10.1007/s10476-023-0206-6)
- [Note 616, another proof of the same reverse cutoff](https://github.com/alexlegeartis/MathNotSlop/blob/f97b9521085daf2277cdb455b7ca9c3274bc6639/results/analysis/matejicka-digamma-comparison-thresholds/note.pdf)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/284274f600f7c00de1659f54a2834140a6632977/results/analysis-and-dynamical-systems/matejicka-sharp-digamma-logmean-thresholds/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/7ff3ceb9bd7623dfcf509f69f0f543a39c44d659/results/analysis-and-dynamical-systems/matejicka-sharp-digamma-logmean-thresholds/note.pdf)

The revised proof uses exact interval signs and elementary derivative comparisons rather than the old strict log-convexity and Taylor argument. Four established results enter explicitly; neither target sign is an assumed premise. Alzer and Kwong's monotonicity and positive sign, together with Matejíčka's previously known negative sign on the small scale, already imply the unique fixed-ratio crossing. Note 616 and this note concern one historical question.
