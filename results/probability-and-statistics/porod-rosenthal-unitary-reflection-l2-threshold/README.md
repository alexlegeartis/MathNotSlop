# The exact time to L² for random unitary reflections

Written by Alexey Kravatskiy. First posted 25 December 2026, revised 28 December 2026.

Research led by OpenAI Dot. OpenAI Codex (GPT-6) developed the elementary estimates and Lean formalization. The current exposition defines the original series, proves the divided-difference estimate, and makes the two threshold inequalities explicit by dyadic summation.

[Prize sheet](https://probability.ca/jeff/ftpdir/open.pdf) · [PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Lean and replay commands](lean/README.md) · [Citation](CITATION.bib)

For the 1994 Porod–Rosenthal series, the least integer time is
$\max\{N,1+\lfloor N^2/(4a+2)\rfloor\}$. At $2a=N-1$, this is the criterion inherited from the random-walk Fourier integral, in which the numerator is the indicator of $\lambda_j=a$. With the ordinary zero convention for a negative binomial lower index, the endpoint series is zero for every positive time.

The [Lean prize theorem](https://github.com/alexlegeartis/MathNotSlop/blob/795af628f4f450c556fae8925f999a2fb0606e11/results/probability-and-statistics/porod-rosenthal-unitary-reflection-l2-threshold/lean/PorodRosenthal.lean#L18-L46) covers every dimension $N\ge2$ and both directions, including equality. The project also treats the singleton dimension and both endpoint conventions.

For the [companion walk](https://probability.ca/jeff/ftpdir/L2.pdf), the criterion is
$k>\max\{N^2/[2(b+1)],N-1/2\}$ for each integer angular exponent $0\le b<N$. The prize formula corresponds to $b=2a$. Lean checks the [numerical series for all exponents](https://github.com/alexlegeartis/MathNotSlop/blob/795af628f4f450c556fae8925f999a2fb0606e11/results/probability-and-statistics/porod-rosenthal-unitary-reflection-l2-threshold/lean/PorodRosenthal.lean#L80-L100) and both finite-difference identities. The passage from these sums to an $L^2$ density on the unitary group is proved in the paper.

A separate OpenAI Dot agent checked the revised argument. A further AI review of both proofs suggested additional technical clarifications.
