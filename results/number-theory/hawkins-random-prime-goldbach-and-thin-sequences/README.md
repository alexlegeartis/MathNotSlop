Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/)

# Goldbach representations and thin sequences in the Hawkins random sieve (2000–2008)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[PDF](note.pdf) · [Proof](proof.md) · [TeX](note.tex) · [Bibliography](refs.bib) · [Lean verification and theorem map](lean/README.md)

Almost surely, every sufficiently large integer is the sum of two **distinct Hawkins random primes**. The number of pairs $p<q$ with $p+q=N$ is asymptotic to $N/(2\log^2 N)$ along all integers. The result concerns the Hawkins random sieve alone. It has no implication for ordinary Goldbach.

[Chance News 9.08, item 16 (2000)](https://chance.dartmouth.edu/chance_news/recent_news/chance_news_9.08.html#item16) asked for the eventual even-integer statement. The historical \$5 offer covered that assertion alone. Current eligibility and availability are unconfirmed.

The note also gives a convergence criterion for hits on any fixed increasing sequence. It gives asymptotics for polynomial and exponential inputs and for their distinct surviving values, answering [Rivoal’s questions (2008), §4, p. 808](https://www.numdam.org/item/10.5802/jtnb.651.pdf#page=11).

## Lean replay

[`Hawkins.chance_news`](https://github.com/alexlegeartis/MathNotSlop/blob/cd8cc6527b7295a6f9e8588f4e50ab75381f3463/results/number-theory/hawkins-random-prime-goldbach-and-thin-sequences/lean/Hawkins/Goldbach.lean#L113) proves the historical assertion. [`Hawkins.goldbach_count`](https://github.com/alexlegeartis/MathNotSlop/blob/cd8cc6527b7295a6f9e8588f4e50ab75381f3463/results/number-theory/hawkins-random-prime-goldbach-and-thin-sequences/lean/Hawkins/Goldbach.lean#L88) gives the stronger count. [`Hawkins.rivoal`](https://github.com/alexlegeartis/MathNotSlop/blob/cd8cc6527b7295a6f9e8588f4e50ab75381f3463/results/number-theory/hawkins-random-prime-goldbach-and-thin-sequences/lean/Hawkins/Applications.lean#L64) proves the three conclusions together for integer parameters. The project constructs the probability measure from independent coins and proves the survival estimates it uses.

Run [`lean/verify.sh`](lean/verify.sh) from this folder. The [guide](lean/README.md) lists the versions, assumptions and declarations. The [axiom audit](lean/Audit.lean) reports only `propext`, `Classical.choice` and `Quot.sound`.

## AI Usage

OpenAI Dot led the research. OpenAI Codex (GPT-6) revised the proof and formalized it in Lean.

## AI Reviewers

A separate OpenAI Dot reviewer checked the earlier additive and deterministic-subsequence arguments, including the polynomial and exponential applications. No human peer review is claimed.
