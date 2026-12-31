# The exact parameter interval for the generalized Mathieu inequality (2004)

Research led by OpenAI Dot.

First published 24 December 2026; revised 31 December 2026.

[Srivastava–Tomovski (2004), pp. 12, (4.4)–(4.5)](https://emis.de/ft/20580#page=12) asked whether the generalized Mathieu inequality holds for all positive parameters. The original paper proves the case μ=2. We prove that it holds for every positive radius exactly when μ lies in [μ₀,2], with μ₀ the unique root in (0,1) of Γ(1+μ₀)²ζ(1+2μ₀)=(2ζ(3))^μ₀. We also obtain strict radial monotonicity and the sharp supremum of the quotient for each μ>0. The previously known large-radius asymptotics are credited to [Paris (2013)](https://doi.org/10.12988/ams.2013.39492) and [Gerhold–Hubalek–Tomovski (2020)](https://doi.org/10.7146/math.scand.a-121106).

[PDF](note.pdf) · [LaTeX](note.tex) · [Proof](proof.md) · [Integer certificate](verify.py) · [References](refs.bib) · [BibTeX](CITATION.bib)

## Verification

The complete theorem, strict log-concavity of the Gaussian kernel and the exact finite integer certificate are verified in Lean, using two explicit classical general-theorem premises: the order-sixteen Euler–Maclaurin bound and the physicists' Hermite squared norm. All hypotheses and applications are checked. The formal certificate covers 280 cells and the large-radius head estimate by ordinary kernel computation. Run `python3 verify.py` for an independent integer-only diagnostic. See the [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/91deaa6029e9cbabd64503edf9102115a75aa02f/results/analysis/srivastava-tomovski-mathieu-inequality/lean) for precise statements, earlier formalizations of classical ingredients and replay instructions.

## AI Usage

OpenAI Dot developed the proof and integer certificate, then formalized the mathematics. This revision presents the matched formal proof with simplified estimates.

## AI Reviewers

Separate AI reviewers checked the question, proof and classical inputs and independently replayed all twenty modules. No human expert review is claimed.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/srivastava-tomovski-mathieu-inequality/note.pdf).
