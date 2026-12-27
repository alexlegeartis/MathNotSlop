# Perfect powers among crossed powers (Luca, 1997)

Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Original question.** Florian Luca, *Perfect Powers in Smarandache Type Expressions*, [Conjecture 2, p. 63](https://fs.unm.edu/SNBook8.pdf#page=64), 1997.

**Result.** For coprime integers $x,y\ge2$ and integers $n\ge2$, $z>0$, the equation $x^y\pm y^x=z^n$ has exactly the family $3^2-2^3=1^n$, with the minus sign in that order. The proof uses classical special cases, OpenAI's Beal theorem at a pinned revision, and Hotta's analytic height estimate (12.5) in Hexagon 2612.02415v1. Hotta's stronger claimed Fermat–Catalan classification also implies Luca's result; this is an alternative proof using a weaker intermediate estimate.

**Status.** Proof via reduction to the cited results; the applied Hotta inequality is from a December 2026 preprint. Not formalized in Lean.

[Proof](solution.md) · [LaTeX](note.tex) · [Exact finite check](verify.py)

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) developed the reduction and ran an exact finite replay.

**AI Reviewers.** Separate OpenAI Dot reviews checked the source statement, quadratic descent, and exact applicability of the main cited results.

## Reproduction

Run `python3 verify.py`. This standalone exact integer check retains the loops and integer square-root test formerly displayed in the proof, and additionally checks the full coverage: 465 odd pairs, 383 coprime pairs, no squares. A second independent replay used BigInt binary integer roots.