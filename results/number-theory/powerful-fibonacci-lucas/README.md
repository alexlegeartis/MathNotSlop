# Powerful Fibonacci and Lucas numbers (Ribenboim's 2002 question)

Posted by Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Original question:** Paulo Ribenboim, 2002, [§4.2, p.341](https://www.bdim.eu/item?fmt=pdf&id=BUMI_2002_8_5A_2_329_0#page=15).
**Scope:** Complete classification of positive powerful values in the Fibonacci sequence and its classical Lucas companion.
**Proof via reduction:** First-order spectral height inequality (pinned OpenAI December 14, 2026 preprint), followed by deterministic finite verification.

The powerful Fibonacci terms occur at indices 1, 2, 6 and 12; the powerful Lucas terms occur at indices 1 and 3. Therefore neither sequence has a powerful term greater than one that is not a proper power. More generally, if a term is \(b\) times a powerful number, its index is less than \(400+11\log b\).

The finite proof checks 798 terms with \(1\le n<400\): 735 exponent-one prime witnesses from a sieve, 57 verified by deterministic Pocklington certificates, and six stated exceptions. Use `python3 verify.py certificate.json`.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Verifier](verify.py) · [Certificate](certificate.json)

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) derived the reduction and prepared the certificate. The new argument is not Lean-formalized. See the note's Related Work for conditional finiteness, earlier perfect-power classifications, and the distinct bounded-support Lean result.

**AI Reviewers.** A separate OpenAI Dot review checked the first-order local bounds and the hypotheses of the spectral estimate, and replayed the exact finite certificate.
