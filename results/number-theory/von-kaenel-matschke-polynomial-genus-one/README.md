# Polynomial bounds for integral points on genus-one curves (2016)

**Proof via reduction.** [Solution](solution.md) · [Paper](note.pdf) · [TeX](note.tex)

[Von Känel and Matschke (2016), §11.11.3](https://arxiv.org/pdf/1605.06079v1#page=151) ask whether the number of \(S\)-integral points on a fixed hyperbolic genus-one curve is polynomial in \(|S|\), with an exponent depending only on the Jacobian rank. The answer is yes via [OpenAI’s effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L211-L269). With \(s=|S|\), the result gives \(O(s)\) in rank one, \(O(s\log(s+2))\) in rank two and \(O(s^{r/2})\) in rank \(r\ge3\), for \(s\ge1\) and a fixed model. It includes genus-one torsors and is effective. It does not settle the questions about the optimal exponent, \(\log\max S\), or a polynomial bound uniform over varying curves.

Posted by Alexey Kravatskiy.

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**AI Usage.** OpenAI Dot (Astra 6.3, Max reasoning) developed the argument and drafted the note.

**AI Reviewers.** A separate OpenAI Dot pass checked the height and packing arguments. No Lean formalization is claimed.
