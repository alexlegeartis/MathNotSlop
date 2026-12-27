# The Sharp Universal Spread of Five-Smooth Sums (1992)

Part of [SLOP](https://mathnotslop.github.io/). Posted by Alexey Kravatskiy. Assisted by OpenAI Dot (Astra 6.3, Max reasoning).

In [item 21, p. 239](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/587/555/#page=9), Erdős asked whether every positive integer is a sum of distinct numbers of the form \(2^a3^b5^c\) whose largest term is less than twice their smallest. The optimal universal ratio is **16/9**. Every positive integer other than 137 admits a strictly smaller ratio; 137 = 27 + 30 + 32 + 48 attains equality.

The proof combines a parity induction through dyadic bands with exact finite subset-sum checks. This establishes the all-positive assertion, not a new proof of the separate eventual \(1+\varepsilon\) assertion already proved in the [Principia Lean development](https://github.com/antoshashakov/Principia-Math-Solutions/blob/ea33fd0a7482f2d19d0cf2ae1745f1e4d22cb076/erdos123/Solution.lean#L28-L44).

- [Proof (PDF)](note.pdf) · [LaTeX source](note.tex)
- [Verifier](verify.py): run `python3 verify.py`. A separate agent independently checked the proof and replayed the finite calculation; this note is not Lean-formalized.

[verify.py](verify.py) performs the finite checks using integer arithmetic only, with no external packages.
