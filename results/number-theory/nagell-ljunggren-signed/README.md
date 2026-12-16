# The signed Nagell–Ljunggren equation (2002)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Original question.** [Bugeaud–Mignotte (2002), §11, p. 164](https://www.e-periodica.ch/view/ens-001/2002/48/426) conjecture uniqueness of the negative-base solution; [Bennett–Levin (2015), equation (1)](https://personal.math.ubc.ca/~bennett/BeLe-Mona-2015.pdf#page=2) state the unified signed problem.

**Result: Proof via reduction.** The integer solutions of $(x^n-1)/(x-1)=y^q$ with $|x|,|y|>1$, $n>2$, and $q\ge2$ are $(3,\pm11,5,2)$, $(7,\pm20,4,2)$, $(18,7,3,3)$, and $(-19,7,3,3)$, in the order $(x,y,n,q)$. The [December 14 OpenAI preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf) supplies the positive-base classification and the signed spectral inequality. This note derives a signed cutoff and handles all remaining negative-base cases. The signed proof is not formalized in Lean.

[Proof (PDF)](note.pdf) · [Markdown proof](solution.md) · [LaTeX source](note.tex)

## Exact verification

Run the following in this directory (Python standard library and Node.js only, with Python assertions enabled).

```sh
python3 verify-spectral.py
python3 verify-off-diagonal.py
node verify-diagonal.js diagonal-certificate.json
```

The Python checks certify the numerical inequalities and all 12 off-diagonal search rows. The Node.js check verifies the 54 diagonal phase rows and the final modular exclusions. See the [proof appendix](solution.md#appendix-exact-replay) for the completeness arguments.
