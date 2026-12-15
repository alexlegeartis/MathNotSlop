# The Primitive Jeśmanowicz Conjecture (1956)

**Problem.** The primitive form of [Jeśmanowicz's 1956 conjecture](https://geodesic.mathdoc.fr/articles/10.14708/wm.v1i2.2796/) asks whether $a^x+b^y=c^z$ has any positive integer solution other than $(2,2,2)$ when $a^2+b^2=c^2$ and $\gcd(a,b)=1$.

**Answer.** No. [Beal's theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L115-L121) and the [absolute spectral height inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L844-L866) reduce any counterexample to $c<128$. An exact calculation checks all 20 primitive triples in the resulting range. The conjecture with an arbitrary common multiplier is outside the scope of the proof.

**Status:** Proof via reduction. Not formalized in Lean.

The [8 December argument](https://github.com/alexlegeartis/MathNotSlop/blob/3f93c342526ec2e370d3e783ae35ce8bcbf1a6af/results/number-theory/abc-square-implies-primitive-jesmanowicz/solution.md) supplied the unconditional small-exponent exclusions but required a further explicit $abc$ conjecture for the full primitive statement. The present proof does not use that conjecture.

**Alexey Kravatskiy** · 15 December 2026

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact verifier](verify.js)

Run `node verify.js` to reproduce the rational inequalities and the 324,300 integer comparisons.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the spectral-height reduction, implemented the exact verifier, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot reviewer (Astra 6.3, Max reasoning) independently checked the spectral-height argument and reran the exact checks.
