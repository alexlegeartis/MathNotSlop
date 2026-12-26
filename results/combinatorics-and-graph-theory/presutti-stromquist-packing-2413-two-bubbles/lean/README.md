# Presutti–Stromquist on packing 2413 in Lean 4

[Alexey Kravatskiy’s note](../note.pdf) concerns the largest fraction of
four-element subsets of indices inducing 2413, in the limit of large
permutations. [Presutti and Stromquist, 2010, §10, printed pp. 315–316](https://ndl.ethernet.edu.et/server/api/core/bitstreams/a49fe666-c981-440f-b0d3-0b73b40574c6/content#page=323)
proposed a particular recursive measure. Their [Conjecture 10.1](https://doi.org/10.1017/CBO9780511902499.015)
reads

> The measure $\mu_2$ is optimal for 2413 and the packing density of 2413
> is $\delta(2413)=0.10473602526603545023\ldots$.

[PS.lean](PS.lean) proves `PS.refutation : ¬ PS.Conjecture10_1`.
Both parts are refuted separately. The exact packing density remains open
in this work.

* `PS.packing_limit` proves convergence of the maxima over permutations of
  `Fin n`, with denominator $\binom n4$.
* `PS.twoRates_nonempty` and `PS.supremum_lt` give a strict gap between the
  supremum of the §10 family and that limit. The parameters satisfy the
  contact and integral equations in the source. No optimizer, parameter
  rounding or reported decimal is used to identify the family.
* `PS.separation` proves the existence of **one rational three-band
  staircase** beating every member by a uniform positive margin. Its
  rate is the rational expression `Round.price` in its finite counts and
  cuts. Compactness and rational approximation make this an existence
  proof. It does not extract numerical cuts for the uniform comparison.
* `PS.not_printed` rules out the entire twenty-place decimal intervals
  from p. 316 and the introduction.

## Explicit examples

The [rational example in the note](../proof.md) has **two** recursion
bands. [Rational.lean](PS/Rational.lean) checks the integral, background,
box coefficient and exact rate

$$
p_2=\frac{26064486718249016873853}{248858630114570000000000}
  > \frac{1047361}{10^7}.
$$

A second, explicit example uses **three** bands. In the coordinate
$x=2t$, keep the first cut $297/1000$ and the same quadratic tail $q$.
Move the point of contact from $149/500$ to $c=29800001/10^8$ and end
the rising band at $297/1000+q(c)$. The exact fraction is
[`PS.Rational.witnessRate`](PS/Rational.lean).
`witness_eval` and `witness_checked` prove its value, admissibility and
strict improvement over $p_2$. These explicit examples settle the printed
numbers. The uniform comparison above uses a separate argument.

## Replay

From this directory with Git and Elan installed, use

```sh
lake exe cache get $(awk '/^import Mathlib/ { print $2 }' PS/*.lean | sort -u)
lake build
lake env lean PS.lean
```

The first command obtains precompiled dependencies on a new installation.
A populated cache for the pinned versions suffices. The last command
rechecks the public declarations and prints their axioms. Lean 4.29.0
and [mathlib commit 8a178386](https://github.com/leanprover-community/mathlib4/commit/8a178386ffc0f5fef0b77738bb5449d50efeea95)
are pinned in [lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json).

The only axiom dependencies are `propext`, `Classical.choice` and
`Quot.sound`. There are no external mathematical hypotheses. The
formalization uses the ordered-sample description of the construction,
via the refining finite sums of §7 and repeated substitution in the
specified boxes. It proves convergence and computes their rate from
strict coordinate comparisons. It does not construct a separate Borel
measure on the square or formalize the general theorem about all measures
in §4. The [crosswalk](CROSSWALK.md) explains the representation, the
two limits and the connection to finite permutations.

Lean formalization and the uniform comparison by OpenAI Codex.
