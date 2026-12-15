# Verification manifest

All paths below are relative to this package. Decisions use exact integer or rational arithmetic. Printed decimal approximations are diagnostics only. The spectral scripts certify numerical inequalities from the stated local inputs; they do not reprove the imported spectral theorem or the source's local-geometric lemmas.

| Scope | Files under `verify/` | Expected output |
|---|---|---|
| Source theorem for \(N=1\) | primitive.js | Height bounds; 20 primitive triples, 324,300 power comparisons, 20 standard solutions only |
| Exponent reduction, \(t=4,\ldots,8\) | classify.js | Exact candidate table in §2 |
| \(t\ge9\) | height-nine.js, replay-nine.js | All low orders and cutoffs pass; 3,978 pairs, 1,870,292 admissible powered choices, 2,296,829 exponent iterations, zero |
| \(t=7,8\) | height-seven-eight.js, replay-seven-eight.js | 10 initial/limiting checks; 20,695 pairs, 446,710 unitary choices, 457,048 exponent comparisons, zero |
| \(t=6,r=7,s=2\) | height-six-two.js, replay-six-two.js | 8 gain rows; 9,541 pairs, 12,924 exact unitary splits, zero |
| \(t=6,r=7,s=4\) | height-six-four.js, replay-six-four.js | 8 gain rows; 238,724 pairs, 6,952,496 unitary splits, zero |
| \(t=4,r=5,s=1,2\) | four.js | Catalan coefficients; 1,048,575 fourth-root checks; 781 and 460 scaled candidates, zero |
| \(t=4,r=5,s=3\) | none | Entire exclusion is by integer-part and sign inequalities |
| \(t=5,r=6,s=1\) | five-six-one.js | Runge positive-integer bound; 77,490,549 progression positions, 74,224,823 after parity and size, zero after exact congruences |
| \(t=5,r=6,s=2\) | five-six-two-inversion.js, five-six-two-odd.js | Inversion coefficients verified; even high-exponent leg excluded by the elementary inequality; odd high-exponent leg uses independent Runge and \(8,278,363+3\) pairs, one nonsquare candidate, zero |
| \(t=5,r=7,s=1,2\) | five-seven.js | Two Runge bounds; 44 and 1,654 final equalities tested, zero |
| \(t=6,r=7,s=1\) | six-one.js | Runge positivity and coefficient tail; 35,488 \((N,V)\) pairs, 545,976 exact comparisons, zero |
| \(t=6,r=7,s=3\) | six-three.js | Two Runge bounds and coprime constants; 706,010 and 1,163,968 comparisons in the two orientations, zero |

## Pinned external inputs

- [Le and Yang–Fu, as recorded in Fujita–Le, Lemma 2.6](https://doi.org/10.1017/S0004972720001148), with [the 2015 Yang–Fu paper](https://doi.org/10.1016/j.jnt.2015.04.009).
- [Beal Theorem 1.1 and order-three witness](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex), the mean height and master comparison (§§3–4), and the first-coefficient, Two Frequencies, tame and bad-prime chart formulas (§§4–6). The source’s default numerical profiles are not substituted for the retuned ones.
- [Spectral Theorems 2.1 and 3.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex).
- [Primitive Theorem 1](https://github.com/alexlegeartis/MathNotSlop/blob/c18789e0823c2aecd9818e4a75ceeb79e375c78b/results/number-theory/abc-square-implies-primitive-jesmanowicz/note.tex). The [December 8 note](https://github.com/alexlegeartis/MathNotSlop/blob/3f93c342526ec2e370d3e783ae35ce8bcbf1a6af/results/number-theory/abc-square-implies-primitive-jesmanowicz/solution.md) is used there only for its unconditional exclusions.
