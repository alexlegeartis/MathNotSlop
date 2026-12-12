# Lean verification: the Hilbert Eisenstein congruence criterion

The endpoint [hilbert_eisenstein_criterion](Endpoint.lean) checks the criterion for every admissible positive even weight: nonconstant normalized coefficients are all divisible by the prescribed power exactly when the tame norm order divides the weight and the weight valuation meets the residue cutoff. [Leopoldt.lean](Leopoldt.lean) checks existence above any prescribed lower weight threshold if and only if the residue is nonzero. [Weights.lean](Weights.lean) checks the least positive multiple before the lower weight restriction, and [Exception.lean](Exception.lean) checks the exceptional weight and the least weight once the exceptional residue valuation is zero.

## Published inputs

- [Goren, Eq. (15)](https://www.math.mcgill.ca/goren/PAPERSpublic/Hasse.pdf#page=13) and [Andreatta–Goren, Theorem 18.3](https://www.math.mcgill.ca/goren/PAPERSpublic/congruences07112003.pdf): the constant, first nonconstant coefficient, and integrality of the unnormalized principal-cusp expansion. Deleting the Euler factors at the primes above p multiplies its constant by a p-adic unit.
- [Deligne–Ribet, Theorem (0.4)](https://math.berkeley.edu/~ribet/Articles/deligne-ribet.pdf#page=3), in [Ritter–Weiss, §1](https://arxiv.org/pdf/0711.0589#page=2): the one- and two-weight constant-test integrality statements. The proof in Lean uses them to obtain both off-tame integrality and the actual two-weight congruence.
- The elementary torsion/pro-p description of the image of the cyclotomic character, standard lifting of the exponent on its principal units, and the p-adic logarithm valuation there. [Standard.lean](Standard.lean) combines the pointwise norm comparison with the specific sequence `(p-1)*p^j`; the eventual comparison and limit arithmetic are checked rather than supplied as a single congruence assumption.
- [Colmez's residue formula](https://webusers.imj-prg.fr/~pierre.colmez/residu.pdf#page=2) and the standard interpolation of the p-adic zeta function: the regularized special values along the same sequence tend to the residue times the logarithm of the wild generator. In the regulator interpretation the non-regulator factors are nonzero. For the quadratic example the valuation inputs are the quadratic regulator formula, the logarithm of the unit and the class number bound from the note, together with [Reinhart, Theorem 2.3](https://arxiv.org/abs/2410.21864v3) for the exceptional prime and divisibility. The Lean Pell replay below independently checks the numerical continued fraction and coordinate congruence used for the refinement.

The additive valuation is abstracted with codomain `WithTop ℤ`, so a vanishing residue is included in the theorem. No valuation cutoff or existence criterion is an input. The geometric and arithmetic families described above are not rebuilt in Mathlib.

## Replay

From this directory, at the pinned Lean and Mathlib revisions:

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

The theorem checks use only the ordinary Lean axioms. The supplementary `#eval` computes the continued-fraction period and both Pell coordinates modulo the squared exceptional prime. The verifier checks the printed tuple independently of the theorem dependency audit; the least-weight theorem takes the exact residue valuation as a premise.
