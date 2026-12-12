# Lean verification: dynamical Lang implies elliptic Lang

[The Lean endpoint](Endpoint.lean), `DynamicalLang.dynamical_lang_full`, gives one positive constant for a family over number fields of degree at most (D). It bounds the Néron–Tate height of every non-torsion point below by that constant times the maximum of 1, the absolute height of the (j)-invariant, and the unnormalized log norm of the minimal discriminant. It applies the dynamical Lang hypothesis only after proving that the relevant orbit is infinite.

## Inputs from the literature

- [Benedetto–Ingram–Jones–Manes–Silverman–Tucker, Conjecture 16.3](https://arxiv.org/abs/1806.04980), in degree four and dimension one, is the conditional hypothesis. The other inputs are standard facts, not further conjectures.
- [Silverman, *The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6): the short Weierstrass and twist classifications (Chapter III), doubling and the two-point fibers of the (x)-quotient, the normalization and positivity of Néron–Tate heights (Chapter VIII), and local minimal Weierstrass models (Chapter VII). The classification supplies which of the three coordinate formulas in `TwistCoordinates` holds. The replay constructs the replacement coefficients; it does not assume the bounded-model conclusion.
- [DeMarco, Wang and Ye, *Torsion points and the Lattès family*](https://people.math.harvard.edu/~demarco/Lattes.pdf), §1: the Legendre branch configuration of the doubling map. Together with the ordinary functorial projective height formula, this supplies `proj`, the linear comparison with (h(j)). The replay checks the algebraic generic representative and the Legendre (j) formula.
- [Silverman, *The Arithmetic of Dynamical Systems*](https://doi.org/10.1007/978-0-387-69904-2): the one-step height–degree estimate with coefficient-height dependence for a morphism of projective space, and the canonical height limit (§§3.2 and 3.4). We use the fixed-degree estimate in the coordinates prescribed in the note, with constants taken uniformly. Absolute-height invariance under field extension and Northcott's theorem are used for numbers of bounded degree in a common algebraic closure.

[PointPacket](Endpoint.lean) lists the exact coordinate, one-step height, and local valuation inputs. For each of the three possible twists, Lean computes the representative over the base field, proves the coefficient bound, and derives the minimal discriminant bound by local scaling and summation. It then uses Northcott to remove the additive constant. The kernel checks the reduction, not proofs of the cited height and geometry results.

## Replay

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

Lean 4.33.1 with the Mathlib revision in `lakefile.toml`. All 14 modules are rebuilt from source. The endpoint depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
