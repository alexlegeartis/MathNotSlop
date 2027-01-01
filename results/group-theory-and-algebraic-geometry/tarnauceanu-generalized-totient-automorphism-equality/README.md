# Noncyclic groups with generalized totient equal to automorphism order (2013)

Note 2334. For a finite perfect complete group H of exponent E and an integer m divisible by E, the count of elements of exponent order of C_m × H equals its automorphism order exactly when every prime dividing E has strictly higher valuation in m. Bray–Wilson's previously known family yields infinitely many such noncyclic groups C_(7920²t) × M11, t positive, answering [Tărnăuceanu's question (2013), p. 12](https://arxiv.org/pdf/1312.1428v1#page=12) and [Problem 5.1, p. 17](https://arxiv.org/pdf/1312.1428v1#page=17). The original discrete group example with m=exp(M11) already refuted the inequality, not the equality question.

- [PDF](note.pdf)
- [Matched proof](proof.md)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/group-theory-and-algebraic-geometry/tarnauceanu-generalized-totient-automorphism-equality/note.pdf)
- [Lean formalization (Grade B for full note) and reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/bedcb2409af227eda5e9c20930ce507799f0df8f/results/group-theory-and-algebraic-geometry/tarnauceanu-generalized-totient-automorphism-equality/lean)

First published 29 December 2026; revised 1 January 2027. The general criterion and conditional families are kernel-checked with no additional mathematical premise (A). The explicit M11 existence application has one established classical input, with earlier Lean sources of the [order and simplicity](https://github.com/KitaKen1/finite-simple-groups-lean/blob/7f09e33a9ceef6b59ce03e34cd4f0558c763e325/FiniteSimpleGroups/Sporadic/M11/Statement.lean), [order, nonabelian simplicity and centerlessness](https://github.com/AxiomMath/CFSG/blob/a41915e0ff87cecea74bdae2913db9b498a39c90/CFSG/Sporadic/Mathieu/M11.lean) and [automorphism group order](https://github.com/AxiomMath/CFSG/blob/a41915e0ff87cecea74bdae2913db9b498a39c90/CFSG/GH74/KGroups/M11.lean) credited. Earlier sources are not imported or replayed. Full note remains B, no new historical count.
