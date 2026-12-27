# Lean verification of Erdős's Problem 10.5

[Soifer, Chapter 10, p. 122](https://doi.org/10.1007/978-0-387-74652-4_10) asks whether one threshold makes the least forcing number independent of the unit-area convex figure. The answer in [Soifer.lean](Soifer.lean) uses \(1/9\) and seven. The stronger theorem covers the **closed** interval \([1/9,1/9+10^{-10}]\).

## Replay

Lean 4.33.1, mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, Bash 4+ and Python 3.9+. From the repository root run

```sh
cd results/geometry/erdos-soifer-universal-heilbronn-seven/lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
./replay.sh
```

For a faster initial build, `lake exe cache get` can be run after `lake update` if the mathlib cache is accessible. The replay builds the imported mathlib modules (with `LEAN_NUM_THREADS` defaulting to four) and runs `lake env python3 verify.py`. It compiles **all** local modules to a fresh temporary directory on every run. It runs two Lean processes at a time by default. Use `SOIFER_JOBS=1 ./replay.sh` for lower peak memory. No external solver, generated binary or precomputed proof object is needed.

## Statements and proof map

- [Basic.lean](Basic.lean) uses `Pt = ℝ × ℝ`. The bracket `br a b c` is the signed determinant of \(b-a,c-a\). `Forces K α n` quantifies over all injective lists of length \(n\) in \(K\) and asks for an increasing triple with absolute bracket divided by two at most \(\alpha\). `Threshold` takes the least **positive** such \(n\). [Triangle.lean](Triangle.lean) gives barycentric coordinates and convex containment. [Plane.lean](Plane.lean) identifies determinant area with product Lebesgue measure and proves the affine scaling formula.
- [Chords](Chords.lean), [ChordWidth](ChordWidth.lean), [Inscription](Inscription.lean) and [Normalize](Normalize.lean) prove `Soifer.inscribe`, the affine-regular hexagon theorem. For a fixed direction take the lowest and highest parallel chords of length \(t\), and require a longest chord of length \(2t\) at the middle height. A closed-cover argument gives such a \(t\). Interpolation of chords proves uniqueness of \(t\) and of the two heights. As the direction reverses, the displacement of the middle chord from the midpoint of the outer ones changes sign. A second closed-cover argument and interpolation at the common heights give zero displacement. Retaining all admissible starts of a chord allows flat boundary segments.
- [Caps](Caps.lean) and [Wedges](Wedges.lean) prove the two area bounds and the estimate near equality in the paper. [Design.lean](Design.lean) checks the twenty triples for each of the two constructions. In [Six.lean](Six.lean), `Soifer.six` produces six points with all triangle areas strictly greater than \(\alpha\) for any \(\alpha\le1/9+10^{-10}\) in a compact convex body of area one.
- [Sweep](Sweep.lean) and [Seven](Seven.lean) prove `Soifer.seven`, the upper bound for **arbitrary** seven points in a unit-area body. The finite algebra underlying the contradiction is described below.
- [Soifer.lean](Soifer.lean) proves injectivity of the six-point witness for nonnegative thresholds and restricts it to each smaller cardinality. `Soifer.universal_seven` takes only the threshold bounds and a bounded convex subset of the real plane with volume one. Its conclusion is `Threshold (closure K) α 7`, since Definition 10.1 includes the boundary. The proof uses the null frontier theorem for convex sets to justify this closure and the existence of interior. `Soifer.problem_10_5` is the existential question with \(0<\alpha<1\), with no hypotheses.

## Why a finite certificate suffices for seven points

Suppose all 35 triangles exceed \(1/9\). Take a generic linear functional \(L(x,y)=x+ty\) and translate its unique minimizing point to the origin. Sort the other six points \(u_i\) by \(y_i/L(u_i)\). In units of \(1/9\) the oriented areas \(D_{ij}=(9/2)\det(u_i,u_j)\) satisfy

\[
 D_{ij}>1,\qquad |D_{ij}-D_{ik}+D_{jk}|>1,\qquad
 D_{ik}D_{jl}=D_{ij}D_{kl}+D_{il}D_{jk}
\]

for increasing indices. For any increasing path from 1 to 6 the sum of the successive \(D\)'s is at most nine. Indeed, each triangle fits in the difference of the corresponding sectors of \(K\) up to a line of measure zero. Subtracting sector areas telescopes. These are the fields of [Fan.Feasible](FanData.lean), all derived in Lean.

[Fan.impossible](FanBound.lean) branches on the signs of the 20 remaining brackets. A branch can close before all signs are known. For 240 such branches [FanCert0](FanCert0.lean) through [FanCert4](FanCert4.lean) give integer polynomial identities. They express zero as a sum of nonnegative multiples of products of known nonnegative expressions, including a strictly positive term, plus multiples of the determinant relations. The kernel checks the positivity proofs and the polynomial identities.

Of the remaining 15 patterns, 12 use two additional linear comparisons in [FanEar](FanEar.lean). The convex case in [FanConvex](FanConvex.lean) chooses the largest of 14 linear forms before the same certificate method. The last two cases use the three inequalities \(a/b+b/a\ge2\) for pairs of positive weights in [FanCenter](FanCenter.lean). Numerical optimization helped find the integer coefficients. The Lean files contain the exact certificates and prove every case, including exhaustiveness. There is no discretization of the plane.

## Axiom report

`Soifer.lean` prints all four reports. The replay fails on a missing report or an unexpected dependency.

```text
'Soifer.six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Soifer.seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'Soifer.universal_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'Soifer.problem_10_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checks cover the mathematics. They do not establish historical priority, optimality of the interval or prize eligibility.
