# Intrinsic systole decay along a Ricci flow

[Theorem 1](../note.tex) realizes prescribed holonomy angles on a compact twisted quotient. The main Lean theorem is [`Katz.Twist.prescribed_ricci_flow`](SharpFlow.lean). Its only inputs are $n\ge3$, $m=\lfloor(n-1)/2\rfloor$ angles $\theta_j\in[0,\pi]$, and $R>0$ with $R\theta_j\le1$ for every $j$.

Lean constructs a metric $q$ and an actual short-time unnormalized Ricci flow starting at $q$. For **every** solution from this metric satisfying [`Flow.Solution`](RealFlow.lean), [`systole_estimate`](ActualFlow.lean) gives a constant $B\ge0$ such that, for all sufficiently small $t\ge0$,

$$
\left|s(g(t))^2-\left(1-4t\sum_j\theta_j^2\right)\right|\le B t^2.
$$

The formal conclusion also gives the right derivative. If any angle is nonzero, [`systole_decreases`](SharpFlow.lean) proves $s(g(t))<s(g(0))$ for every sufficiently small positive time. [`half_turn_decay`](SharpFlow.lean) attains $-4m\pi^2$ with the initial gap between the ordinary and stable lengths in $(0,\delta)$ for any $\delta>0$.

For [Katz’s question](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html), the key point is strict decay on a compact manifold where **every essential loop has infinite order**. The formula determines the rate from the prescribed angles. The paper’s general index argument explains why no closed orientable manifold of the same dimension can have a more negative initial slope. The construction and the proof of strict decay do not use that argument.

## Conventions and scope

* The model is the smooth compact quotient of $S^{2m+d-1}\times\mathbb R$ by $(p,\tau)\mapsto(Ap,\tau+1)$, where $d=n-2m$. Lean uses the unit sphere with metric $R^2g_{\rm round}$. Its weight is $\|\operatorname{diag}(R\theta_j,0)p\|^2$, identical to the paper's weight on the sphere of radius $R$.
* [`systole`](IntrinsicLength.lean) is the infimum of Mathlib's Riemannian `Manifold.pathELength` (via `metricPathELength`, converted to a real number) over **all** [noncontractible $C^1$ loops](TwistLoops.lean). A loop is the restriction to $[0,1]$ of a $C^1$ map $\mathbb R\to M$ with matching endpoint values. The homotopy test is inequality to the identity of the actual fundamental group. Endpoint derivatives may differ and the speed may vanish. No restriction to generators, specified homotopy classes or minimizing geodesics enters the definition.
* [`InitialGeometry`](SharpFlow.lean) includes a smooth, noncontractible, periodic unit-speed systolic geodesic. Every shortest loop has winding $k=\pm1$ and generates $\pi_1$. For each shortest $C^2$ representative, Lean computes the actual Levi-Civita parallel transport on the quotient. In the normal coordinates given by the derivative of the projection, it acts as $A^{-k}$. [`normal_iff`](Holonomy.lean) identifies the whole normal space. [`active_plane`](Holonomy.lean) and [`rot_plane`](CyclicStable.lean) exhibit each nontrivial block as multiplication by $e^{-ik\theta_j}$. The upstream transport operator requires $C^2$ regularity. [`field_parallel`](HorizontalParallel.lean) also proves the parallel field equation along shortest $C^1$ lifts.
* [`cyclicStable`](CyclicStable.lean) is the infimum of projected loop lengths divided by absolute nonzero winding. Its value is $(1+R^2\max_j\theta_j^2)^{-1/2}$. The paper explains the passage to the integral homology stable norm and the explicit diffeomorphism to $S^{n-1}\times S^1$. These identifications, extension to other conventions for rectifiable curves, the universal index bound, stable monotonicity and the separate Calabi-flow example are outside this Lean proof.
* [Katz's undated page](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html) asks broadly for a nontrivial systolic phenomenon under Ricci flow. The formal theorem specifies the phenomenon proved here. It makes no claim of priority, prize availability or eligibility.

## Proof map

Names below use the `Katz.Twist` namespace unless otherwise indicated.

| Step | Where Lean checks it |
| --- | --- |
| Free, properly discontinuous, smooth action, compact quotient and covering | [TwistSpace](TwistSpace.lean) |
| Positive smooth warp, isometric shifts and metric descent | [`initial_pull`](TwistMetric.lean) |
| Simple connectivity of the cover, deck group, exhaustive lifting and infinite order | [`deckIso`, `all_lift`](TwistLoops.lean), [`projects_onto`, `essential_infinite`](SharpFlow.lean) |
| Nonzero winding, rigidity and generator property | [Rigidity](Rigidity.lean) |
| Riemannian length, regularized arclength, lifted coordinates and exact speed | [IntrinsicLength](IntrinsicLength.lean), [LiftCoordinates](LiftCoordinates.lean), [Clock](Clock.lean) |
| Shifted Fourier estimate, $V\ge1/(1+H)$ and the sharp $L^2\ge1+P^4/(1+P^2)$ including equality examples | [Twisted](Twisted.lean), [Lift](Lift.lean), [Shortest](Shortest.lean), [Latitude](Latitude.lean) |
| Stable length, matching projected helices, geodesic equation, parallel transport and return | [CyclicStable](CyclicStable.lean), [PoleGeodesic](PoleGeodesic.lean), [HorizontalParallel](HorizontalParallel.lean), [Holonomy](Holonomy.lean) |
| Sphere Hessian from the projected connection and sharp vertical Ricci trace | [WarpDerivative](WarpDerivative.lean), [AmbientTrace](AmbientTrace.lean), [TangentFrame](TangentFrame.lean), [VerticalRicci](VerticalRicci.lean) |
| Vanishing cross term by reflection and uniform horizontal bound | [Reflection](Reflection.lean), [RicciEstimate](RicciEstimate.lean) |
| Joint smoothness, the full equation $\partial_t g=-2\operatorname{Ric}$ including the right derivative at zero, existence, and Taylor bound on the compact initial unit tangent bundle | [RealFlow](RealFlow.lean), [OnTwist](OnTwist.lean) |
| Energy lower bound for all competitors and upper bound on the fixed geodesic | [`Katz.Lift.support`](Slope.lean), [ActualFlow](ActualFlow.lean) |
| Dimension and angle quantifiers, together with the half-turn example | [SharpFlow](SharpFlow.lean) |

[Katz.lean](Katz.lean) imports the results and prints their dependency reports. It also retains the earlier coordinate calculations and independent first-variation results, including the affine metric variation. The proof of [`realization`](ActualFlow.lean) uses the upstream Ricci-flow existence theorem, local isometry naturality of the Ricci tensor, and the geometric estimates above. Neither a Ricci evaluation nor an assumed quadratic error bound is an input.

## Replay

The project pins [Lean 4.36.0](lean-toolchain) (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [DifferentialGeometry 1.0.0](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f). The [upstream theorem](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean) supplies a positive lifespan, jointly smooth chart Gram matrices on $[0,T)$, and the tensor equation there for a smooth initial metric on a compact boundaryless Hausdorff manifold of positive dimension.

Run these commands from this directory. The checked-in manifest fixes the dependencies. Building the geometric-analysis dependency from source is substantial. To use its optional release cache, insert the restore command below before `lake build`.

```sh
export MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake build
lake env lean Katz.lean
lake env python3 verify.py
```

[verify.py](verify.py) checks all 40 local proof modules again in a fresh temporary directory with `lean -t 0`, verifies that all are reachable from the entry point, rejects unfinished proofs, and checks all 32 printed dependency reports. The selected upstream and local declarations can also be replayed with Lean's kernel checker after building.

```sh
lake env leanchecker -v DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Existence
lake env leanchecker -v SharpFlow
```

To repeat the direct source check of the upstream existence proof, run

```sh
lake env lean -t 0 .lake/packages/DifferentialGeometry/DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/Existence.lean
```

### Extra dependency audit

[This standalone audit](audit/Dependencies.lean) inspects the transitive dependencies of the prescribed-angle and half-turn theorems, the upstream existence theorem, the normal-space and rotation lemmas, and the sharp length bound. It includes the constructors of inductive families and rejects any axiom outside the three listed below.

```sh
lake env lean --run audit/Dependencies.lean
```

With the pinned builds the audit found 100,271 declarations and only `propext`, `Quot.sound` and `Classical.choice`. It reads compiled declarations. The source checks and kernel replays above were run separately. An additional attempt to replay the entire selection at once in an empty kernel environment exceeded 16 GiB of memory. We make no claim of such a replay.

### Optional release cache

With Python 3.11+, `cat` and `zstd`, the [restore helper](restore_release.py) reads the four `differential-geometry-v1.0.0-build.tar.zst.part0{0,1,2,3}` files from [the upstream release](https://github.com/qinz1yang/differential-geometry/releases/tag/v1.0.0). Pass a directory containing those files, or download them first with the following commands.

```sh
parts=$(mktemp -d)
release=https://github.com/qinz1yang/differential-geometry/releases/download/v1.0.0
for i in 00 01 02 03; do
  file=differential-geometry-v1.0.0-build.tar.zst.part$i
  curl --fail --location --retry 3 "$release/$file" --output "$parts/$file" || exit 1
done
python3 restore_release.py "$parts"
```

The helper checks the upstream Git revision and all four SHA-256 digests, asks Mathlib's cache tool for the needed imports, then streams just the relevant upstream build artifacts into Lake's cache. Existing files are left untouched. The compressed parts take about 7.1 GiB. Our selective restore used about 2.6 GiB for DifferentialGeometry in addition to the toolchain and Mathlib. The local checks used these cached dependencies. An empty-directory test restored 37,950 files and compared all 2,530 upstream `.olean` files with the installed copies byte for byte. The replay above recompiles the local Lean sources. It does not rebuild the entire upstream library from source.

### Selected dependency reports

```text
'Katz.Twist.prescribed_ricci_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.Twist.half_turn_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.Twist.realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Katz.Twist.Up.holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'DifferentialGeometry.RicciFlow.ricci_flow_short_time_existence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
