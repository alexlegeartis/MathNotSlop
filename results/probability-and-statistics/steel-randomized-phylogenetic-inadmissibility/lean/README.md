# Steel’s two inadmissibility conjectures in Lean 4

[Original sheet, p. 1](https://web.archive.org/web/20250801id_/https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjecture2.pdf) · [Theorem 1](../note.pdf) · [Proof](../proof.md) · [Checked source](https://github.com/alexlegeartis/MathNotSlop/tree/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean)

The proof works on the three labelled unrooted binary quartets in the four-state Jukes–Cantor model. It compares probabilities of exact topology recovery. Each theorem quantifies over **all** tie rules that give positive probability to each optimizing topology and zero to all other topologies. The competitor must satisfy the same requirement.

The declarations are in the namespace `Steel`. The natural number parameter is an offset. `Sample n` records an ordered alignment of length $n+2$ as two sites and an arbitrary tail of $n$ sites. The tail is constrained only on the six alignments where the rule changes.

| Theorem 1 | Checked declaration |
| --- | --- |
| MP at every length $n+2$ | [`maximum_parsimony (n : ℕ)`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel.lean#L9-L10) |
| Profile ML at every length $n+4$ | [`maximum_likelihood (n : ℕ)`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel.lean#L13-L14) |
| Both uniform randomizations | [`uniform_ties`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel.lean#L17-L20) applies the two results to [`uniform` and `uniform_full`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Decision.lean#L22-L35). |

## Proof crosswalk

| Mathematical obligation | Definitions and proofs |
| --- | --- |
| Trees, lengths and transitions | [`Tree`, `order`, `Legal`, `legal_iff`, `step`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Model.lean#L14-L47). The three splits are $12\mid34$, $13\mid24$ and $14\mid23$. The first four coordinates are pendant copy probabilities in cherry order. The last is the central copy probability. The admissible vectors are exactly $p_i=\exp(-\lambda_i)$ for real $\lambda_i>0$. |
| Common-parameter i.i.d. sampling | [`prob`, `prob_pos`, `sum_prob`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Model.lean#L50-L82) sum out both internal states. [`sites`, `likelihood_eq`, `likelihood_pos`, `sum_likelihood`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Model.lean#L85-L113) identify the ordered sample space and prove the product law is a positive probability distribution. |
| Equations (1) and (2) | [`masses`, `excess`, `readout`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Patterns.lean#L9-L56) evaluate the five pattern probabilities from the actual transition matrices for each tree. The proof uses polynomial identities in five real variables. It needs no random cluster theorem as an input. |
| Opposite strict signs | [`cherries_win`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Patterns.lean#L66-L85) and [`contrast_sign`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Patterns.lean#L118-L137) prove the signs of $H$ for every legal vector on each of the two target trees. |
| MP ties | [`cost`, `costs`, `parsimony_eq`, `mp_ties`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Criteria.lean#L6-L44) minimize over all 16 hidden-state assignments and negate the total cost so that both criteria are maximized. |
| Profile domain and lower bound | [`profile`, `profile_isLUB`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Model.lean#L116-L126) use the supremum over positive finite lengths. [`uniform_prob`, `continuous_prob`, `profile_lower`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Criteria.lean#L46-L75) approach the independent fit through legal vectors. |
| Global likelihood upper bound | [`mass_bound`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Patterns.lean#L88-L115) and [`scaled_bound`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Patterns.lean#L142-L157) give $2d+u+v\le4$. [`product_bound`, `profile_test`, `ml_ties`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Criteria.lean#L78-L120) prove $d^2uv\le1$ via $d(u+v)\le2$, then establish the exact common profile $256^{-k}$ on the required samples. |
| Steel’s success criterion | [`Wins`, `FullSupport`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Decision.lean#L14-L20) specify the output distribution at each ordered sample. [`success`, `Dominates`, `Inadmissible`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Decision.lean#L38-L46) put existence of the rival before the quantifiers over true trees and branch vectors. |
| One rival for all parameters | [`transfer`, `off_test`, `expectation`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Decision.lean#L48-L78) prove the support restriction and $\mathbb E h=p_D^n H$. [`shift`, `safe_shift`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Decision.lean#L80-L108) obtain a single positive step size by finiteness, even for order-dependent rules. |
| Strict improvement and equality | [`gain`, `improves`, `inadmissible_of_ties`](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel/Decision.lean#L110-L138) prove strict gains for every legal vector on $A$ and $B$, and equality on $C$. In particular, the strict witness may have all five copy probabilities equal to $1/2$. |

Steel’s sheet specifies neither a tie rule nor a minimum number of leaves or sites for a witness. These results concern the full-support convention and the profile supremum. The formalization does not cover deterministic ties or the previous version’s separate seven- and eight-leaf constructions.

## Reproduce

The [toolchain](lean-toolchain) selects Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The [manifest](lake-manifest.json) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and records its dependencies. With Elan installed, run the following from the repository root.

```sh
cd results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean
lean --version
lake --version
test -d .lake/packages/mathlib || git clone --depth 1 --branch v4.33.1 https://github.com/leanprover-community/mathlib4 .lake/packages/mathlib
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get $(awk '/^import Mathlib/ {print $2}' Steel/*.lean | sort -u)
lake build
lake env lean -DwarningAsError=true Steel.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Steel
```

The shallow clone and cache command save download and build time. The last command replays the compiled entry point and the four local modules. The checked Linux build used Lake 5.0.0-src+819816b. All five modules replayed successfully.

## Axiom report

The [entry point](https://github.com/alexlegeartis/MathNotSlop/blob/77dd7b6bc11745290ae6076ee37c1d902e17fb5b/results/probability-and-statistics/steel-randomized-phylogenetic-inadmissibility/lean/Steel.lean#L22-L30) printed the following lines. There are no additional mathematical axioms or external hypotheses.

```text
'Steel.maximum_parsimony' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.maximum_likelihood' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.uniform_ties' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.likelihood_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.parsimony_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.sum_likelihood' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.profile_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Steel.improves' depends on axioms: [propext, Classical.choice, Quot.sound]
```
