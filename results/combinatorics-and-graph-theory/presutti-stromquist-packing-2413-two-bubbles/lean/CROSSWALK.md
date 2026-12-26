# Proof crosswalk

References to numbered formulas and sections refer to
[Presutti and Stromquist (2010)](https://ndl.ethernet.edu.et/server/api/core/bitstreams/a49fe666-c981-440f-b0d3-0b73b40574c6/content#page=295).
The [SLOP proof](../proof.md) gives the variation and the two-band
rational example. All Lean names below are in namespace `PS`.

## What the rates mean

For independent draws, fix their order in the horizontal coordinate.
A hit requires $x_1<x_2<x_3<x_4$ and $y_3<y_1<y_4<y_2$. The other
labellings give the factor $4!=24$. A tie contributes zero.

| Mathematical step | Checked declarations |
| --- | --- |
| Equations (1)–(3). Count increasing index quadruples, maximize over actual permutations and divide by the binomial coefficient. | [Finite](PS/Finite.lean) · `hit`, `copies`, `density`, `best`, `packing_limit` |
| Give a point of weight $w$ exactly $\lfloor nw\rfloor$ copies. Rank by each coordinate, break ties, and fill the unused indices. Every strict hit survives. Taking limits first with denominator $n^4$ gives the bound for every finite weighted plot. | [Finite](PS/Finite.lean) · `plot_le`, `score_le`, `raw_limit`, `uniform` |
| Section 6 and (35). Write $x=2t$ and $u(x)=F(x/2)$ on $[0,1]$. Then $0\le u(y)-u(x)\le y-x$ for $x\le y$. The two masses of a left-half cell before division by four are $\Delta u$ and $\Delta x-\Delta u$. Reflect the cell order and exchange bottom and top to obtain the other half. | [Profile](PS/Profile.lean) · `Profile`, `Slopes` · [Grid](PS/Grid.lean) · `Rows`, `Grid`, `Grids` · [Words](PS/Words.lean) · `reflect` |
| The four segment projections need only their relative order. Central coordinates use the increasing keys of the cells. The two peripheral ranges sort before and after all central keys. The horizontal arms decrease, the vertical arms increase. | [Count](PS/Count.lean) · `bot`, `top`, `lft`, `rgt`, `layout`, `simple_layout` |
| Sections 9–10. In a pure band, contract each of the four isolated boxes to one atom. A hit can use one box four times or four different boxes. Two or three in one are impossible by the six strict inequalities. Redistribute mass inside each marked box by lexicographic substitution. | [Inflate](PS/Inflate.lean) · `inside_hit`, `inflate_by` · [Recursive](PS/Recursive.lean) · `Plot.fill`, `Plot.subst`, `Plot.recurrence` |
| Each band of doubled width $w$ has four boxes of mass $w/4$. The first three keys have absolute value at least $1/4$. All later keys are smaller in absolute value. The designated coefficient is $W=\sum w^4/64$. | [Grid](PS/Grid.lean) · `Grid.marked`, `Grid.tagged_plot` · [Bands](PS/Bands.lean) · `bonus`, `Bands.small` |

The key values $-1,-1/2,-1/4,\ldots$ record order only. Each cell of
the tail takes the bottom representative first and the top representative
second. This is a choice of tags for the Stieltjes sums in (39). The
atom weights are the exact increments of the two cumulative functions.
No spatial distances between tags enter a comparison. A zero-width
third band has zero mass. The recursion in `OrderRate` acts only on the
designated boxes. At a finite depth, unmarked atoms stay singletons.

## From finite counts to the formula

| Mathematical step | Checked declarations |
| --- | --- |
| Expand the four independent finite sums. The seven surviving words in horizontal order are BTBT, BTBR, LTBT, LTBR, LTRR, LLBR and LLRR, where L and R denote the left and right arms. These are the three types in Figure 12. | [Cloud](PS/Cloud.lean) · `Cloud.avg`, `two`, `three`, `four` · [Count](PS/Count.lean) · `count_score`, `count_layout` |
| Store masses of B and T and alternating subsequence weights BT, BTB, TBT, BTBT. Appending one letter gives a triangular recurrence. Concatenate the half with its reflected complement. | [Words](PS/Words.lean) · `split_two` through `split_four`, `reflect_four` · [Path](PS/Path.lean) · `Sig.Reads.up`, `Sig.Reads.flat` · [Grid](PS/Grid.lean) · `Grid.read`, `Grid.from_scan` |
| Express the background count in terms of two polynomial accumulators. Their exact increments on the two types of step are integrals of $u$ and $G(x,u(x))$. | [Formula](PS/Formula.lean) · `Sig.area`, `Sig.cost`, `Sig.Draw.plot` · [Calculus](PS/Calculus.lean) · `Sig.up_area`, `Sig.flat_area`, `Sig.up_cost`, `Sig.flat_cost` |
| A tail mesh of maximum width $d$ matches the profile at every division point. At width $x$ the accumulator errors are at most $dx$ and $36dx$. This proves the limit for every shrinking mesh. | [Profile](PS/Profile.lean) · `G_lip`, `energy_error` · [Mesh](PS/Mesh.lean) · `Fit.step`, `Scan.valid`, `scan_exists` · [Limit](PS/Limit.lean) · `scan_limit` |
| First let the recursion depth tend to infinity, then shrink the mesh. The depth recurrence is $p_{k+1}=p_{\rm bg}+Wp_k$. Its limit and the mesh limit give the exact rate, and each finite stage is bounded by the permutation limit. | [Recursive](PS/Recursive.lean) · `Plot.depth_limit`, `grid_depth`, `OrderRate`, `orderRate_iff`, `OrderRate.le` |

With $A=\int_0^1 u(x)\,dx=2J$, the identity proved by this route is
equation (55) in the new coordinate,

$$
G(x,y)=(8x-4)y+(4x-12)y^2-\tfrac83 y^3,\qquad
\Phi=\tfrac3{32}\left(1+8A^2+\int_0^1G(x,u(x))\,dx\right).
$$

The recursive rate is $\Phi/(1-W)$. The definition of `OrderRate`
contains neither the integral formula nor this quotient.

## Strict gap and rational witnesses

| Mathematical step | Checked declarations |
| --- | --- |
| Section 10. Enforce contact at the second cut and the equation for $J$. The bounds on the square root give tail difference quotients between $1/4$ and $1/2$. Existence follows by the intermediate value theorem with doubled second cut $3/4$. | [Move](PS/Move.lean) · `Candidate`, `branch_bounds`, `Candidate.profile` · [Existence](PS/Existence.lean) · `candidate_exists` |
| Pick the new contact $c=b+d$ and end the rising band at $h=a+u(c)$. The loss in background is at most $5d^2$. The extra recursion term for a positive rate $r$ is at least $r(b-a)^3d/64$. Any sufficiently small positive $d$ gives strict gain. | [Move](PS/Move.lean) · `phi_loss`, `Candidate.gain`, `Candidate.improve` |
| Maximize over a closed parameter domain. A vanishing second band is improved by extending the first. Zero contact is impossible and full-width contact loses to the explicit example. This gives a common upper bound with room to spare. | [Edge](PS/Edge.lean) · `no_zero`, `flat_gain`, `full_tail_bound` · [Compact](PS/Compact.lean) · `domain_compact`, `objective_cont`, `uniform_gain` |
| Choose a finite mesh retaining the strict inequality. Round each width to $\lfloor nw\rfloor/(n+4)$, add $1/(n+4)$ to each recursion band and put the remaining mass in one final flat step. Recover a genuine profile realizing those counts. | [Round](PS/Round.lean) · `Tail`, `Certificate.valid` · [Certificate](PS/Certificate.lean) · `approximate`, `round_price`, `rational_gain` · [Interpolate](PS/Interpolate.lean) · `Certificate.realized` |
| Explicit examples. Integrate the common quadratic tail by checking two polynomial primitives. The three-band improvement over the note is less than $10^{-19}$. | [Rational](PS/Rational.lean) · `Rational.note_eval`, `Rational.note_checked`, `Rational.witness_eval`, `Rational.witness_checked` |
| Compare to the supremum, rule out optimality, and bound both printed decimals separately. | [PS.lean](PS.lean) · `candidate_rate`, `separation`, `twoRates_nonempty`, `supremum_lt`, `not_optimal`, `not_printed`, `refutation` |
