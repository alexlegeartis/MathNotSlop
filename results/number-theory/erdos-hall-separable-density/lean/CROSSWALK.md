# From the argument to the declarations

All names below are in `ErdosHall`. A prefix `Scale.` refers to the positive
normalization $w(n)=\log(n)/c$ constructed by `scale_exists`. The results
are valid for every scale satisfying the proved prime estimate.

| Mathematical step | Lean declarations |
| --- | --- |
| Positive integers, strict separation in both directions, existence of any partner, counting through $N$ | [Interlock](ErdosHall/Interlock.lean) defines `Separates`, `Interlock`, `Separable`, `A`. The quantifier ranges over all ordered pairs $1<a<b$ of divisors. This is equivalent to checking consecutive pairs, since each such interval contains a consecutive gap. |
| Reflecting lower and upper cuts, including the divisor 1 | [Interlock](ErdosHall/Interlock.lean) proves `gap_card`, `restricted`, `reflect`, `Scale.shift_gap`, `Scale.ratio`. The last bound holds for any triple of divisors, with no indexing or endpoint restrictions. |
| A tight triple and bounded small divisors force a square and then a balanced product | [Interlock](ErdosHall/Interlock.lean) proves `no_common_first`, `first_order`, `more_divisors`, `even_count`, `one_square`, `balanced_of_square`, `Scale.consequence`. Here `Balanced K n` means $n=ab$ with $a\le Kb$ and $b\le Ka$. |
| The finite prime experiment and its exact limiting law | [Mean](ErdosHall/Mean.lean) defines `bits` and the finite average `E`. See `E_union`, `E_insert_sum`, `mean_bits`, `mean_pair`. Splitting off multiples of one prime proves the limiting law directly. |
| Vanishing density of balanced products | [Central](ErdosHall/Central.lean) proves `avg_product`, `avg_tiny`, `balanced_box`, `balanced_est`, `balanced_rare` by finite prime weights and Cauchy–Schwarz. |
| Prime weights in logarithmic intervals | [Primes](ErdosHall/Primes.lean) proves `log_fact`, `prime_error`, `mertens`, `scale_exists`, `Scale.band_est` from factorial and Chebyshev estimates. |
| Packing signed sums and adjoining a prime | [Packing](ErdosHall/Packing.lean) defines `Scale.signed`, `Scale.pack`, `Scale.score` and proves `Scale.triple`, `Scale.grow`. The name `triple` here refers to three translates. |
| Sparse packings grow too fast | [Growth](ErdosHall/Growth.lean) proves `Scale.window`, `Scale.loss_sum`, `Scale.gain`, `Scale.increment`, `Scale.score_cap`, `Scale.dense_scale`. |
| Inserting a prime to produce a bounded positive gap | [Hit](ErdosHall/Hit.lean) proves `Scale.large_mass`, `Scale.old_mass`, `Scale.buy`, `Scale.price_bound`, `Scale.hit_block`. The constant $10^{-30}$ is uniform in the initial cutoff. |
| Disjoint blocks, halving the gap and multiplying pairs | [Clusters](ErdosHall/Clusters.lean) proves `Scale.blocks`, `Often.join`, `Scale.halve`, `Scale.pairs`, `Scale.triples`, `Often.transfer`. A finite block supplies a bounded divisor of the original integer. The original integer may have arbitrary prime powers. |
| Two applications of the triple result and removal of the finite initial segment | [ErdosHall.lean](ErdosHall.lean) proves `separable_density`, `separable_isLittleO_nat` and `separable_isLittleO`. The last uses $A(\lfloor x\rfloor)$ and works along real $x\to+\infty$. |

The paper gives a short route to the triple statement via the 2009 theorem
of Maier and Tenenbaum. The Lean proof follows the elementary argument
through `Scale.hit_block` instead.
