# Note 1599: proof crosswalk

This formalization concerns the conjecture in Konno–Namiki–Soshi, arXiv:quant-ph/0205065v3 (2003), section 4, p. 10. The modified finite Laurent-polynomial proof retains the cyclic trace and replaces the Fourier differentiation step of the earlier note; the coefficient convention, question and result are unchanged. The later parts concern the additional generating functions and asymptotic formulas, not separately counted questions.

## Finite Laurent trace identity

The actual finite matrix Laurent polynomial models the one-step walk. The special adjoint and position derivation yield the cyclic trace recurrence for every unitary coin.

[`lift_single`](Algebra.lean#L23), [`deriv_mul`](Algebra.lean#L75), [`adj_mul`](Algebra.lean#L65), [`tr_cyclic`](Algebra.lean#L109), [`shift_left`](Walk.lean#L42), [`U_deriv`](Walk.lean#L89), [`U_V`](Walk.lean#L101), [`K_succ`](Walk.lean#L125), [`recurrence`](Walk.lean#L137).

## Physical first moment and the literal conjecture

The amplitude recurrence is [`coeff_step`](RealCoin.lean#L34). The Born distribution is normalized for normalized initial vectors; the Hermitian matrix is the negative first-moment matrix. The two normalized initial vectors determine the two source coefficients. The exact 2003 recurrence is unconditional.

[`normalization`](Expectation.lean#L107), [`mean_quad`](Expectation.lean#L120), [`K_hermitian`](Expectation.lean#L50), [`hadamard_decomp`](RealCoin.lean#L152), [`hadamard_mean`](RealCoin.lean#L156), [`original_coefficients`](Original.lean#L33), [`original_conjecture`](Original.lean#L48).

## Real-coin gauge and arbitrary phases

The phase factorization is derived from the actual unitary matrix equations; conjugation and angle shifts preserve the projected coefficients. The real-gauge mean matrix has the stated components.

[`gauge_norms`](GaugeForm.lean#L38), [`gauge_form`](GaugeForm.lean#L55), [`gauge_UV`](Gauge.lean#L85), [`gauge_corr`](Gauge.lean#L121), [`gauge_AB`](Gauge.lean#L143), [`full_mean_matrix`](RealCoin.lean#L129), [`full_complex_mean_gauge`](MeanGauge.lean#L43).

## Fourier average and finite correlations

Finite Fourier evaluation and inversion give the coefficient average. A two-term SU(2) power formula gives the exact scalar correlation at every time.

[`eval_sum`](Fourier.lean#L78), [`eval_mul`](Fourier.lean#L37), [`eval_adj`](Fourier.lean#L47), [`integral_wave`](Fourier.lean#L91), [`av_trace`](Fourier.lean#L105), [`avC_entry`](Entry.lean#L14), [`rot_repr`](Rotation.lean#L68), [`rot_pow`](Rotation.lean#L28), [`rot_corr`](Rotation.lean#L55), [`K_increment`](Correlation.lean#L11), [`B_step`](Correlation.lean#L31), [`B_sum`](Correlation.lean#L47), [`corr_one`](Correlation.lean#L52), [`corr_phase`](Correlation.lean#L66), [`corr_real_formula`](Correlation.lean#L109).

## Integral and real generating functions

The real geometric cosine series and nonsingular reciprocal primitive give the averaged generating function. The coefficient sums use summable geometric domination.

[`cosineGF`](Trig.lean#L8), [`sineGF`](Trig.lean#L42), [`reciprocal`](Integral.lean#L8), [`av_tsum_geom`](Average.lean#L44), [`reciprocal_double`](Average.lean#L70), [`denom_average`](Average.lean#L105), [`corr_GF_real`](Series.lean#L23), [`corr_average_GF`](Series.lean#L49), [`sum_B_real`](Series.lean#L75), [`sum_A_real`](Series.lean#L101), [`all_coins_GF`](General.lean#L36).

## Degenerate coin parameters

At r=0, the antidiagonal coin alternates; at r=1, the diagonal coin gives the linear sequences.

[`coin_edges`](Endpoints.lean#L5), [`edge_rec`](Endpoints.lean#L23), [`edge_diagonal`](Endpoints.lean#L49), [`edge_anti_B`](Endpoints.lean#L57), [`edge_anti`](Endpoints.lean#L62), [`anti_B_GF`](General.lean#L11).

## Legendre sums and complex disk

The Legendre polynomial recurrence is standard. Coefficient uniqueness and Cauchy products convert its classical generating function to finite sums and the complex-disk formulas.

[`weighted`](Conv.lean#L9), [`coeffA`](Conv.lean#L25), [`coeffB`](Conv.lean#L33), [`power_unique`](PowerUnique.lean#L49), [`legendre_exact`](LegendreSums.lean#L10), [`weighted`](ConvComplex.lean#L11), [`coeffA`](ConvComplex.lean#L27), [`coeffB`](ConvComplex.lean#L35), [`complexQ_avoid_cut`](ComplexSeries.lean#L17), [`complex_GF`](ComplexSeries.lean#L50).

## Next-order asymptotics

Finite cosine telescoping produces the exact oscillatory remainder. Nondegeneracy and smoothness justify classical oscillatory integral bounds; the exact next constants follow from the recurrence.

[`finite_cos`](Trig.lean#L53), [`theta_diff`](Asymptotic.lean#L32), [`theta_deriv_diff`](Asymptotic.lean#L51), [`theta_nondeg`](Asymptotic.lean#L74), [`amp_smooth`](Asymptotic.lean#L92), [`rho_avg`](Asymptotic.lean#L97), [`B_osc`](Asymptotic.lean#L110), [`B_asymptotic`](Asymptotic.lean#L148), [`A_asymptotic`](Asymptotic.lean#L166), [`all_coin_asymptotic`](AllAsymptotic.lean#L7).

## Scope and known inputs

The original Hadamard conjecture and the general unitary trace recurrence have no extra mathematical assumptions.
The real [`LegendreGF`](PowerUnique.lean#L62) and complex [`LegendreGFComplex`](ComplexSeries.lean#L14) generating-function inputs are two formulations of NIST DLMF Eq. 18.12.11, with the normalized branch equal to 1 at zero. The polynomial sequence [`leg`](PowerUnique.lean#L58) is defined by the three-term recurrence.
The asymptotic companion uses [`NondegenerateOscillation`](Asymptotic.lean#L15), the generic nondegenerate oscillatory integral estimate, a consequence of Tao, lecture notes 8 for 247B, pp. 4–5, Lemmas 2.3 and 2.5, and integration by parts for the smooth amplitude. The hypotheses are established for the actual phase and amplitude.

Konno’s 2002 Proposition 2(i) and Theorem 3 give earlier mean-coefficient existence, exact moment representation and the leading mean coefficient. The question addressed here is the revised 2003 recurrence; no firstness or separate original-question count is asserted for the companion formulas. The original conjecture has grade A; the full note has grade B with precisely the three established inputs above.
