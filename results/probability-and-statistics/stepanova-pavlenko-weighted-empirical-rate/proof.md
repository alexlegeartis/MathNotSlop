# Proof and provenance

## Original question

> “A theoretical justification of this claim is an open problem.” (2014, §3.2, p.14; refers to the O(n^−1/2) distribution-function rate.)

The complete proof is in note.tex. Its principal estimates are independently checkable as follows.

- Central KMT error after weighting is O(log n/sqrt(n a)) for a=n^-1/4. Regress the Gaussian bridge on B(1/2) to get a uniform anti-concentration slope ≥c sqrt(a/loglog n). The CDF discrepancy is o(1/loglog n).
- Shrinking Gaussian endpoint envelope: with L=loglog n, δ=L^-1/2, ratio e^-δ/10 geometric intervals, reflection gives power p≥1+cδ and summed probability O(L exp(-c sqrt L)).
- Tiny empirical endpoint: couple the entire counting path to a Poisson process with TV ≤(log n)^8/n. On y=nu, dyadic blocks and the ± exponential Poisson martingales give each deviation probability ≤2exp(-c L^1/8), while two early points have probability O(L^-3/2). The single-point root has nLτ(x)→x^-2 uniformly on compact level intervals above the shrinking cutoff.
- Critical cutoff: logistic-time OU representation, grid spacing 8log L in [exp(sqrt L),exp(2 sqrt L)], innovation correlation L^-4, negative outlier threshold 3L^1/4. Conditional normal exceedance probabilities ≥c/(t_j L^1/4), whose sum grows as L^1/4/log L. Thus central CDF at sqrt2+L^-1/2 is o(1/L).
- Conditioning on one extreme leaves independent rescaled uniforms on a truncated interval. A common coupling and continuous Brownian supremum CDF give uniform conditional CDF convergence. The rare event contributes F(x)/(x² L) per relevant endpoint; the upper tail is handled by monotonicity and M→∞.

The primary v1 and v2 exact rate question and recommended Eq. (2.3) weight were verified; the 2018 MathNet final printed p.371 (PDF page14), after Eq.(3.5), and conclusion p.386, retain the O(n^-1/2) question. DOI 10.4213/tvp5160 / 10.1137/S0040585X97T989052. Direct indexed primary p371: https://www.mathnet.ru/links/ff8a6210e2860fa163dff10f8fad742e/tvp5160.pdf#page=14 .

Current exact source and semantic check: live full Left to Solve 89,129 solved rows, no matching row; actual MathNotSlop main SHA1e3525895 no matching source/semantic entry. Targeted modern literature search found original and related weighted approximations but no exact correction. No claim of absolute firstness. Classical KMT and Csorgo et al. are credited explicitly.

AI review: independent root PASS for the complete strengthened uniform theorem, including shrinking Gaussian tails, Poisson maximal bound, OU critical grid, and uniform conditioning. No code or numerical verification is needed.

## Related Work

Csorgo--Csorgo--Horvath--Mason's weak limit and the KMT coupling are classical. Searches through 25 December 2026 found related weighted approximations and applications, but no identical uniform first-order endpoint correction. We do not claim absolute priority.
