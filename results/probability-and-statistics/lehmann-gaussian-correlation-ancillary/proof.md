# Proof of the Gaussian correlation ancillary question

[Lehmann (1986), Section 10.2, Example 1](https://gwern.net/doc/statistics/decision/1986-lehmann-testingstatisticalhypotheses.pdf#page=563); [Kagan and Malinovsky (2013), p.2 of preprint](https://arxiv.org/pdf/1302.0924#page=2).

For a natural exponential family with positive continuous base density h on an open domain and parameter polynomial P(η)=0, every compactly supported smooth φ gives a local zero-mean function P(−∂)φ/h by integration by parts. On arbitrarily small balls, scaling φ by the radius to the degree of P gives normalized continuous null functions bounded by one, whose reference-law squared norm is bounded below by a uniform positive constant times ball volume on each relatively compact domain.

Start a uniform dyadic probability kernel on [0,1) at every x. Its finite cell masses are continuous. Repeatedly schedule every dyadic interval, compact exhaustion member and rational margin ε. Where that interval mass lies between ε and 1−ε, select finitely many disjoint small balls covering at least half the volume (Vitali). At the ball center choose normalized cell mass vectors within the interval and outside it. Perturb the kernel masses by a fair sign times ε/2 times the local null function times their difference. Continuity and small balls guarantee nonnegativity; all masses sum to one and expectations under every parameter stay uniform. Each interval mass is a bounded martingale in construction randomness. On its scheduled steps the expected squared norm grows by at least a constant times the volume of the ε-fractional region, and on every other step it cannot decrease. Since the energy is bounded, those volumes tend to zero along every repeated schedule.

By countability and Fubini, fix one realization for which every dyadic mass converges almost everywhere and each volume limit holds. Fatou on any positive-measure set with interior limiting mass gives a contradiction. All limiting masses are therefore zero or one, consistent across depths, and define a Borel binary sequence and hence a statistic U. Its prefix probabilities are exactly the dyadic uniform probabilities under every parameter, by dominated convergence and common absolute continuity. Thus U is uniform and deterministic.

For Gaussian correlation, rotated coordinates have independent variances 1±ρ. Their sums of squares a,b have joint gamma densities with parameters η1=−1/[2(1+ρ)], η2=−1/[2(1−ρ)]. The relation 4η1η2+η1+η2=0 and positive continuous base (ab)^(n/2−1) on the open quadrant verify the theorem. The minimal sufficient statistic is invertibly equivalent to (a,b), so U is the required nonconstant ancillary. Finite-area obstructions and the old UMVUE question are distinct.

## AI Usage
OpenAI Dot developed the local-null and dyadic rounding argument.

## AI Reviewers
Independent root review of the source, construction, simultaneous parameter argument and Gaussian application; no human peer review or formal verification.
