# Porosity of coinciding threshold-dependent beta-expansions (2009)

## Original question

Kátai, [Open problems originated in our research work with Zoltán Daróczy (2009), §7, Conjecture 6, p. 160](https://publi.math.unideb.hu/paper/1392/download/10_5486_PMD_2009_4342.pdf#page=12), asks whether the set of x∈[0,L] giving identical expansions at two distinct thresholds has measure zero. The base is q∈(1,2), θ=1/q, L=1/(q−1), and θ≤η₁<η₂≤θL. The digit rule uses 0 below η and 1 above η; regular and quasi-regular versions differ only at equality.

## Answer

Yes. Every interval J⊂[0,L] contains an open hole of relative length at least c=min{1/4,(η₂−η₁)/(2L)} in the agreement set E. Hence upper box dimension of E is at most log(2^m−1)/(m log 2)<1 whenever 2^(−m)<c/3. Almost every x has different expansions for every pair of distinct thresholds simultaneously.

## Proof

When digits agree, residuals agree, and cannot lie in the open hole (η₁,η₂). Enlarge the agreement set to allow both boundary points. Outside the hole, the common map is q u on [0,η₁] and q u−1 on [η₂,L], both with image in [0,L] by qη₁≤L, qη₂≥1, and qL−1=L. This also covers the full interval [0,L] from the conjecture, not just the smaller starting domains introduced in the source.

For J of length ℓ>0, take N least with q^N ℓ≥2L. Track the interval of surviving initial points until it splits. At each stage j before a split, the residual map is affine with slope q^j on that interval. If its image meets both allowed intervals during stage j<N, the full open hole of length δ=η₂−η₁ lies within that image. Its pullback to J has length δ q^(−j)≥δ q^(−(N−1))>δℓ/(2L), and misses E. This includes a possible singleton allowed endpoint.

If no split occurs in the first N stages, each update trims at most one side of the survivor interval, or removes it entirely. After N stages all surviving initial points lie in one interval J_N, possibly empty. Its image has length q^N|J_N|≤L, so |J_N|≤ℓ/2. One of the removed left/right intervals in J has length at least ℓ/4; its interior misses E. This proves porosity independent of which threshold-equality convention is used.

Subdivide each interval into 2^m equal closed pieces. Since the hole is longer than three piece lengths, at least one full piece misses E. Iterating yields at most (2^m−1)^j covering intervals at scale L2^(−mj), and proves the upper box dimension bound, hence nullity.

Finally if two distinct threshold expansions agree, every strictly intermediate threshold gives the same expansion by induction on digits, regardless of ties. Thus there are also two distinct rational intermediate thresholds with agreement. The exceptional set for simultaneous separation is contained in a countable union of the null sets above.

## Related work and review

Sidorov's [Almost every number has a continuum of beta-expansions (2003)](https://doi.org/10.2307/3647804) establishes a related result on multiplicity and entails the nullity of unique-expansion numbers, but does not state this conclusion for every intermediate pair. Our proof uses the classical expanding-map hole mechanism and elementary dimension estimate for porosity, not a new general porosity theory. A search of later literature and proof catalogues found no earlier exact pair-level answer. Independent AI mathematical review passed the source and proof; no human peer review or Lean formalization is claimed.

