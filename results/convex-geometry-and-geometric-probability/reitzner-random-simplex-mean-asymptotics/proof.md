# Reitzner (2017), two expected-volume problems

[Original report, p.519](https://publications.mfo.de/bitstream/handle/mfo/3574/OWR_2017_10.pdf?isAllowed=y&sequence=1#page=21). Let N=d+1 and g_N be the expected absolute standard Gaussian determinant, 2^(N/2) Γ((N+1)/2)/√π. The full equivalents are e^(−3/4)√N g_N/N^N relative to the simplex volume, e^(3/20)12^(−d/2)g_N/d! for the unit cube, and e^(−3/8)2^(d/2)N^(1−N)g_N/d! for the standard crosspolytope.

Normalize independent augmented columns using exponential/Dirichlet or affine coordinates, then use Vitale's determinant–zonoid identity. Urysohn bounds the volume radius by mean support; integrating over the sphere yields the ratio E||Y||/Eχ_N, whose square-root Taylor expansion gives the upper limit exp(−κ/8) from the fourth cumulant. For the lower limit, radial minimizers at typical sphere directions have no large coordinates (Gaussian approximating the remaining small coordinates gives a strict Jensen gap when some mass concentrates). The absolute-moment Fourier integral then gives a fourth-order expansion. Comparing with the support at the original direction gives distance O(log N/√N) between minimizing and original directions, preserving the fourth moment sum 3/N and making cubic and shift terms negligible. Consequently the radial ratio to the Gaussian ball is 1−κ/(8N)+o(1/N) uniformly on a set of spherical measure tending to one.

For general iid atoms the high-frequency integral is controlled even in lattice cases: a typical Gaussian sphere direction stays at distance of order √N from the integer lattice for every frequency in a polynomial range; the estimate transfers to nearby minimizers. At larger frequencies, Jensen applied to the independent difference atom on a fixed positive interval and Hölder across a positive fraction of moderate coefficients bound the dyadic integrals. These yield an o(1/N) tail, without any nonlattice assumption. Full derivations and all normalization factors are in the TeX/PDF.

For iid entries with variance σ², mean μ and excess kurtosis κ, the expectation is asymptotic to σ^N exp(−κ/8) g_N, with an additional factor |μ|√N/σ for fixed nonzero μ.

## AI Usage
OpenAI Dot developed the mathematical argument.

## AI Reviewers
Independent root review of the original questions, reductions, characteristic and radial estimates; no human verification or formalization.
