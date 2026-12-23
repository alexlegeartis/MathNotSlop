# Uniform convergence rates for Pólya urns (2019)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale. Suggested significance ★★★★.

[Janson's Remark 1.7, original preprint](https://arxiv.org/pdf/1911.09569#page=4) asks if the rate constants are uniform for all initial masses between half and twice the reinforcement. Yes, and for every compact positive parameter box with fixed number of colors. The proof couples the Dirichlet and urn-count distributions with coordinate error O(1/n) almost surely, uniformly. The uniform Kolmogorov–Smirnov exponent is min(α,β,1), and Lévy/transport rates are 1/n. Exact cumulative gamma-ratio telescoping and Abel summation avoid blowup at parameter one. Includes zero residual trial count. The coupling concerns laws at each n, not trajectories. The fixed-parameter rates and conditional splitting induction are Janson's results.

AI Usage: OpenAI Dot developed the uniform scalar proof and drafted the note. A separate AI reviewer checked the gamma ratios, CDF and quantile estimates, conditional splitting and all distance bounds. No human or Lean verification claimed.

[Proof](proof.md)
