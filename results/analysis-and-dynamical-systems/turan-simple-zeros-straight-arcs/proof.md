# Turán Problem LXV (1974)

[Primary p.60](https://real-j.mtak.hu/9373/1/MTA_MatematikaiLapok_1974.pdf#page=62). Pick CCW noncollinear points z_i with triangle angles θ_i. Put φ_i=(π+θ_i)/2, r_i=sinφ_i. The minimizer of Σr_i|x−z_i| is interior (projection, inward motion on sides, and vertex subgradient resultant norm >r_i because θ_i<φ_i). Its gradient equilibrium gives visual angles φ_i, by the cosine law for a triangle with opposite angles π−φ_i.

For cyclic indices k_i=conj(z_j−z_k). The doubled argument increments of z_i−a match the increments of k_i, so positive normalized weights proportional to |z_j−z_k|/|z_i−a|² satisfy w_i(z_i−a)²=λk_i. Both Σk_i and Σconj(z_i)k_i vanish. Hence (z−a)² is the monic quadratic orthogonal to 1,z for the atomic measure.

Replace atoms by probability restrictions to small neighborhoods and impose the two complex orthogonality equations, four real unknowns a and the normalized weights. At the atom solution a kernel of their differential satisfies δw_i/w_i−2δa/(z_i−a)=c for a common complex c. Imaginary-part differences force δa=0 since the three inverse points are noncollinear (inversion of a circle not containing a). Normalization then gives δw=0. The real IFT gives exact double root for perturbed moments and positive weights, hence actual integrable density. For nonrectifiable arcs, finite positive Hausdorff-length compact subsets exist by Howroyd 1995. Small full-support weight can also be added by perturbation. Affine-line converse is classical real orthogonality.

## AI Usage
OpenAI Dot developed the triangle and perturbation mechanism.

## AI Reviewers
Independent root review of the original source and full proof; no human verification or formalization.
