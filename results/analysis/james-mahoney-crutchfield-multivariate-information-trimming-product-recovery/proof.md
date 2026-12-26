# Proof map

Let \(T_i=f_i(X_i)\) be sufficient for the remaining variables given \(X_i\), meaning \(I(X_i;X_{-i}\mid T_i)=0\). Then \(E[\phi_i(X_i)\mid T,X_{-i}]=E[\phi_i(X_i)\mid T_i]\), because the other summaries are functions of \(X_{-i}\). Iterating the tower property factors every conditional product expectation, yielding \(P(X\mid T)=\prod_iP(X_i\mid T_i)\). This exactly recovers the original joint distribution by independent local kernels; it does not recover the same sample.

For all subsets \(A,B\), \(H(X_A,T_B)=H(T_{A\cup B})+\sum_{i\in A}H(X_i\mid T_i)\). Möbius inversion of the entropy set function gives the augmented information diagram with only per-coordinate private added atoms. All balanced entropy combinations and all interaction atoms are invariant.

The two local stochastic conversions preserve every functional monotone under independent local maps. Common deterministic variables of all \(X_i\) are functions of each \(T_i\) by conditional sufficiency, giving Gács–Körner equality. Conditional-product latent simulation extends to the original law via independent reconstruction, giving the reverse Wyner inequality and identical feasible common-variable laws for common entropy. The same maps on every block preserve exact simulation protocols and common-message lengths. Tyagi's pairwise prior and the source's two-/three-variable atom analysis are credited.

For approximate deterministic summaries the KL divergence from product reconstruction equals the total-correlation difference \(\delta=\operatorname{TC}(X)-\operatorname{TC}(T)\). Replacing one coordinate at a time telescopes the loss and bounds each decrement by its sufficiency defect \(\epsilon_i\); choosing a coordinate first proves \(\max_i\epsilon_i\le\delta\le\sum_i\epsilon_i\). The note gives sharp examples and the conditional KL decomposition proving optimality among fiber-supported product reconstructions.

Independent root mathematical review passed.
