# Proof summary

For a fixed symmetric equivalent norm p on c0, extend it to bounded nonnegative sequences by F(z)=sup_m p(P_m z). This function is coordinatewise monotone and Lipschitz in the supremum norm. Consider the product-compact space K of decreasing sequences in [0,1]. For coordinatewise convergence z^(j)→z in K, the capped-tail sequence t^(N) retaining the first N entries of z and repeating z_N afterward gives z^(j)≤t^(N)+δ·1 eventually for any δ>0. Consequently limsup F(z^(j))≤F(t^(N)). Since t^(N)→z uniformly, this gives upper semicontinuity; lower semicontinuity is immediate from the finite-prefix supremum. Dini then gives uniform convergence p(P_n z)→F(z) on K.

Rearrange the magnitudes of x, normalized by its supremum norm. The best n-coordinate projected norm equals the finite-prefix norm of the rearrangement, and the full norm equals F. The uniform error tends to zero, proving the stronger full original claim.

The permutation-only extension uses contractive deletion by averaging permutations and separate sorted positive and negative magnitude coordinates, applying the identical Dini argument on K×K. The companion shows that uniform rates across all norms can be arbitrarily slow, even with bounded distortion.

See note.tex for the full details.
