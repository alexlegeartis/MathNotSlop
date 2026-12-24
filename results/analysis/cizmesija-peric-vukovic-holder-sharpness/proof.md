# Fixed-factor Hilbert–Hölder sharpness obstruction

Question: Čižmešija–Perić–Vuković (2008), Remark 4.5, DOI 10.1017/S0013091505001690, asks about best constants using auxiliary functions in Theorem 2.1/2.6. The result concerns fixed auxiliary functions independent of the input test functions.

For positive kernel K, a fixed nonconjugate Hölder factorization has A_i,B>0 and K=∏A_i^{w_i}B^s, where w_i=1/q_i, s=1−λ, w_i+s=1/p_i, ∑w_i+s=1. The corresponding bound is the product of integrals of A_i f_i^{p_i} raised to w_i and B∏f_i^{p_i} raised to s. Conversely choose unit auxiliary weights and F_i=(A_i/K)^{1/(p_i−q_i)} to obtain every such factorization.

Let S be the attained optimal constant at positive normalized u_i. The probability P=K∏u_i/S times product measure has marginals M_i=u_i^{p_i}dμ_i by norm-constrained first variation. If fixed factor bounds Q_n had uniform constants converging to S, normalize all k+1 factor densities at u to probabilities r_ni. Their geometric mean equals (S/Q_n(u))P, so the integrated arithmetic–geometric gap tends to zero. The inequality
∑ω_i r_i−∏r_i^{ω_i} ≥ ∑_{i<j}ω_iω_j(√r_i−√r_j)^2
implies pairwise L1 convergence and all r_ni→P. For each fixed test with bounded ratios g_i=f_i^{p_i}/u_i^{p_i}, the first k factor ratios converge to E_P g_i=1 and last to E_P∏g_i. The uniform assumption forces E_P∏g_i≤1.

In the full product of nonnegative Lp cones take g_i=1_{E_i}/M_i(E_i). All rectangle probabilities of P are ≤ their product marginal probabilities, whence equality (partition into rectangles using E_i and complements). Thus K=S∏u_i^{p_i−1} is rank one. Conversely for rank-one K take A_i=K u_i^{1−p_i}∏_{j≠i}u_j and B=K∏u_i^{1−p_i}; every factor integral equals S on normalized inputs.

For symmetric HLS K=|x+y|^{-nλ}, 0<λ<1, p=2/(2−λ), Lieb's positive radial decreasing extremizer u belongs to the restricted cone. Choose both f_i^p uniform probability densities on a ball of radius R; their ratios are bounded for each R. The limiting product expectation equals the ball-pair average of K u(x)^{1−p}u(y)^{1−p}/S. Since u is bounded positive near zero and |x+y|≤2R, the expectation diverges as R→0, contradicting the bound. This proves strict gap even for the infimum over fixed factors and even radial decreasing inputs. The unrestricted rank-one criterion assumes positive attainment. The earlier pointwise Hölder equality criterion in Remark 2.3 and Lieb's sharp constant are classical inputs; the separate Perić–Vuković 2009 weighted homogeneous question is not claimed.

AI Usage: OpenAI Dot (Astra 6.2) derived proof and manuscript; independent root-agent mathematical review passed. No external or formal review.
