# Proof: Gaussian feedback output entropy under mixing

The detailed proof and exact question appear in [note.tex](note.tex) and [note.pdf](note.pdf).

For covariance K, power P, write H(K,P)=2nC_FB(K,P)+log det K, the maximum output log-determinant. At n=2,P=1 and K=I, every causal feedback input has output trace at most 4, so H(I,1)=2log2, attained without feedback. Take K±=[(1,±1/2),(±1/2,1)], whose average is I. The causal matrix B21=±1/4 and positive-definite independent-message covariance V=[(9/8,∓3/4),(∓3/4,13/16)] consume exactly total power 2 and yield output (17/8)I. Both endpoint H-values exceed H(I,1), giving strict failure of concavity even at equal powers.

The 2007 blending proof is invalid because the mixed input can correlate with the current mixed white-noise coordinate. For independent Gaussian pairs, the necessary and sufficient condition for the blended Gaussian signal to be causal is that its regression matrix (Σα_i B_iK_i)(Σα_i K_i)^(-1) be strictly lower triangular. The exact counterexample violates it.

The separate bare fixed-power convexity question is not addressed; only the 2002 Open Problem 3 and its equivalent later repeat are counted.
