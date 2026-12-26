# Proof: Fiedler's general-matrix spectral inequality

The complete proofs and exact primary source are in [note.tex](note.tex) and [note.pdf](note.pdf).

For the positive estimate, scale by a Perron eigenvector to a stochastic matrix and make it lazy. A common column of the $(n-1)$st power contracts the diameter of a complex eigenvector. Thus a small Perron separation forces a small outgoing threshold cut. Removing that block gives a proper diagonal block with nonnegative trace at most the full trace. A singular-value determinant estimate and matching roots along the block-removal path, retaining multiplicities in connected components of a union of disks, bound the desired spectral subset deficit. Fiedler's 1974 additive-compound estimate improves the power for a symmetric matrix.

For the obstruction, create a chain of zero-diagonal triangles with repeated negative eigenvalues across neighboring blocks and repeated Perron root at the two endpoints. Couplings create signed superincreasing first-order splittings of the negative roots. Scaling the last triangle by $1+O(\varepsilon^2)$ equalizes two diagonal Schur-complement entries; the off-diagonal coupling requires passage through the chain and has order $O(\varepsilon^m)$. Rational independence forces every proper zero subset at the initial matrix to select at least one such split negative root, giving a nonzero first-order slope. Hence $g=O(\varepsilon^m)$ but $\delta\ge c\varepsilon$ in dimension $3(m+1)$.

The original question is a single broad request for a similar inequality. It is addressed by the positive nonlinear bounds and the obstruction to retaining the linear shape. The chain strengthens that obstruction and is not a separate original question.
