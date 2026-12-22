# Original question

Aldous and Fill asked for an exact counterpart to the usual canonical-path upper bounds on relaxation time (Aldous and Fill 2002, sec. 3.8).

> “Does there exist a characterization of the relaxation time as exactly an inf over flows?” *[Aldous and Fill, Open Problem 3.44, p. 111 (2002 monograph)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=111)*

They also asked whether the classical bounds could be derived from this exact formula. The distinction is that the exact objective retains signed current correlations between edges, rather than bounding each edge load separately.

# An exact current minimum

Let $P$ be an irreducible reversible Markov chain on a finite set $\Omega$, with stationary probability $\pi$ and $|\Omega|\ge2$. Use the relaxation time $t_{\mathrm{rel}}=1/\lambda_2(I-P)$, where $\lambda_2(I-P)$ is the smallest positive eigenvalue. No laziness assumption is needed. Fix an orientation of every undirected edge $e=\{i,j\}$ with $i\ne j$ and $P(i,j)>0$, and set $q_e=\pi_iP(i,j)=\pi_jP(j,i)$. For each unordered pair $u<v$, choose a signed unit current $J^{uv}$ from $u$ to $v$. With $B$ the incidence matrix (tail $+1$, head $-1$), this means $BJ^{uv}=\mathbf e_u-\mathbf e_v$. Define the edge-by-pair matrix $$Z_{e,uv}=\sqrt{\pi_u\pi_v}\,J_e^{uv}/\sqrt{q_e}.$$



**Theorem 1**. *The minimum of $\|Z\|_{2\to2}^2$ over all unit currents is $t_{\mathrm{rel}}$. The value is unchanged if each $J^{uv}$ is required to be the signed average of a probability distribution on simple $u$-to-$v$ paths. Electrical currents attain the minimum. Their pair-by-pair Gram matrix $Z^{\mathsf T}Z$ is least in positive-semidefinite order and has nonzero eigenvalues $\lambda_i(I-P)^{-1}$, $2\le i\le |\Omega|$.*





*Proof.* Put $M=\operatorname{diag}(\pi)$, $C=\operatorname{diag}(\sqrt{q_e})$, $A=M^{-1/2}BC$, and $L=AA^{\mathsf T}$. Then $L$ is the symmetric representative $M^{1/2}(I-P)M^{-1/2}$. Let $D$ have columns $$d_{uv}=\sqrt{\pi_u\pi_v}\,M^{-1/2}(\mathbf e_u-\mathbf e_v).$$ The constraints are $AZ=D$, and summing the pairwise covariance identity gives $DD^{\mathsf T}=I-\sqrt{\pi}\sqrt{\pi}^{\mathsf T}$. The right-hand side is the orthogonal projection onto the range of $L$.

Write $L^\dagger$ for the inverse of $L$ on its range, extended by zero on its kernel. The matrix $Z_*=A^{\mathsf T}L^\dagger D$ is feasible. Every other feasible $Z$ is $Z_*+Y$ with $AY=0$, so that $Z_*^{\mathsf T}Y=0$ and $$Z^{\mathsf T}Z=Z_*^{\mathsf T}Z_*+Y^{\mathsf T}Y,\qquad
 Z_*^{\mathsf T}Z_*=D^{\mathsf T}L^\dagger D .$$ The nonzero eigenvalues in the last expression are those of $(L^\dagger)^{1/2}DD^{\mathsf T}(L^\dagger)^{1/2}=L^\dagger$. This proves the Gram and norm claims.

Undoing the scaling, the unit-current columns of $Z_*$ have the form $J^{uv}=\operatorname{diag}(q_e) B^{\mathsf T}\phi$. They are the electrical currents: $B\operatorname{diag}(q_e)
B^{\mathsf T}\phi=\mathbf e_u-\mathbf e_v$. Every nonzero current points down its potential, so there is no directed current cycle. Conservation decomposes it into simple $u$-to-$v$ paths: repeatedly follow a positive current from $u$ to $v$ and subtract the minimum residual current on the path. Each subtraction removes an edge; any final acyclic residual of zero divergence vanishes. The subtracted weights sum to one. Thus the electrical minimizer is an ordinary path routing. ◻



For continuous-time reversible rates the proof is unchanged, with the negative generator in place of $I-P$ and $\pi_i$ times the off-diagonal rate in place of $q_e$.

# Recovery of the classical bounds

For a path $\gamma$, let $r_q(\gamma)=\sum_{e\in\gamma}q_e^{-1}$, and let $s_{\gamma,e}$ be its edge sign. Given path laws $\mathcal R^{uv}$ and a Euclidean edge vector $x$, Jensen’s inequality and the weighted path Cauchy–Schwarz inequality give $$\begin{aligned}
 x^{\mathsf T}ZZ^{\mathsf T}x
 &= \sum_{u<v}\pi_u\pi_v
   \left(\mathbb E_{\mathcal R^{uv}}\sum_{e\in\gamma}
                  s_{\gamma,e} x_e/\sqrt{q_e}\right)^2\\
 &\le \sum_{u<v}\pi_u\pi_v
   \mathbb E_{\mathcal R^{uv}}\!\left[
                  r_q(\gamma)\sum_{e\in\gamma}x_e^2\right].
\end{aligned}$$ The alternative Cauchy–Schwarz bound replaces the expression in brackets by the expression $$|\gamma|\sum_{e\in\gamma}x_e^2/q_e.$$ Taking the supremum over unit $x$ gives the two maximum-edge-load bounds. To recover Aldous and Fill’s directed convention, put half of each unordered pair’s routing on its given forward path and half on the reversal of its given backward path. Each undirected load is then the average of the two opposite directed loads. Their normalization is $q_e=w_e/w$, so $r_q=w r$; thus both bounds in Theorem 4.32 follow with the stated constants (Aldous and Fill 2002).

The distinction can be large. On a fixed-degree regular expander family, $t_{\mathrm{rel}}$ stays bounded. The average over edges of either classical scalar load is the mean squared routed-path length between independent uniform vertices, because $q_e$ is constant. This is at least the mean squared graph distance, of order at least $(\log|\Omega|)^2$ by bounded degree. Thus minimizing the classical scalar objectives does not give the exact formula.

# Related Work

Diaconis–Stroock and Sinclair developed the classical path and flow comparison bounds (Diaconis and Stroock 1991; Sinclair 1992). Electrical minimization is Thomson’s principle; linear electrical routing has also been studied for different congestion objectives (Kelner and Maymounkov 2011). Chen, Guo, Vigoda and Yang average over routes before bounding squared edge usage by a scalar routing-energy expression (Chen et al. 2026, sec. 5.2 and 5.4). Here we keep the signed pair-current Gram matrix, minimize it exactly, and derive the original scalar bounds by diagonal majorization.

# AI Usage

OpenAI Dot identified the signed-current matrix objective, worked out its normalized incidence factorization and electrical minimizer, and derived both canonical-path bounds from the exact formula.

# AI Reviewers

A separate OpenAI research agent checked the original question, divergence constraints, orthogonality and spectrum, electrical path decomposition, and both directed load constants.





Aldous, David, and James Allen Fill. 2002. “Reversible Markov Chains and Random Walks on Graphs.” <https://www.stat.berkeley.edu/~aldous/RWG/book.pdf>.





Chen, Xiaoyu, Heng Guo, Eric Vigoda, and Xiongxin Yang. 2026. “An $\widetilde{O}(n^3)$-Time FPRAS for the Permanent.” <https://arxiv.org/abs/2609.20717v2>.





Diaconis, Persi, and Daniel Stroock. 1991. “Geometric Bounds for Eigenvalues of Markov Chains.” *Annals of Applied Probability* 1 (1): 36–61. <https://doi.org/10.1214/aoap/1177005980>.





Kelner, Jonathan, and Petar Maymounkov. 2011. “Electric Routing and Concurrent Flow Cutting.” *Theoretical Computer Science* 412: 4123–35. <https://doi.org/10.1016/j.tcs.2010.06.013>.





Sinclair, Alistair. 1992. “Improved Bounds for Mixing Rates of Markov Chains and Multicommodity Flow.” *Combinatorics, Probability and Computing* 1 (4): 351–70. <https://doi.org/10.1017/S0963548300000390>.




