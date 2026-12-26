# Proof of the characterization and construction

Let \(H=L^2(\Omega,\mu;\mathbb C)\) on the nonzero sigma-finite space of the original question. Let \(-A\) generate the bounded analytic semigroup \(T\) of the closed sectorial form, with \(\|T(t)f\|_\infty\le M\|f\|_\infty\) on \(H\cap L^\infty\). For \(j\ge1\) set
\[
 R_j=j(j+A)^{-1},\quad E_j(h)=\operatorname{ess\,sup}_{f\in H,\ |f|\le h}|R_jf|.
\]
For \(h\ge0\) bounded, \(K_h=\{f\in H:|f|\le h\}\) is closed convex. The probability-weighted Laplace formula for \(R_j\) maps \(K_h\) into \(K_{M\|h\|_\infty1}\), hence \(E_j(h)\) is bounded. It is monotone and positively homogeneous.

Suppose \(b_k\uparrow b\) are nonnegative bounded functions. For every \(f\in K_b\), \(f_k=f\min(1,b_k/b)\) where \(b>0\) and zero elsewhere converges to \(f\) in \(H\) by dominated convergence. Moreover \(f_k\in K_{b_k}\). Then \(R_j f_k\to R_j f\) in \(H\) and a subsequence converges a.e. Thus \(|R_jf|\le\sup_k E_j(b_k)\). Taking essential suprema and using monotonicity gives \(E_j(b)=\sup_k E_j(b_k)\).

Define \(h_0=1\), \(h_{k+1}=\max(h_k,E_1(h_k),\ldots,E_{k+1}(h_k))\). We claim the original weight exists iff \(D=\sup_k\|h_k\|_\infty<\infty\). For necessity, weighted contractivity is equivalent to invariance of \(K_h\) for the inverse weight \(h=1/g\). Normalize \(h\) so \(\operatorname{ess\,inf}h=1\). The Laplace formula then gives \(E_j(h)\le h\); induction gives \(h_k\le h\). For sufficiency, set \(h_*=\sup_kh_k\in L^\infty\), with \(h_*\ge1\). For each fixed \(j\), \(E_j(h_k)\le h_{k+1}\) eventually, so \(E_j(h_*)\le h_*\) by order continuity. Hence every \(R_j\) preserves \(K_{h_*}\). For \(t>0\), \(R_j^{\lfloor jt\rfloor}f=\mathbb E T(Y_j)f\), with \(Y_j\) gamma of shape \(\lfloor jt\rfloor\), rate \(j\). Its mean tends to \(t\) and variance tends to zero. Strong continuity and boundedness on \(H\) yield \(R_j^{\lfloor jt\rfloor}f\to T(t)f\) in \(H\). The closed set \(K_{h_*}\) is invariant under every such approximation, hence under \(T(t)\). Scaling gives weighted contractivity with \(g_*=1/h_*\).

Necessity also proves \(h_*\) is the least bounded invariant inverse weight among \(h\ge1\). Its essential infimum is one (otherwise rescale downward). Therefore \(\|h_*\|_\infty=D\) and \(\|g_*\|_\infty\|1/g_*\|_\infty=D\). Normalizing every other admissible inverse weight to essential infimum one gives a norm equal to its distortion, and by leastness at least \(D\). The optimum is attained.

The source form directly determines each \(R_jf\) by the unique variational solution \(a(u,v)+j\langle u,v\rangle=j\langle f,v\rangle\). Thus the criterion uses countably many resolvents, finitely many indices per iteration, not an already known weight. It is not a finite numerical algorithm for arbitrary measure spaces. On finite counting measure the envelopes are matrix absolute values; on finite measure spaces for positive \(T\) they are ordinary positive resolvents. All other source clauses and the prior external refutation of universal weight existence are distinguished in the note.

Research led by OpenAI Dot; an independent OpenAI Dot mathematical reviewer checked the proof.

## Related Work
The OPSO problem list already describes fixed-weight order-ball invariance, via Ouhabaz (1996), and positive subeigenfunction criteria. The iteration is a weight-free criterion and constructs the least inverse weight. TrueTuring has a prior exact P9/P22 counterexample, which is not a new claim.
