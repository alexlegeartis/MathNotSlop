# Degree-dependent conductances can speed up a Galton–Watson walk (2011)

## Original question

In the supercritical leafless Galton–Watson model of Gantert, Müller, Popov and Vachkovskaia, a vertex's index is its degree minus one. Conditional on the tree, edge conductances are independent and their laws can vary with the two endpoint indices. The walk chooses edges with probability proportional to conductance. The original paper proves slowdown if all degree classes share a common conductance mean, then asks whether the result extends to unequal means with finite aggregate mean:

> This amounts to proving that
> \[
> \operatorname{Cov}\left(\xi_0,\frac{C(T_0^*)}{C(T)}\right)\ge0.
> \]
>
> [Gantert, Müller, Popov and Vachkovskaia, §6, Question 1, p. 26 (2011 preprint)](https://arxiv.org/pdf/1101.2769v1#page=26).

## Counterexample with conductances 1 and 2

**Theorem 1.** With offspring \(p_2=p_{20}=1/2\), assign conductance \(2\) to edges whose endpoints both have degree \(21\), and \(1\) otherwise. Then \(v-v_{\mathrm{SRW}}\ge1/105\) on this same tree law.

Use the unweighted augmented Galton–Watson law from the source: join the roots of two independent ordinary trees by \(e_0\), the distinguished edge. The endpoint indices \(K,M\) are independent with law \(p\). Put \(C_i=C(T_i^*)\) for the effective conductance through branch \(i\), including its first edge, and let \(R=C_0/\sum_{i=0}^K C_i\). The unweighted augmented law, rather than the conductance-tilted stationary law, gives exchangeable branches conditional on \(K\). Their shares sum to \(1\), so \(\mathbb E[R\mid K=k]=1/(k+1)\).

Equations (4.3) and (4.9) of the original paper give
\[
v=1-\frac{2}{\gamma}\mathbb E[\xi_0R]
 =v_{\mathrm{SRW}}-\frac{2}{\gamma}\operatorname{Cov}(\xi_0,R),
 \qquad \gamma=\mathbb E\xi_0,\qquad
 v_{\mathrm{SRW}}=1-2\mathbb E R .
\]

Let \(H=\{K=M=20\}\). On \(H\), each of the twenty nondistinguished branches has conductance at least \(1/2\), since below its initial edge (of conductance at least \(1\)) it contains an infinite full binary subtree of conductance at least \(1\). The unit-weight binary resistance is \(\sum_{j\ge1}2^{-j}=1\); use Rayleigh monotonicity and the series law. As \(C_0\le\xi_0=2\), the parallel law gives \(R\le1/6\) on \(H\).

Also \(\mathbb E R=\frac12(1/3+1/21)=4/21\), \(\Pr(H)=1/4\), \(\xi_0=1+\mathbf1_H\), and \(\gamma=5/4\). Therefore
\[
\operatorname{Cov}(\xi_0,R)
 =\tfrac14\bigl(\mathbb E[R\mid H]-4/21\bigr)
 \le -1/168.
\]
The speed improvement is at least \(1/105\) by the speed comparison.

## Sharp additive contrast

**Theorem 2.** There is a sequence of finite-support offspring laws and bounded positive conductance assignments for which \(v_{\mathrm{SRW}}\to0\) and \(v\to1\), so the supremum of \(v-v_{\mathrm{SRW}}\) over these models is \(1\).

For each integer \(n\ge8\), set \(p_1=1-1/n\), \(p_{n^3}=1/n\), and call index \(n^3\) high. Set high–high conductances to \(A=n^4\) and all others to \(1\). Then \(v_{\mathrm{SRW}}=(n^3-1)/(n(n^3+1))\le1/n\). Let \(H\) be the event that both endpoints of the distinguished edge are high.

Conditional on \(H\), the ordinary tree on the first root's side is an ordinary Galton–Watson tree conditional on a high root. Let \(s_\ell\) be the conditional probability of a height-\(\ell\) full \(n\)-ary high subtree rooted there. Then \(s_0=1\) and
\[
s_{\ell+1}=\Pr\{\operatorname{Bin}(n^3,s_\ell/n)\ge n\}.
\]
If \(s_\ell\ge1-1/n\), the binomial mean \(\mu\) is at least \(n(n-1)\), so \(n\le\mu/2\) and a Chernoff bound gives \(\Pr(B<n)\le e^{-\mu/8}\le1/n\). Thus the bound holds at every height. The events decrease and a finitely branching tree of finite subtree choices gives a compatible infinite subtree on their intersection.

On this event the effective conductance through nondistinguished branches is at least \(A(n-1)\): the full \(n\)-ary subtree with each edge of conductance \(A\) has resistance \(A^{-1}\sum_{j\ge1}n^{-j}\). Since \(C_0\le A\) on \(H\), the share satisfies \(R\le1/n\) on the subtree event. Outside it \(R\le1\), so \(\mathbb E[R\mid H]\le2/n\). As \(\gamma=1+(A-1)/n^2\ge n^2\) and \(\Pr(H)A\le\gamma\),
\[
\frac{\mathbb E[\xi_0R]}{\gamma}
 \le \frac2n+\frac1{n^2},\qquad
v\ge1-4/n-2/n^2 .
\]
Every step changes distance by at most one. This proves sharpness of the supremum; it does not assert uniform degree or conductance bounds along the family.

## Related Work

The augmented tree and the exact speed comparison are from [Gantert et al. (2011/2012), §2 and Theorems 4.1 and 4.4](https://arxiv.org/abs/1101.2769). Within each degree class their conductance-share correlation is nonnegative. Our heavy class has a smaller share than the overall average, so the unconditional sign can reverse. The simple-walk formula is due to Lyons, Pemantle and Peres (1995), Theorem 3.2. Glatzel and Nagel analyze [vanishing conductances, §2](https://arxiv.org/abs/2011.10519) and [fluctuations for i.i.d. elliptic conductances, Theorems 2.1–2.2](https://arxiv.org/abs/2410.08768); Glatzel's [2025 dissertation](https://eldorado.tu-dortmund.de/items/08a2f735-cb93-43ae-b91f-fb68a6d805db) collects these directions. Neither the equal-mean theorem nor the separate i.i.d. slowdown question on general unimodular graphs is addressed by this counterexample.

## AI Usage

OpenAI Dot developed the counterexample by comparing the distinguished branch with the other branches, then used a height recursion for the high-degree subtree to obtain the sharp limiting contrast.

## AI Reviewers

A separate OpenAI Dot research agent checked the original question's hypotheses, the augmented measure and both proofs, including the covariance constants and binomial induction.
