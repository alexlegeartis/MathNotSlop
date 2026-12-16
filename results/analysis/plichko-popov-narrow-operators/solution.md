# Narrowness of Hilbert-strictly singular operators on \(L_p\) (1990)

**Alexey Kravatskiy**

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

An operator \(T:L_p[0,1]\to X\) is \(\ell_2\)-strictly singular if it is not bounded below on any closed copy of \(\ell_2\). It is narrow if, for each measurable \(A\) and every \(\varepsilon>0\), there is a real sign \(f\) with \(f^2=1_A\), \(\int f=0\) and \(\|Tf\|<\varepsilon\). Plichko and Popov posed the question in 1990, in §9, Question 3 of *Symmetric function spaces on atomless probability spaces*, as cited by [Flores and Ruiz](https://doi.org/10.1023/A:1026211909760). Popov's [2011 restatement, Problem 4.9, p.306](https://www.impan.pl/shop/publication/transaction/download/product/86683?download.pdf=#page=8) says:

> Is every \(\ell_2\)-singular operator \(T\in\mathcal L(L_p,X)\) narrow for every Banach space \(X\)?

The restatement specifies \(1\le p<\infty\), \(p\ne2\). We prove the assertion for the full finite-\(p\) range as in [Randrianantoanina's 2016 Problem 1.6(b)](https://arxiv.org/pdf/1604.02710v1#page=5).

## Theorem and proof

**Theorem.** For \(1\le p<\infty\) and any Banach space \(X\), every bounded \(\ell_2\)-strictly singular \(T:L_p[0,1]\to X\) is narrow. This holds over both scalar fields, with real test signs.

First take real scalars. Fix a positive-measure set \(A\); the null case is immediate. Work with the normalized probability on \(A\) and let \(T_A\) be zero extension followed by \(T\). This extension scales the norm by \(|A|^{1/p}\), so \(T_A\) remains bounded and \(\ell_2\)-strictly singular.

Use independent Rademacher variables \(R_i\) on \(A\), obtained by dyadic splitting. For any finite unit vector \(a\in\ell_2\), \(U=\sum_i a_i R_i\) has a symmetric law and variance one, and \(\mathbb E_A e^{tU}=\prod_i\cosh(ta_i)\le e^{t^2/2}\). Consequently \(\mathbb P_A(|U|>x)\le2e^{-x^2/2}\) and \(\|U\|_p\) is bounded uniformly in \(a\). Thus \(D:a\mapsto\sum_i a_iR_i\) extends boundedly from \(\ell_2\) into \(L_p(A)\).

Fix \(N\) and \(h=N^{-1/4}\). Choose finite unit vectors \(a^{(j)}\), \(1\le j\le N\), each supported on a coordinate block after all previous ones, and set \(U_j=D(a^{(j)})\). At the \(j\)-th choice let \(W_i=h\sum_{k\le i}U_k\) for \(i<j\), with \(W_0=0\), and let \(B_j=\{\max_{i<j}|W_i|\le1\}\). The map \(J_j(a)=1_{B_j}D(a)\) on the unused Hilbert tail is bounded. If \(T_AJ_j\) were bounded below on a closed infinite-dimensional subspace \(M\), then so would \(J_j|_M\), and \(T_A\) would be bounded below on the closed copy \(J_j(M)\) of \(\ell_2\). Thus we can choose a unit vector on the tail with arbitrarily small composed image. Approximate by a finite-support vector and renormalize so that
\[
  \|T_A(1_{B_j}U_j)\|\le N^{-2}.
\]
The coefficients are deterministic, so the resulting \(U_j\)'s are independent and symmetric. The stopped sum \(S_N=h\sum_{j\le N}1_{B_j}U_j\) satisfies \(\|T_A S_N\|\le h/N\).

Let \(\tau\) be the first \(j\le N\) with \(|W_j|>1\), or \(\infty\) if there is no exit. On exit, \(S_N=W_\tau\); otherwise \(S_N=W_N\). Set \(f_N=\operatorname{sgn}(W_\tau)\) on exit. Joint sign reversal exchanges the two exit signs without changing the exit time. Split the no-exit event into two equal-measure parts and assign opposite signs. The resulting sign has integral zero and
\[
   |S_N-f_N|\le h\max_{j\le N}|U_j|+2\,1_{\{\tau=\infty\}}.
\]
The maximum has \(L_p\)-norm at most \(\sqrt{2\log(2N)}+C_p\) by the tail union bound, so the first term tends to zero in \(L_p\).

Divide the indices into \(\lfloor N/L\rfloor\) full consecutive blocks of length \(L=\lceil16/h^2\rceil\). For a block, its displacement \(V=h\sum U_j\) has \(\mathbb E_A V^2=h^2L\ge16\) and \(\mathbb E_A V^4\le3(\mathbb E_A V^2)^2\) by the fourth-moment formula for independent Rademacher sums. Cauchy–Schwarz gives
\[
     \mathbb P_A(|V|>2)\ge
     \frac{(\mathbb E_A V^2-4)^2}{\mathbb E_A V^4}\ge 3/16 .
\]
On no exit, both endpoints of every block lie in \([-1,1]\), so all these independent displacements have absolute value at most \(2\). Accordingly \(\mathbb P_A(\tau=\infty)\le(13/16)^{\lfloor N/L\rfloor}\to0\). This proves \(\|S_N-f_N\|_p\to0\) and hence \(\|T_Af_N\|\to0\). Extend \(f_N\) by zero.

**Complex scalars.** A complex strictly singular operator \(B:H_{\mathbb C}\to X\) restricts to a real strictly singular operator on the real form \(H\) of its Hilbert domain. Otherwise \(B\) has a lower bound \(c>0\) on a closed infinite-dimensional real subspace \(M\). On \(M_{\mathbb C}\) both \(B\) and \(\bar B(z)=\overline{B(\bar z)}\), valued in the conjugate space, are complex strictly singular. A strictly singular map on Hilbert has arbitrarily small norm on an infinite-dimensional closed subspace: choose orthonormal \(v_j\) with \(\|Bv_j\|<\delta2^{-j}\) in successive orthogonal complements and use Cauchy–Schwarz. Iterate to find a common subspace for the two maps. But for \(z=u+iv\), \(u,v\in M\), both \(\|Bu\|\) and \(\|Bv\|\) are bounded above by \(\max(\|Bz\|,\|\bar Bz\|)\). That maximum is therefore at least \(c\|z\|/\sqrt2\), a contradiction. In the proof above, extend \(J_j\) linearly to complex coefficients (bounding real and imaginary parts separately) and apply this fact to \(T_AJ_j\). The selected coefficient vectors, and hence the signs, can still be real.

## Related Work

[Flores–Ruiz, Theorem 1.1 (2003)](https://doi.org/10.1023/A:1026211909760) assumes a regular operator into an order-continuous Banach lattice. [Mykhaylyuk–Popov–Randrianantoanina–Schechtman, Theorem B (2014)](https://doi.org/10.1007/s11856-014-0012-8) assumes an unconditional basis in the target. Their [proof](https://arxiv.org/pdf/1211.4854v1#page=14) also uses stopped sums, using unconditionality to bound the stopped image. Here we choose each fresh Rademacher direction *after* its predictable mask is known and bound the masked image directly. [Huang–Pliev–Sukochev, Corollary 1.2 and Theorem 3.1 (2022)](https://doi.org/10.1007/s00009-022-02118-y) allows Schatten targets or targets with unconditional finite-dimensional decompositions, and discusses the \(p=1\) endpoint of the unconditional-basis result. 

[Gutnova–Deunezev–Pliev, Theorem 1.1 (2026), p.41](https://www.mathnet.ru/links/d10bfad09d8aae8d0e14ec1adee42810/vmj1008.pdf#page=2) proves narrowness for every bounded map \(E(Z)\to Y\) from a Köthe–Bochner space when the scalar space \(E\) has absolutely continuous norm and \(\operatorname{dens}E(B)>\operatorname{dens}Y\) for each positive-measure \(B\). Lebesgue \(L_p(B)\) is separable, so this strict inequality fails for every nonzero Banach target. [Krasikova–Popov–Randrianantoanina, Theorem 4.2 and Corollary 4.3(c) (2026)](https://arxiv.org/pdf/2611.08960v1#page=8) treat **regular** maps between Köthe–Banach lattices under an indicator-norm comparison, including the example \(L_{p_1}(L_{p_2})\to L_{r_1}(L_{r_2})\) when \(\max(p_1,p_2)<\min(r_1,r_2)\). These results do not give the arbitrary-target implication for Lebesgue \(L_p\). The present theorem does not address [the different local non-embedding question](https://arxiv.org/pdf/1211.4854v1#page=3).

## AI Usage

The proof was developed and written with OpenAI Dot (GPT-6.3 Astra, Max reasoning).

## AI Reviewers

An independent OpenAI Dot proof check covered the real stopped-block construction, including selection, the norm estimates, and the sign completion.
