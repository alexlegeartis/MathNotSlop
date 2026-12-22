# Ancestral Fluctuations for Discrete Moran Models (2009)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original questions

Huillet and Möhle first establish an Ornstein–Uhlenbeck limit for their discrete ancestral Moran chain with a finite third moment. They ask whether it:

> remains valid if this technical condition is replaced by the weaker condition \(p''(0+)>-\infty\).

[Remark 2 following Theorem 4.1 (p. 881)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F1B7338C177F8D382449A93047F327EE/S0021900200005921a.pdf/div-class-title-duality-and-asymptotics-for-a-class-of-nonneutral-discrete-moran-models-div.pdf#page=16). In the stationary setting, the authors describe their proposed convergence of the centered and scaled count in these words:

> weakly converges to the normal law

[Conjecture 5.1 (p. 889)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F1B7338C177F8D382449A93047F327EE/S0021900200005921a.pdf/div-class-title-duality-and-asymptotics-for-a-class-of-nonneutral-discrete-moran-models-div.pdf#page=24). For the infinite-mean power bias \(p(x)=x^\gamma\), the authors ask to:

> find a nondegenerate weak limiting law

[Example 6.4 (p. 892)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F1B7338C177F8D382449A93047F327EE/S0021900200005921a.pdf/div-class-title-duality-and-asymptotics-for-a-class-of-nonneutral-discrete-moran-models-div.pdf#page=27).

**Model.** In the forward chain \(X\) on \(\{0,\ldots,N\}\), from \(i\) the upward probability is \((1-i/N)p(i/N)\) and downward probability \((i/N)(1-p(i/N))\); use the ancestral dual \(Y\) of Theorem 3.1, and its stationary distribution on positive states from equations (5.6)–(5.7) when \(p(1)=1\). Complete monotonicity and \(p(0)=0\) give \(p(x)=1-\mathbb E(1-x)^\eta\) for an integer \(\eta\ge0\), by their Lemma 2.1 / Theorem 3.1. In the stationary questions \(p(1)=1\) entails \(\eta\ge1\). In the functional statement one may allow \(\eta=0\) as in original Theorem 4.1. From their Lemma 2.2 (and its remark) the jump \(\Delta=Y_{r+1}-i\) given \(Y_r=i\) admits an independent draw \(\eta\) from this fixed distribution in each kernel, after which \(|\Delta|\le\eta+1\). Their proof p.880 explicitly uses this bound and a third moment.

## Functional OU under only finite second moment

Assume \(m=p'(0+)=\mathbb E\eta>1\), \(p''(0+)=-\mathbb E[\eta(\eta-1)]>-\infty\). Put \(\alpha=1-1/m\), \(\lambda=m-1\), \(\sigma^2=-\alpha(1-\alpha)^2p''(0+)>0\). Write \(V_N(t)=(Y_{\lfloor Nt\rfloor}-\alpha N)/\sqrt N\), state \(x=(i-\alpha N)/\sqrt N\), \(u=i/N\), \(s=N-i\), \(p_1=p(1/N)\), \(p_2=p(2/N)\). The hypothesis gives the second-order Taylor expansion at 0; also direct by the offspring representation and dominated convergence applied to \(p''\) on a right neighbourhood.

The exact conditional moment formulas (4.1)–(4.2) simplify to
\[
 b_N(i):=\mathbb E_i\Delta=u[(s+1)p_1-1],\qquad
 a_N(i):=\mathbb E_i\Delta^2=u-u(s+1)p_1+u(s+1)s(2p_1-p_2).
\]
Here \(Np_1=m+O(N^{-1})\) and \(N^2(2p_1-p_2)=-p''(0+)+o(1)\). For \(x\) in a fixed compact set this gives, uniformly therein,
\[
 \sqrt N b_N(i)=-\lambda x+o(1),\qquad a_N(i)=\sigma^2+o(1).
\]
Indeed \(b_N=m u(\alpha-u)+O(N^{-1})\); the first two terms of \(a_N\) cancel at \(u=\alpha\), since \(m(1-\alpha)=1\). No third moment is used in this step.

Let \(T_N\) act on \(V_N\)'s discrete one-step chain, and \(A_N=N(T_N-I)\). For \(f\in C_c^\infty(\mathbb R)\), write the Taylor remainder after second order as \(r(x,h)\), with
\[
 |r(x,h)|\le \tfrac12 h^2\omega_{f''}(|h|),
 \quad \omega_{f''}(r)=\sup_{|x-y|\le r}|f''(x)-f''(y)|.
\]
It follows from the uniform domination by \(\eta+1\) that
\[
 \sup_i N\,\mathbb E_i|r(x,\Delta/\sqrt N)|
 \le\tfrac12\mathbb E[(\eta+1)^2\omega_{f''}((\eta+1)/\sqrt N)]\to0,
\]
by dominated convergence: \(\omega\) is bounded by \(2\|f''\|_\infty\), tends to zero at zero, and \(\mathbb E(\eta+1)^2<\infty\). Thus globally over the lattice \(A_N f\to Af=-\lambda x f'+\frac{\sigma^2}{2}f''\) uniformly: the remaining derivatives have compact support. This replaces the uniform generator estimate for which the source used a third moment. Its concluding semigroup/core argument (Ethier–Kurtz, Theorem 6.5 p.31, Corollary 8.9 p.233; \(C_c^\infty\) core by Theorem 2.1 p.371; discrete semigroups \((T_N)^{\lfloor Nt\rfloor}\), same grids and initial-law assumption) applies unchanged. Hence the full functional weak convergence in D space holds to \(dV_t=-\lambda V_t\,dt+\sigma\,dB_t\) under exactly the weaker assumption asked. 

## Full stationary CLT

Under Conjecture 5.1 assume in addition \(p(1)=1\). Define \(D_N=N-Z_N\), \(h(x)=x(1-p(x))/((1-x)p(x))\), \(r_{N,0}=1\), \(r_{N,j}=\prod_{k=1}^j h(k/N)\), and \(\beta=1/m\). The extinction and stationary duality identities (5.1), (5.2), and (5.7) give
\[
\beta_{N,j}=\frac{\mathbb E(D_N)_j}{(N)_j}
=\frac{\sum_{\ell=j}^{N-1} r_{N,\ell}}{\sum_{\ell=0}^{N-1}r_{N,\ell}},
\]
with falling factorials. At zero \(h(x)=\beta+O(x)\), and at one \(h(1-)=\mathbb P(\eta=1)<1\); in the interior \(p(x)>x\), so \(q:=\sup_{(0,1)}h(x)<1\). There is \(C<\infty\) such that \(|h(x)-\beta|\le Cx\) throughout \((0,1)\). Telescoping the product factors yields \(|r_{N,\ell}-\beta^\ell|\le C q^{\ell-1}\ell(\ell+1)/(2N)\) for \(1\le\ell<N\). Summing and bounding the omitted geometric tail gives \(\beta_{N,j}=\beta^j+O(N^{-1})\) for \(j=1,2\). Thus \(\mathbb EZ_N=\alpha N+O(1)\), and
\[
 \operatorname{Var}Z_N=N(\beta_{N,1}-\beta_{N,2})+
 N^2(\beta_{N,2}-\beta_{N,1}^2)=O(N).
\]
Consequently the laws \(\nu_N\) of \((Z_N-\alpha N)/\sqrt N\) have uniformly bounded second moments and are tight. From any convergent subsequence, with weak limit \(\nu\), the global generator convergence and stationarity imply
\[
 \int A f\,d\nu=\lim_N \int A_N f\,d\nu_N=0
 \qquad(f\in C_c^\infty).
\]
Here \(Af\) is bounded continuous. By Fatou/Portmanteau \(\nu\) has finite second moment. Use \(f(x)=e^{itx}\chi(x/R)\) with smooth compactly supported \(\chi\) equal to 1 near 0; real and imaginary parts are admissible. For \(R\ge1\), the first derivative and second derivative are uniformly bounded, hence \(A f\) is dominated by \(C_t(1+|x|)\). By dominated convergence the limiting equation for \(\varphi(t)=\int e^{itx}\nu(dx)\) is
\[
 \lambda t\varphi'(t)+\tfrac12\sigma^2t^2\varphi(t)=0.
\]
Use \(\varphi(0)=1\) and solve on the two half-lines to obtain \(\varphi(t)=\exp[-\sigma^2t^2/(4\lambda)]\) and \(\sigma^2/(2\lambda)=\tau^2\). Every subsequential limit is this same normal law, proving the conjecture. This is equivalent to using uniqueness of the OU invariant measure after the functional argument, but does not require a separate stationary process convergence/interchange of infinite time limits. Kämmerle 1989 computed the two-type example; Huillet–Möhle already establish the WLLN (Prop. 5.1), mean/variance (Lemma 5.3), the OU functional limit with one stronger moment, and explicit Gaussian special cases. In particular with finite third moment the stationary convergence follows by standard tightness and OU invariant-law uniqueness. The genuine missing finite-second step is the uniform Taylor truncation above. Subsequence, stationarity, and the OU uniqueness argument are standard.

## Heavy-tailed Example 6.4 and general regular variation

Suppose \(p(1)=1\), and \(p\) is regularly varying at zero of index \(\gamma\in[0,1)\): \(p(cx)/p(x)\to c^\gamma\) for every \(c>0\). In particular \(p(x)=x^\gamma\), \(0<\gamma<1\), is their Example 6.4. Let \(D_N=N-Z_N\) and \(a_N=1/p(1/N)\). Then
\[
 \frac{D_N}{a_N}\Rightarrow U_{1-\gamma},\qquad
 \mathbb E U_{1-\gamma}^j=(j!)^{1-\gamma}\quad(j\ge0),
\]
with convergence of every fixed nonnegative real moment. \(U_c\) is the Urbanik law with Mellin transform \(\mathbb E[U_c^{\,z}]=\Gamma(1+z)^c\) for \(\Re z>-1\), from Berg–López §1 (arXiv:1310.0252; J. Approx. Theory 195 (2015), 109–121), and in particular is nondegenerate since its variance is \(2^c-1>0\). For power \(p=x^\gamma\) this is exactly \((N-Z_N)/N^\gamma\). An equivalent identification, not relying on the named law, is the moment generating function \(\sum_{j\ge0} t^j/(j!)^\gamma\), entire if \(\gamma>0\); for \(\gamma=0\) it identifies the ordinary exponential law on \(t<1\).

Write \(h(x)=x(1-p(x))/((1-x)p(x))\), \(r_{N,0}=1\), \(r_{N,j}=\prod_{k=1}^j h(k/N)\). Their (5.1)–(5.2) and (5.7) give, with \((y)_j=y(y-1)\cdots(y-j+1)\),
\[
 \beta_{N,j}:=P_j(X\ {\rm ever\ hits\ }0)
 =\frac{\sum_{\ell=j}^{N-1}r_{N,\ell}}{\sum_{\ell=0}^{N-1}r_{N,\ell}}
 =\frac{\mathbb E(D_N)_j}{(N)_j}.
\]
The representation \(p(x)=1-\mathbb E(1-x)^\eta\), \(\eta\ge1\), and regular variation of index \(<1\) give \(p'(0+)=\infty\), since concavity and a finite derivative would imply asymptotic \(m x\), index one. Thus \(h(0+)=0\). For \(x\uparrow1\) the endpoint limit is \(\mathbb P(\eta=1)<1\) by bounded convergence on \((1-p(x))/(1-x)=\mathbb E[(1-x)^{\eta-1}]\). On \(0<x<1\), \(p(x)>x\) since \(P(\eta>1)>0\), so \(h(x)<1\). Consequently \(q:=\sup_{0<x<1}h(x)<1\) by continuity on the compact closure with these limits. For the specific power bias this is also immediate from the concave secant bound \(h(x)\le\gamma\).

For every fixed \(j\ge1\), the denominator is \(1+O(h(1/N))\) by summing a geometric tail; the numerator is \(r_{N,j}(1+O(h((j+1)/N)))\) with implied constant depending only on \(q\). Thus \(\beta_{N,j}\sim r_{N,j}\). Now \(h(k/N)/h(1/N)\to k^{1-\gamma}\) for fixed \(k\), and \(N h(1/N)\sim a_N\). Hence
\[
 a_N^{-j}\mathbb E(D_N)_j\to(j!)^{1-\gamma}.
\]
Since \(a_N\to\infty\), ordinary moments of \(D_N/a_N\) have the same limits by expansion into falling factorials (lower powers of \(a_N\) vanish). The first moment gives tightness. For each integer \(j\), the bounded \((j+1)\)st moments imply uniform integrability of \(j\)th powers, so all moments pass to any subsequential limit. The limit has a positive exponential moment because \(\sum_{j\ge0}t^j (j!)^{1-\gamma}/j!\) converges for \(0<t<1\), and monotone convergence yields its value as the moment generating function. Hence the moments determine a unique probability law. Tightness implies convergence of the entire sequence, and for every fixed positive real \(r\) a uniform higher integer moment extends the same uniform-integrability argument. This answers Example 6.4 and extends to regular variation.

## Related Work

Huillet and Möhle [2009](https://doi.org/10.1239/jap/1253279856) prove the functional limit with a third moment and give the duality identities used here. They also identify Gaussian special cases in §6. The finite-second-moment step is the uniform Taylor remainder bound. For the deficit limit we use their exact extinction formula and show that its first term fixes the scaling and every limiting moment. [Cordero and Möhle](https://arxiv.org/abs/1805.04371) study stationary block-count laws for Moran and Λ-Wright–Fisher models with mutation and selection; our conclusions concern the nonlinear discrete bias class of the original question. [Berg and López, §1](https://arxiv.org/abs/1310.0252) give the Mellin transform and moments of the already known Urbanik semigroup; the present result identifies it as the stationary deficit law.

## AI Usage

OpenAI Dot developed the finite-moment generator estimate, the stationary characteristic-function argument, and the extinction-probability asymptotics identifying the Urbanik limit.

## AI Reviewers

A separate OpenAI Dot agent checked the finite-moment generator and the Urbanik limit, and proposed the direct duality argument for tightness.
