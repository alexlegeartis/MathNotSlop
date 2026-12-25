# The question

Let $(X_i)$ be independent identically distributed real random variables of mean zero and variance one, $S_n=\sum_{i=1}^nX_i$, and $U_n=S_n/\sqrt n$. Giuliano Antonini [Giuliano Antonini, 2000, p. 120](https://media.accademiaxl.it/memorie/S5-VXXIV-P1-2-2000/Antonini111-120.pdf#page=10) asks whether the conclusions of her Theorems 2 and 3 hold without assumptions on the third moment or characteristic function. Theorem 2 gives both a half-line bound and a bound weighted by the Lebesgue measure of a bounded Borel set; Theorem 3 gives the half-line bound. Write 

$$
\Delta_{p,q}(A,B)=\operatorname{Cov}(\mathbf1_A(U_p),\mathbf1_B(U_q)),\qquad 1\le p\le q.
$$

 The unweighted conclusion is already known: Dembo, Kagan and Shepp [Dembo, Kagan and Shepp, 2001](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/2001/2001-25.html), with the later generalization [Bryc, Dembo and Kagan, 2005](https://doi.org/10.1137/S0040585X97980968), prove that maximal correlation of the partial sums is $\sqrt{p/q}$. Therefore, for arbitrary Borel sets, 

$$
|\Delta_{p,q}(A,B)|\le\frac14\sqrt{p/q}.
$$

 This settles the half-line conclusion even without the extra assumptions. It does not imply the weighted factor $\operatorname{Leb}(B)$ in the second clause of Theorem 2.

**Theorem 1**. There exists a finite constant $C$ such that 

$$
|\Delta_{p,q}(A,B)|\le C\operatorname{Leb}(B)\sqrt{p/q}
$$

 for every $1\le p\le q$ and Borel sets $A,B$ with $B$ bounded if and only if $X_1$ has a bounded density. The same bound for all $1\le p\le q$ with $q\ge q_0$ for some finite $q_0$ holds if and only if some convolution power of the law of $X_1$ has a bounded density.

# Necessity

Let $\mu$ be the law of $U_q$ at any fixed $p=q$ for which the bound holds. Taking $A=B$ gives 

$$
\mu(B)(1-\mu(B))\le C\operatorname{Leb}(B).
$$

 Since the variance is one, $\mu$ has no atom of mass one. Singleton tests now exclude all other atoms. A nonatomic measure permits division of any bounded Borel set into subsets of mass at most $1/2$. Applying the inequality to each subset and summing gives $\mu(B)\le2C\operatorname{Leb}(B)$. By exhaustion this extends to all Borel sets, and $\mu$ has density bounded by $2C$. For the full bound take $q=1$; for the eventual bound take any $q\ge q_0$, and rescale $U_q$ to obtain the requisite convolution power. A symmetric random sign already gives a counterexample to the universal weighted bound: $p=q=1$, $A=B=\{1\}$ gives covariance $1/4$ and zero Lebesgue measure.

# Sufficiency

Suppose the law of $S_r$ has bounded density for some integer $r\ge1$. Let $\phi$ be the characteristic function of $X_1$. Plancherel gives $\int|\phi(t)|^{2r}dt<\infty$ because a bounded probability density is in $L^2$. Riemann--Lebesgue for the density of $S_r$ implies $\phi(t)\to0$ as $|t|\to\infty$. Also $|\phi(t)|<1$ for every $t\ne0$: otherwise $X_1$ is supported on a translated lattice and so is $S_r$, contradicting absolute continuity. Thus outside any sufficiently small interval $[-\delta,\delta]$, $|\phi|\le\rho<1$. Near zero the finite variance gives $|\phi(t)|\le e^{-ct^2}$ for some $c>0$.

For $m\ge 2r$ Fourier inversion supplies the bounded density $f_m$ of $S_m$. Splitting into the two Fourier regions gives 

$$
\|f_m\|_\infty\le C_1m^{-1/2},
$$

 

$$
\sup_y|f_m(y-s)-f_m(y-s')|\le C_2|s-s'|/m+C_3\rho^{m-2r}.
$$

 Indeed, near zero use $|e^{its}-e^{its'}|\le |t||s-s'|$ and integrate $|t|e^{-cmt^2}$, and outside use the bound $2$ and factor out $\rho^{m-2r}$ from the integrable power $|\phi|^{2r}$. The density bound follows from the same split without the difference factor.

Now let $q\ge4r$, $p\le q/2$, and $m=q-p$. Conditional on $S_p=s$, membership of $U_q$ in $B$ has probability $g(s)=\int_{\sqrt q B} f_m(y-s)dy$. For an independent copy $S'_p$, 

$$
\Delta_{p,q}(A,B)=\mathbb E[\mathbf1_A(U_p)(g(S_p)-g(S'_p))].
$$

 By the preceding bound and $\mathbb E|S_p-S'_p|\le\sqrt{2p}$, 

$$
|\Delta_{p,q}(A,B)|\le \operatorname{Leb}(B)\sqrt q
 (C_2\sqrt{2p}/m+C_3\rho^{m-2r})
 \le C\operatorname{Leb}(B)\sqrt{p/q}.
$$

 The last step uses $m\ge q/2$, $p\ge1$, and exponential decay. If $p>q/2$, the covariance magnitude is at most $\Pr(U_q\in B)$, itself at most $C\operatorname{Leb}(B)$ by $\|f_q\|_\infty\le C_1/\sqrt q$. Since $\sqrt{p/q}>1/\sqrt2$ this gives the same estimate.

This proves the eventual assertion. If $X_1$ has bounded density, take $r=1$: the finite remaining cases $q<4$ follow from $\|f_q\|_\infty\le\|f_1\|_\infty$ by convolution. Necessity and sufficiency prove both equivalences.

# Conclusion

The unweighted part of the 2000 question is a consequence of the subsequent maximal-correlation literature. The new criterion concerns the measure-weighted bound, sharp with respect to the density assumption: the original Fourier moment hypothesis is unnecessary, but bounded density cannot be dropped. The statement includes equality of the indices, as in the original setting.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the exact criterion, checked the original question and the subsequent maximal-correlation literature, and prepared the proof.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the source scope, necessity, Fourier bounds and both regimes of indices. No external or formal verification is claimed.
