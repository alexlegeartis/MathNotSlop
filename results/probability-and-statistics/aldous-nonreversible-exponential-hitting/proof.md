# Original question

For a stationary start, Aldous considered the bound $$\sup_{s\ge0}\left|\mathbb P_\pi(\tau_A>s)
                  -e^{-s/\mathbb E_\pi\tau_A}\right|
  \le \psi\!\left(t_{\mathrm{mix}}/\mathbb E_\pi\tau_A\right)
  \tag{*}$$ with a universal function $\psi(\delta)$ tending to zero. His question asks for its optimal order (Aldous 2010, slide 8).

> “Prove a clean version of (\*). You may change left side to some other measure of distance between distributions”. *[Aldous, Open Problem 1, slide 8 (January 2010)](https://www.stat.berkeley.edu/~aldous/Talks/MChitting.pdf#page=8)*

Reversibility is not assumed in $(*)$; a reversible-chain bound is presented separately on the same slide.

# A sharp bound, including the entrance state

Let $P_t$ be the semigroup of an irreducible continuous-time Markov chain on a finite state space $\Omega$, with stationary law $\pi$. For a nonempty proper subset $A$, put $$\tau=\inf\{t\ge0:X_t\in A\},\qquad J=X_\tau,\qquad
 m=\mathbb E_\pi\tau .$$ Write $E_m$ for the exponential law of mean $m$, let $p=\mathcal L_\pi(J)$, and let $H=\mathcal L_\pi(\tau,J)$. Define $$d(t)=\max_{x\in\Omega}d_{\mathrm{TV}}(P_t(x,\cdot),\pi),\qquad
 D=\int_0^\infty d(t)\,dt,\qquad T=\inf\{t:d(t)\le1/4\}.$$ We use $d_{\mathrm{TV}}(\mu,\nu)=\sup_B|\mu(B)-\nu(B)|$.



**Theorem 1**. *The joint law satisfies $$d_{\mathrm{TV}}(H,E_m\otimes p)
 \le \min\{1,2D/m\}
 \le \min\{1,3T/m\}.$$ In particular, $(*)$ holds with $\psi(\delta)=\min(1,3\delta)$. No universal $o(\delta)$ bound holds, even for the tail error at $s=2m$.*



#### The reversed mean hitting function.

Let $Q$ be the generator and $Q^*,P_t^*$ its stationary reversal. Write $\tau^*$ for the reversed-chain hitting time and $u(x)=\mathbb E_x^*\tau^*$. Stationary reversal preserves survival, since it preserves the event of no visit to $A$ in a deterministic time window. Hence $\sum_x\pi(x)u(x)=m$. The first-jump equation gives $Q^*u=-1$ off $A$. On $A$, where $u=0$, the off-diagonal terms of $Q^*u$ are nonnegative. It follows that $g=1+Q^*u$ is nonnegative, supported on $A$, and has $\pi$-mean $1$. Integrating $\partial_t P_t^*u=P_t^*g-1$ gives $$u-m=\int_0^\infty(1-P_t^*g)\,dt .$$ The density $P_t^*g$ with respect to $\pi$ is that of $\nu P_t$, where $\nu(x)=\pi(x)g(x)$ is a probability law. Thus the probability $\mu(x)=\pi(x)u(x)/m$ obeys $$d_{\mathrm{TV}}(\mu,\pi)
 =\frac{1}{2m}\sum_x\pi(x)|u(x)-m|
 \le\frac{D}{m}.
 \tag{1}$$ All integrals are finite: the chain converges on a finite state space, and the geometric mixing estimate below bounds $D$.

#### A new initial law for equilibrium residuals.

Define a probability measure by $$H^{\mathrm e}(ds,\{a\})
   =\frac{1}{m}\mathbb P_\pi(\tau>s,J=a)\,ds,
 \qquad a\in A .$$ For a bounded nonnegative test $f$, changing $s=\tau-t$ along each path gives $$\int f\,dH^{\mathrm e}
   =\frac1m\int_0^\infty
      \mathbb E_\pi[1_{\{\tau>t\}} f(\tau-t,J)]\,dt .$$ By the Markov property the integrand is $\sum_x\mathbb P_\pi(\tau>t,X_t=x)\mathbb E_x f(\tau,J)$. Stationary reversal gives $\mathbb P_\pi(\tau>t,X_t=x)=\pi(x)\mathbb P_x^*(\tau^*>t)$. For example, the path reversal identity follows first on dense deterministic grids, using that jumps at deterministic endpoints have probability zero. Integrating the survivor marginal in $t$ gives $\pi(x)u(x)$. Hence $$H^{\mathrm e}=\mathcal L_\mu(\tau,J).
 \tag{2}$$ Applying the same hitting kernel $x\mapsto\mathcal L_x(\tau,J)$ to the two laws in (1) gives $d_{\mathrm{TV}}(H,H^{\mathrm e})\le D/m$.

#### From residuals to exponentials.

Put $\eta=H-H^{\mathrm e}$. For each $a\in A$ write $H_a$, $H_a^{\mathrm e}$, and $\eta_a$ for the corresponding time measures, and put $p_a=p(\{a\})$. A hat denotes a Laplace transform in time. For $\lambda>0$, tail integration gives $$m\lambda\,\widehat H_a^{\mathrm e}(\lambda)
   =p_a-\widehat H_a(\lambda).$$ Since $\widehat E_m(\lambda)=(1+m\lambda)^{-1}$, this is equivalent to $$\widehat H_a(\lambda)-p_a\widehat E_m(\lambda)
   =(1-\widehat E_m(\lambda))\widehat\eta_a(\lambda).$$ By uniqueness of the Laplace transform, $H-E_m\otimes p=\eta-E_m*\eta$, where convolution shifts time only and leaves the mark unchanged. An independent exponential shift contracts the total variation norm. The triangle inequality now gives $d_{\mathrm{TV}}(H,E_m\otimes p)\le2D/m$.

#### Mixing time and sharpness.

The total variation contraction coefficient of $P_t$ is at most $2d(t)$, so $d(t+s)\le2d(t)d(s)$. Also $d$ decreases. Induction gives $d(nT)\le2^{-n-1}$ for $n\ge1$. Integrating block by block gives $D\le3T/2$. At the threshold $1/(2e)$ the respective geometric series gives $D\le T(1+[2(e-1)]^{-1})<3T/2$.

For sharpness take a two-state chain refreshing at rate $1$ to $\pi_\varepsilon=(\varepsilon,1-\varepsilon)$, with $A$ the first state and $0<\varepsilon<1/2$. Then $$d(t)=(1-\varepsilon)e^{-t},\qquad
 T=\log(4(1-\varepsilon)),\qquad m=(1-\varepsilon)/\varepsilon .$$ The stationary survival probability is $(1-\varepsilon)e^{-\varepsilon t}$ for $t\ge0$. At $t=2m$ its difference from the exponential tail is $e^{-2}[(1-\varepsilon)e^{2\varepsilon}-1]\sim e^{-2}\varepsilon$, whereas $T/m\sim(\log 4)\varepsilon$. The lower bound therefore does not rely on the atom at time zero.

# Related Work

Aldous’s 1982 paper and its 1983 corrigendum are the earlier general-chain antecedent (Aldous 1982, 1983). As transcribed in Birkner’s Theorem 2.24, the upper bound in Aldous’s Theorem 1.4(a) is $15\delta(2+\log_+(1/\delta))$, at the threshold $1/(2e)$ (Birkner 2019). Aldous–Brown’s reversible bound uses the relaxation time instead of the mixing time (Aldous and Brown 1992); recent refinements by Berestycki–Hermon–Teyssier likewise assume reversibility (Berestycki, Hermon, and Teyssier 2026). Oliveira’s estimates also handle certain nonstationary starts, under a small early-hitting-probability hypothesis (Oliveira 2013, Theorem 3.1). The equilibrium transform is classical and is used by Peköz–Röllin in exponential approximation for discrete-time singleton hitting and return times (Peköz and Röllin 2011, sec. 3.2). Here (2) identifies the transform with a forward hitting law for an arbitrary target, allowing the joint total variation estimate without reversibility. The entrance state $X_\tau$ is not the starting state $X_0$ in Aldous’s separate Open Problem 2.

# AI Usage

OpenAI Dot developed the reversed mean-hitting-time identity, derived the entrance-marked residual law and total variation bound, computed the two-state sharpness example, and checked the original question and nearby literature.

# AI Reviewers

An independent OpenAI research agent checked the time reversal and Poisson identities, the marked residual-law calculation, the signed measure estimate, the constants and sharpness, and the historical scope.





Aldous, David. 1982. “Markov Chains with Almost Exponential Hitting Times.” *Stochastic Processes and Their Applications* 13 (3): 305–10. <https://doi.org/10.1016/0304-4149(82)90016-3>.





———. 1983. “Corrigenda: Markov Chains with Almost Exponential Hitting Times.” *Stochastic Processes and Their Applications* 14 (1): 107.





———. 2010. “Mixing Times and Hitting Times.” <https://www.stat.berkeley.edu/~aldous/Talks/MChitting.pdf#page=8>.





Aldous, David, and Mark Brown. 1992. “Inequalities for Rare Events in Time-Reversible Markov Chains, I.” In *Stochastic Inequalities*, 22:1–16. IMS Lecture Notes–Monograph Series. Institute of Mathematical Statistics.





Berestycki, Nathanaël, Jonathan Hermon, and Lucas Teyssier. 2026. “Stationary Hitting Times on Vertex-Transitive Graphs.” *arXiv:2601.03864*. <https://arxiv.org/abs/2601.03864>.





Birkner, Matthias. 2019. “Markovketten Und -Prozesse: Beispiele Und Anwendungen.” <https://www.staff.uni-mainz.de/birkner/Markovketten19/Markovketten_SS19.pdf#page=39>.





Oliveira, Roberto Imbuzeiro. 2013. “Mean Field Conditions for Coalescing Random Walks.” *Annals of Probability* 41 (5): 3420–61. <https://doi.org/10.1214/12-AOP813>.





Peköz, Erol A., and Adrian Röllin. 2011. “New Rates for Exponential Approximation and the Theorems of Rényi and Yaglom.” *Annals of Probability* 39 (2): 587–608. <https://doi.org/10.1214/10-AOP559>.




