# Original question

Aldous and Shkolnikov (Aldous and Shkolnikov 2013, sec. 6.1) ask: *What are the distributions of $N_b$ and $D_{ab}$ for the $0$-Wright-Fisher process?* This is Problem 1 in the 2012 preprint and Problem 6.1 on p. 16 of the published paper. Here $0<a<b<1$, $N_b$ counts the distinct allele frequencies that reach $b$, and $D_{ab}$ counts completed downcrossings from $b$ to $a$ summed over all alleles. A new downcrossing on a label requires a new visit to $b$. Allele labels are kept through time, even when the frequency ranking changes. We use the original time convention, with quadratic variation rate $x_i(1-x_i)$ for coordinate $i$.

# Finite formula and uniform error

Let $W_t$ be Kingman’s block-counting chain from infinity, with death rates $c_j=j(j-1)/2$ for $j\ge2$, and let $w_r(t)=\Pr(W_t=r)$. Choose $0<s<T$, integers $m,L\ge1$, and $\epsilon>0$ such that $a-\epsilon>0$ and $b+\epsilon<1$. Set $h=(T-s)/m$. Define a subprobability $\mathcal A$ on pairs of nonnegative integers by the following finite integration:

1.  Choose an initial number of labels $k\le L$ with weight $w_k(s)$ and initial vector with law $\operatorname{Dir}(1,\ldots,1)$ on its $k$-coordinate simplex.

2.  At each of the $m$ steps use the substochastic transition $$\label{eq:kernel}
     Q^L_h(x,dy)=
     \sum_{r=1}^L w_r(h)
     \sum_{\substack{\nu\in\mathbb Z_{\ge0}^k\\|\nu|=r}}
     \frac{r!}{\prod_i\nu_i!}\prod_i x_i^{\nu_i}\,
     \operatorname{Dir}_{\nu}(dy).$$ A zero Dirichlet parameter gives the deterministic zero coordinate; with only one positive parameter the law is the corresponding vertex. Discard missing weight, without renormalizing the kernel.

3.  From the $m+1$ observed vectors, including both endpoints, count labels with any sample at least $b$. For each label count its alternating high-then-low observations ($\ge b$, then $\le a$), restarting only after a new high observation. The output pair has subprobability $\mathcal A$.



**Theorem 1**. *For every event $E\subseteq\mathbb Z_{\ge0}^2$, $$\begin{aligned}
 \big|\Pr((N_b,D_{ab})\in E)-\mathcal A(E)\big|
 &\le \frac{1-e^{-s}}{b^2}+\frac2T
       +\frac{2}{Ls}+\frac{2m}{Lh}
       +2Lm e^{-2\epsilon^2/h}\\
 &\quad+\left(\frac1b-\frac1{b+\epsilon}\right)
   + \left(\frac{1-b}{b-a}
        -\frac{1-b-\epsilon}{b-a+2\epsilon}\right).
\end{aligned}$$ All coefficients of $\mathcal A$ are given by finite sums of Dirichlet monomial integrals and the weights $w_r$; both have explicit deterministic evaluation below. The error can be made arbitrarily small.*





*Proof.* Use a neutral Fleming–Viot process without mutation started from a diffuse type measure. The Ethier–Griffiths kernel (Ethier and Griffiths 1993) takes $W_t$ independent types from the starting measure and gives them independent-of-types $\operatorname{Dir}(1,\ldots,1)$ weights, adding weights of equal types. At time $s$ the sampled types are distinct almost surely. From then on they evolve as labeled finite-type Wright–Fisher frequencies. This agrees with the entrance construction in (Aldous and Shkolnikov 2013, sec. 6), which continues the ranked entrance state by a labeled finite-type diffusion. At a subsequent step, conditional on $x$ and $W_h=r$, the multiplicities have multinomial probabilities and aggregating weights gives $\operatorname{Dir}_{\nu}$. Thus the truncated transition kernel is the classical kernel truncated at $L$.

The probability that any label reaches $b$ before $s$ is at most $(1-e^{-s})/b^2$. Indeed, start the submartingale maximal bound at any $v\in(0,s)$ on the squared frequencies of the finitely many labels alive then. Sum and let $v\downarrow0$. This bounds the probability by $b^{-2}\mathbb E\sum_i X_i(s)^2$. Two lines in the Kingman dual agree in type exactly when they coalesce before the diffuse initial time, giving the expectation $1-e^{-s}$. If $E_j$ are independent rate-$c_j$ exponentials, the time for $W$ to reach $L$ has mean $\mathbb E\sum_{j>L}E_j=2/L$. Hence $\Pr(W_t>L)\le2/(Lt)$. This gives the initial and step truncation terms and, taking $L=1$, the probability bound $2/T$ for nonfixation.

On the at most $L$ retained labels, the quadratic variation over any interval of length $h$ is at most $h/4$. The exponential martingale maximal inequality bounds the probability of a coordinate moving by more than $\epsilon$ from its left endpoint by $2e^{-2\epsilon^2/h}$. A union bound gives the modulus term. Outside these exceptions, every visit to $b+\epsilon$ or $a-\epsilon$ is recorded as a high or low point at the left grid endpoint; opposite observations cannot be recorded at the same endpoint. All the wide-band crossings are therefore counted by the grid, and the actual original counts dominate the grid counts coordinate by coordinate.

The exact means for this entrance are $$\mathbb E N_c=\frac1c,\qquad
 \mathbb E D_{dc}=\frac{1-c}{c-d}\qquad(0<d<c<1).$$ Indeed, at a positive time $v$ a label at $x$ has future high-hit expectation $\min(1,x/c)$. The expected number of completed downcrossings from that time, activating if the initial observation is high, is $x(1-c)/(c-d)$ if $x\le c$ and $c(1-x)/(c-d)$ if $x\ge c$, by one-dimensional optional sampling and repeated returns from $d$ to $c$; see (Aldous and Shkolnikov 2013, sec. 2.1). Both conditional sums are bounded by the displayed means and equal them once all masses at $v$ are below $c$. The entrance has maximum mass tending to zero, and including earlier times only increases the counts, so the exact means follow by monotone convergence. Consequently the probability that either wide-band count differs from its original counterpart is bounded by the two differences of expectations. This proves the claimed error. Choose $s$ small, $T$ large, and $\epsilon$ small; then take $m$ large and $L$ a sufficiently large fixed multiple of $m^2$. This makes every term as small as desired. ◻



# Deterministic evaluation

Expand the finite sums in the truncated transition kernel. At each grid time, partition the simplex face by the coordinate intervals $[0,a]$, $(a,b)$ and $[b,1]$. Each cell history fixes the two output counts. The product integrand separates into monomials at each time, since the nonzero Dirichlet parameters are positive integers. Handle deterministic vertices directly; on larger faces a coordinate equality to $a$ or $b$ has measure zero. To integrate a monomial on a box restricted to a simplex face, use inclusion–exclusion on the upper bounds and translate the lower bounds to zero. Expand the translated monomial by the binomial theorem and use, on a simplex with $d$ coordinates of total mass $B>0$, $$\int z^\alpha\,dz_1\cdots dz_{d-1}
      =B^{|\alpha|+d-1}
             \frac{\prod_i\alpha_i!}{(|\alpha|+d-1)!}.$$ The term is zero for $B\le0$ on a positive-dimensional face. This gives finite arithmetic for all coefficients of $\mathcal A$, given the weights.

To evaluate the weights, let $H_k=\sum_{j>k} E_j$ and $H_k^{(R)}=\sum_{j=k+1}^{R}E_j$, with $R>L+1$. The missing tail has mean $2/R$, and the finite sum has density bounded by $c_{k+1}$ because it contains an independent rate-$c_{k+1}$ exponential. For every $t>0$ and $\eta>0$, $$\big|\Pr(H_k\le t)-\Pr(H_k^{(R)}\le t)\big|
       \le \frac{2}{R\eta}+c_{k+1}\eta .$$ Use differences of these cumulative probabilities for $w_k$; the second term in the difference is zero for $k=1$. The finite probabilities can be computed by finite exponential convolution (the rates are distinct), or a finite matrix exponential. Using finite-chain weights keeps both the initial and transition rows substochastic, and an error at most $\rho$ in each weight adds at most $(m+1)L\rho$ to the event error by telescoping the kernels. Together with Theorem 1, this is a convergent explicit expression for the whole joint mass function. For example choose successive tolerances $2^{-j}$ and telescope their finite approximants, yielding an absolutely convergent series for every coefficient.

The marginal variances can also be evaluated with error control. At a positive-time stopping time the conditional expected number of further first hits is at most $1/b$. For downcrossings the expected remaining inactive contribution is at most $(1-b)/(b-a)$, and there are at most $1/a$ active labels, each with remaining expectation at most $b/(b-a)$. An instantaneous count jump is bounded by $1/b$ or $1/a$, respectively, since each counted label is at the threshold. At the first crossing of a count block boundary, choose the block length larger than the jump bound plus twice the expected residual bound. Markov’s inequality then bounds the chance of reaching the next block by $1/2$. This yields explicit geometric count tails and controls the error of truncated second moments. It does not evaluate the original harmonic PDE in elementary closed form.

# Related Work

The ranked entrance diffusion is due to Ethier and Kurtz (Ethier and Kurtz 1981). The Kingman–Dirichlet transition is classical (Ethier and Griffiths 1993); Jenkins and Spanò (Jenkins and Spanò 2017) exploit such transitions for exact simulation. Those transitions alone give finite-time observations, not the distribution of continuous-time crossing counts. The wider-band comparison converts the original exact means into a certified error on the full joint law.

# AI Usage

OpenAI Dot developed the band comparison and deterministic finite evaluation, including the entrance, mixture, time discretization and moment error bounds.

# AI Reviewers

A separate OpenAI review checked the entrance and early-hit estimate, Kingman mixture truncation, threshold comparison, Dirichlet integration and weight approximation, and the conditional residual counting bounds.





Aldous, David, and Mykhaylo Shkolnikov. 2013. “Fluctuations of Martingales and Winning Probabilities of Game Contestants.” *Electronic Journal of Probability* 18 (47): 1–17. <https://doi.org/10.1214/EJP.v18-2422>.





Ethier, Stewart N., and Robert C. Griffiths. 1993. “The Transition Function of a Fleming–Viot Process.” *The Annals of Probability* 21 (3): 1571–90. <https://doi.org/10.1214/aop/1176989131>.





Ethier, Stewart N., and Thomas G. Kurtz. 1981. “The Infinitely-Many-Neutral-Alleles Diffusion Model.” *Advances in Applied Probability* 13 (3): 429–52. <https://doi.org/10.2307/1426779>.





Jenkins, Paul A., and Dario Spanò. 2017. “Exact Simulation of the Wright–Fisher Diffusion.” *The Annals of Applied Probability* 27 (3): 1478–1509. <https://doi.org/10.1214/16-AAP1236>.




