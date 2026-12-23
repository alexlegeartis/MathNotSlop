# Original conjecture

In §6, Eq. (6.10), of (Blanc 1988), Blanc conjectures the following formula for the relaxation time of a stable open Jackson network.

> $$T_{\mathrm{loc}}=\max_j\frac{m_j\beta_j}{(1-\sqrt{\rho_j})^2}.$$ *J. P. C. Blanc, *On the Relaxation Time of Open Queueing Networks*, 1988, Eq. (6.10) (Blanc 1988).*

Here $\beta_j$ is the mean exponential service time, $\rho_j$ is the load, and $m_j$ is the mean number of visits to station $j$ conditional on visiting it. For routing matrix $Q$, Eq. (2.4) gives $m_j=[(I-Q)^{-1}]_{jj}$. The equality excludes a feedback subsystem of equally loaded stations that has a single inlet and is traversed in fixed order. Only a lower bound is proposed in that exception. We use Blanc’s own empty-state observable: write $p_{00}(t)$ for the probability of being empty at time $t$ starting empty and $\pi_0$ for its stationary limit. The reciprocal relaxation time is the decay rate of $p_{00}(t)-\pi_0$.

# Two stations suffice

If a continuous-time chain is reversible, let $f=1_{\{0\}}-\pi_0$. With $a_0$ the rate of leaving state zero, we have $$p_{00}(t)-\pi_0=\frac{\langle f,e^{tL}f\rangle_\pi}{\pi_0},
 \qquad
 \frac{\langle f,-Lf\rangle_\pi}{\|f\|_\pi^2}
       =\frac{a_0}{1-\pi_0}.$$ The second equality follows because only edges incident to zero contribute to the Dirichlet form. Applying Jensen’s inequality to the probability spectral measure of $-L$ at $f/\|f\|_\pi$ shows that $$\label{jensen}
 p_{00}(t)-\pi_0\ge (1-\pi_0)
    \exp\bigl(-t\,a_0/(1-\pi_0)\bigr).$$ In particular the decay rate cannot exceed the displayed Rayleigh quotient. This estimates the exact observable, not just a possibly unobserved slow mode.

Take two stations, each with service rate one and external input of rate $1/200$. On completing service a customer exits with probability $1/2$, and otherwise goes to the other station. The traffic equations give loads $1/100$ at both stations. Detailed balance shows that the queue lengths are independent geometric variables at equilibrium: external births and deaths have rate ratio $1/100$, while the internal transitions reverse at the same rate and preserve the total number of customers. Thus $\pi_0=(99/100)^2$ and $a_0=1/100$. At either station $m_j=4/3$, since a customer who has visited returns once more with probability $1/4$. Formula the proposed formula predicts decay rate $243/400$, whereas <a href="#jensen" data-reference-type="eqref" data-reference="jensen">[jensen]</a> gives $$\frac1T \le \frac{100}{199}<\frac{243}{400}.$$ Both stations have external arrivals, so the stated exception does not apply. This also refutes the two-station equality of Theorem 6.2 in the author-uploaded version of (Blanc 1988): its condition (2.12) holds with equality, and its exceptional single-inlet case does not apply.

# Reversible networks in light traffic

Fix a finite connected graph on at least two stations, with internal service rates $c_{ij}$ for $i\ne j$ and positive weights $\eta_i$ with $\eta_i c_{ij}=\eta_j c_{ji}$. Let $d_i\ge0$ be the exit rates, not all zero, and let $\mu_i=d_i+\sum_{j\ne i}c_{ij}$ be the total service rate at station $i$. Use external arrival rates $\rho\eta_i d_i$ for small $\rho>0$. The traffic loads are $\rho\eta_i$, and these are also the parameters of the reversible product geometric law by detailed balance.

Let $B$ be the symmetric killed one-customer matrix: diagonal $\mu_i$ and off-diagonal $-b_{ij}=-\sqrt{c_{ij}c_{ji}}$. Its least eigenvalue $\lambda>0$ is simple with normalized positive eigenvector $h$, by connectedness and nonzero killing. Write $K_2(0)$ for the finite two-customer matrix with diagonal $\sum_{i:x_i>0}\mu_i$ and off-diagonal $-b_{ij}$ for the transfers $x\mapsto x-e_i+e_j$. For a two-customer state $x$ put $$v_2(x)=-\sum_{i:x_i>0}\sqrt{\eta_i}\,d_i h_{j(x-e_i)},
 \qquad e_{j(x-e_i)}=x-e_i.$$



**Theorem 1**. *The empty-state relaxation rate is analytic at $\rho=0$ from the positive side, with $$\begin{aligned}
 \kappa(\rho)&=\lambda+C\rho+O(\rho^2),\\
 C&=\sum_i\eta_i d_i+
     \frac{\bigl(\sum_i\sqrt{\eta_i}\,d_i h_i\bigr)^2}{\lambda}
      -\langle v_2,(K_2(0)-\lambda I)^{-1}v_2\rangle .
\end{aligned}$$ If there are at least two stations and every $d_i>0$, then the proposed formula is false for all sufficiently small positive $\rho$.*





*Proof.* Conjugate $-L$ by multiplication by $\sqrt{\pi(x)}$ to counting $\ell^2$. For $a=\sqrt\rho$ the resulting bounded symmetric operator is $$K(a)=K(0)+aV+a^2\left(\sum_i\eta_i d_i\right) I.$$ Here $V(x,x+e_i)=-\sqrt{\eta_i}\,d_i$ and $V$ is symmetric. The operator $K(0)$ preserves customer totals $m$, with blocks $K_m(0)$ having the same entry rule as the two-customer block above. In particular $K_0(0)=0$ and $K_1(0)=B$.

We show $\lambda$ is isolated uniformly from all blocks with $m\ge2$. For $|x|=m$ set $H(x)=\prod_i h_i^{x_i}$ and let $k(x)$ count occupied stations. The equation for $h$ gives $(K_m(0)H)(x)=\lambda k(x)H(x)$. For $u=f/H$, expanding squares yields $$\begin{aligned}
 \langle f,(K_m(0)-\lambda I)f\rangle
 &=\sum_{\{x,y\}} b_{xy}H(x)H(y)|u(x)-u(y)|^2\\
 &\quad+\lambda\sum_x(k(x)-1)|f(x)|^2 ,
\end{aligned}$$ where the first sum is over unordered internal-transfer edges and $b_{xy}=b_{ij}$ for the rate of that transfer. The second term controls the mass of $f$ on mixed states, those with $k(x)\ge2$. Each pure state $x=m e_i$ can select a mixed neighbor $y=(m-1)e_i+e_j$ with $b_{ij}>0$. A mixed state is selected at most twice, and on the selected edges all positive $b_{xy}$ and $H(y)/H(x)$ are bounded below uniformly in $m$. Applying $|u(x)|^2\le2|u(y)|^2+2|u(x)-u(y)|^2$ and summing shows that pure-state mass is bounded by a fixed multiple of the two terms in the form. It follows that all the blocks with $m\ge2$ have spectra uniformly bounded away from $\lambda$ on its upper side.

Analytic perturbation of isolated simple eigenvalues now leaves just the stationary eigenvalue zero and a simple eigenvalue branch $\Lambda(a)$ near $\lambda$ below the rest of the spectrum for small $a>0$. Conjugating by the sign $(-1)^{|x|}$ interchanges $K(a)$ and $K(-a)$, so $\Lambda$ is even. The normalized eigenvector at $a=0$ is $h$ in the one-customer block. Differentiating its eigenvalue equation at the empty coordinate gives $$\langle\delta_0,h'(0)\rangle
       =-\frac{\sum_i\sqrt{\eta_i}\,d_i h_i}{\lambda}\ne0.$$ Thus the empty-state spectral measure sees $\Lambda(a)$ for all sufficiently small positive $a$; after centering it has no lower spectral mass. Its logarithmic decay rate is exactly $\Lambda(a)$.

The second-order eigenvalue coefficient in $a$ is the diagonal coefficient $\sum_i\eta_i d_i$ plus $\langle Vh,(\lambda I-K(0))^{-1}_{h^\perp}Vh\rangle$, as follows by solving the first derivative equation in $h^\perp$. The vector $Vh$ has only zero- and two-customer components; the former is $-\sum_i\sqrt{\eta_i}d_i h_i$ and the latter is $v_2$. This gives the formula for $C$.

Finally $\mu_i/m_i=1/(B^{-1})_{ii}$ from $I-Q=\operatorname{diag}(1/\mu_i)(\operatorname{diag}(\mu_i)-C_0)$, where $C_0=(c_{ij})$ with zero diagonal; the bracketed matrix is diagonally similar to $B$. For two or more stations each coordinate vector has a nonzero component off the positive simple top eigenvector of $B^{-1}$. Thus $(B^{-1})_{ii}<1/\lambda$ for every $i$. The rate predicted by the proposed formula consequently has limit $\min_i\mu_i/m_i>\lambda$. If all $d_i>0$, all stations have direct outside inputs and the exceptional subsystem cannot arise. ◻



For the fully symmetric family with $n\ge2$, unit services, exit probability $\epsilon\in(0,1)$, and otherwise uniform routing to another station, take $\eta_i=1$. Then $\lambda=\epsilon$, and in the two normalized orbit vectors for pure and mixed states the matrix $K_2(0)-\epsilon I$ and the vector $v_2$ are $$\begin{pmatrix}
 1-\epsilon&-(1-\epsilon)\sqrt{2/(n-1)}\\
 -(1-\epsilon)\sqrt{2/(n-1)}&
      \epsilon+2(1-\epsilon)/(n-1)
 \end{pmatrix},
 \qquad -\epsilon\binom{1}{\sqrt{2(n-1)}}.$$ The first diagonal has Schur complement $\epsilon$. Substitution gives $$\kappa(\rho)=\epsilon-
 \left(\frac{2n\epsilon}{n-1}+\frac{\epsilon^2}{1-\epsilon}\right)
   \rho+O(\rho^2).$$ No formula for all loads or for the single-inlet exception is asserted.

# Related Work

Dieker and Warren (Dieker and Warren 2010) resolve Blanc’s earlier feed-forward tandem conjecture. That model does not route back to an earlier queue and is different from the general random-routing conjecture in (Blanc 1988). Ignatiouk-Robert and Tibi (Ignatiouk-Robert and Tibi 2012) study the essential spectral radius, including exact cases, which need not detect an isolated slow mode. The comparison to independent birth-and-death queues in Lorek–Szekli (Lorek and Szekli 2015) gives spectral lower bounds, while our light-traffic calculation identifies the isolated mode and its overlap with the empty-state observable.

# AI Usage

OpenAI Dot found the empty-state Rayleigh counterexample and developed the one-customer ground-state product argument, which uniformly isolates the slow branch. It derived the finite two-customer correction and checked the original random-routing scope.

# AI Reviewers

An independent OpenAI review verified the exact conjecture and exception, the reversible two-station calculation, the uniform block gap, the empty-state overlap, and both the general and the explicit symmetric perturbation coefficients.





Blanc, J. P. C. 1988. “On the Relaxation Time of Open Queueing Networks.” In *Queueing Theory and Its Applications: Liber Amicorum for j. W. Cohen*, edited by O. J. Boxma and R. Syski, 7:235–59. CWI Monographs. North-Holland. <https://www.researchgate.net/publication/388557094_ON_THE_RELAXATION_TIME_OF_OPEN_QUEUEING_NETWORKS>.





Dieker, A. B., and Jon Warren. 2010. “Series Jackson Networks and Noncrossing Probabilities.” *Mathematics of Operations Research* 35 (2): 257–66. <https://doi.org/10.1287/moor.1090.0421>.





Ignatiouk-Robert, Irina, and Danielle Tibi. 2012. “Explicit Lyapunov Functions and Estimates of the Essential Spectral Radius for Jackson Networks.” <https://arxiv.org/abs/1206.3066>.





Lorek, Paweł, and Ryszard Szekli. 2015. “Computable Bounds on the Spectral Gap for Unreliable Jackson Networks.” *Advances in Applied Probability* 47 (2): 402–24. <https://doi.org/10.1239/aap/1435236981>.




