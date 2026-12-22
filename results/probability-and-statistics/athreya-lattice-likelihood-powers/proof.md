# Original question

Let $p$ be an increment law on $\mathbb Z^d$, $d\ge1$, and $p^{*n}$ its $n$-fold convolution. Athreya (Athreya 2018) established Gaussian asymptotics for $\sum_x p^{*n}(x)^j$ for integers $j\ge2$ by using $j$ independent walks and applying a local limit theorem to their differences. His first open problem asks what happens for noninteger powers.

> “For noninteger $j$, this tool is not available, but the question is still of interest.” *[Athreya, Section 4, Problem 1, p. 65 (2018 volume, online 2019)](https://doi.org/10.1017/apr.2018.70)*

# The sharp finite-variance result

Assume that $p$ has finite second moment and that differences of support points generate $\mathbb Z^d$, the full-lattice aperiodicity condition. Its covariance $\Sigma$ is then positive definite. Write $$P_\alpha(n)=n^{d(\alpha-1)/2}\sum_x p^{*n}(x)^\alpha,\qquad
 G_\alpha(\Sigma)=
 \alpha^{-d/2}(2\pi)^{-d(\alpha-1)/2}
 (\det\Sigma)^{-(\alpha-1)/2}.$$



**Theorem 1**. *For every such law and every $\alpha>d/(d+2)$, $P_\alpha(n)\to G_\alpha(\Sigma)$. For bounded increments this holds for every $\alpha>0$. For each $0<\alpha\le d/(d+2)$, there is a symmetric law as above with $\sum_x p(x)^\alpha<\infty$, such that $$\liminf_n P_\alpha(n)=G_\alpha(\Sigma),\qquad
 \limsup_n P_\alpha(n)=+\infty .$$ In this example every finite-time power sum is finite.*



#### Above the threshold.

Let $\mu$ be the increment mean and make a density $f_n$ by placing the constant $n^{d/2}p^{*n}(x)$ on each cube $(x-n\mu+[0,1)^d)/\sqrt n$. Its $\alpha$-power integral is $P_\alpha(n)$. The lattice local central limit theorem gives uniform convergence to the Gaussian density $\phi_\Sigma$. The $f_n$ have uniformly bounded suprema and second moments. Convergence on compact sets gives the Gaussian lower limit for all $\alpha>0$. For $\alpha\ge1$, control the tail integral by the supremum to power $\alpha-1$ times the tail mass. For $\alpha<1$, weighted Hölder gives $$\begin{split}
 \int_{\|z\|>R} f_n(z)^\alpha\,dz
 &\le \left(\int (1+\|z\|^2) f_n(z)\,dz\right)^\alpha\\[-2pt]
 &\quad{}\cdot
 \left(\int_{\|z\|>R}(1+\|z\|^2)^{-\alpha/(1-\alpha)}\,dz
       \right)^{1-\alpha}.
 \end{split}$$ The right-hand side vanishes uniformly as $R\to\infty$ when $2\alpha/(1-\alpha)>d$. For bounded increments Hoeffding’s inequality gives uniform moments of every order for the normalized sums, so a higher moment in the same bound works at each $\alpha>0$. Integration of the Gaussian power gives $G_\alpha$. In particular, for a binomial law with fixed parameter $u\in(0,1)$ the power sum is asymptotic to $\alpha^{-1/2}(2\pi n u(1-u))^{-(\alpha-1)/2}$ for all $\alpha>0$, the finite-support specialization in Problem 2.

#### Rare shells at and below the threshold.

Fix $0<\alpha\le d/(d+2)$. Let $\beta$ be the lazy nearest-neighbor law assigning $1/2$ to $0$ and $1/(4d)$ to each $\pm e_i$. We build finite symmetric measures $\eta_m$ with disjoint supports far from the base support. For each stage, take a small $a_m>0$ with $a_m\le2^{-m}$, and then a large integer $n_m$ with $n_m^\alpha a_m\ge m$. The $n_m$ increase; a later cutoff time $N_m>n_m$ will prescribe smaller future $a_\ell$’s. We require $$\sum_x\eta_m(x)^\alpha=a_m,\quad
 q_m:=\|\eta_m\|_1\le 2^{-m-3}/n_m,\quad
 \sum_x\|x\|^2\eta_m(x)\le 2^{-m-4},$$ and spacing $D_m=\lceil 10\sqrt{n_m}\rceil$ between stage-$m$ atoms.

To construct the stage, first choose a large finite number $K$ of shells. For a large integer $L$, one shell consists of the $M=2L^d$ points $D_m v$ and $-D_m v$ with $L\le v_1<2L$, $0\le v_i<L$ for $2\le i\le d$. Each point receives mass $(a_m/(KM))^{1/\alpha}$. Thus the shell contributes $a_m/K$ to the power sum and at most $$C_d D_m^2 (a_m/K)^{1/\alpha} L^{2-d(1-\alpha)/\alpha}
 \le C_d D_m^2 (a_m/K)^{1/\alpha}$$ to the second moment. The sum over $K$ shells is as small as desired since $1-1/\alpha<0$. Once $K$ is fixed, increase the successive $L$’s to make the probability masses as small as needed and keep the supports separated from previous stages. Each shell mass tends to zero with $L$, since it equals $(a_m/K)^{1/\alpha}M^{1-1/\alpha}$. The common grid enforces the required spacing within the stage. Splitting the power budget across shells is what permits the critical exponent, where the power of $L$ in the second-moment bound is zero.

Set $$p=\tfrac12\beta+
   \bigl(\tfrac12-\sum_{m\ge1}q_m\bigr)\delta_0+\sum_{m\ge1}\eta_m .$$ This is symmetric and full lattice, with finite second moment and positive definite covariance. For $T_\alpha(f)=\sum_x |f(x)|^\alpha$, subadditivity of positive powers gives $T_\alpha(f*g)\le T_\alpha(f)T_\alpha(g)$. Thus $T_\alpha(p)<\infty$ implies finiteness at each time.

#### The diverging subsequence.

Expose the latent mixture labels. At $n=n_m$, require one specified atom $x$ of stage $m$, and all other labels below $m$, including the base and residual atom. Let $Q_m=\sum_{\ell\ge m}q_\ell$ and let $\widetilde p_m$ be the normalized conditional law of an increment whose label is below $m$. The contribution to the mass at $x+y$ is $$n\eta_m(x)(1-Q_m)^{n-1}\,\widetilde p_m^{*(n-1)}(y).$$ Since $nQ_m\le2^{-m-2}$, the middle factor is at least $1/2$. The conditional laws are symmetric with second moment at most $2$, so their $(n-1)$-fold convolutions give mass at least $1/2$ to $\|y\|\le4\sqrt n$. They also have a uniform supremum bound $C_d n^{-d/2}$ for $n\ge2$: the weight of the base $\beta$ in each $\widetilde p_m$ is at least $1/2$. On the torus, $\widehat\beta\ge0$, and $1-\widehat\beta(\theta)$ is bounded below by $c_d\|\theta\|^2$, using $1-\cos t\ge 2t^2/\pi^2$ for $|t|\le\pi$. The resulting exponential bound on the conditional characteristic function gives the claimed supremum by Fourier inversion. Therefore the sum of its $\alpha$-powers on that ball is at least $\frac12(C_d n^{-d/2})^{\alpha-1}$, since $\alpha<1$. The translated balls for distinct $x$’s are disjoint by spacing. Adding the lower bounds gives $P_\alpha(n_m)\ge c_{d,\alpha} n_m^\alpha a_m\ge c_{d,\alpha}m$.

#### The Gaussian subsequence.

After choosing stage $m$, form the finite probability $p_m$ by sending all the not-yet-assigned mass to $0$, so $p_m=\frac12\beta+(\frac12-\sum_{\ell\le m}q_\ell)\delta_0
 +\sum_{\ell\le m}\eta_\ell$. Its covariance $\Sigma_m$ converges to $\Sigma$. Choose $N_m>n_m$ for which the $p_m$ normalized power sum at $N_m$ is within $1/m$ of $G_\alpha(\Sigma_m)$, possible by bounded support. The quantities $T_\alpha(p_m)$ and $T_\alpha(p)$ are uniformly at most $C=2d+3$. For each later $\ell>m$, impose $$a_\ell\le \frac{2^{-\ell}}{2m N_m C^{N_m-1}} .$$ Only finitely many bounds apply when choosing $a_\ell$, before selecting $n_\ell$ and constructing its atoms. The signed difference $p-p_m$ has $T_\alpha$ at most $2\sum_{\ell>m}a_\ell$, since it moves this tail mass from $0$ to the future atoms. Telescoping the convolutions bounds $$T_\alpha\bigl(p^{*N_m}-p_m^{*N_m}\bigr)
 \le 2N_m C^{N_m-1}\sum_{\ell>m}a_\ell\le1/m .$$ Now $|u^\alpha-v^\alpha|\le |u-v|^\alpha$ for $u,v\ge0$; the normalization at these orders is at most $1$. Hence $P_\alpha(N_m)\to G_\alpha(\Sigma)$. This is the liminf by compact convergence proved above.

# Related work

Vilenkin and D’yachkov (Vilenkin and D’yachkov 1998) studied lattice Rényi entropy in dimension one for orders greater than one, with sharper expansions under higher moments. The moment comparison in (Reeves 2020) already features the same integrability threshold for Rényi entropy. Fu and Li (Fu and Li 2026) study lattice Rényi divergence relative to a quantized Gaussian, a different weighted functional. The new obstruction here is the low-order oscillation despite finite power sums, including at the critical order. We make no claim about Athreya’s separate nonlattice and infinite-variance questions.

# AI Usage

OpenAI Dot developed the separated-shell and finite-prefix construction, checked the sharp boundary case, and compared the scope with the original lattice question and earlier entropy results.

# AI Reviewers

An independent OpenAI research agent checked the source scope, the local-limit and tail estimates, the critical-order shell packing, and both subsequences of the counterexample.





Athreya, Krishna B. 2018. “On Powers of Likelihood Functions of Random Walks on $\mathbb Z^d$.” *Advances in Applied Probability* 50 (A): 63–66. <https://doi.org/10.1017/apr.2018.70>.





Fu, Zhen, and Jiange Li. 2026. “Central Limit Theorem in Rényi Divergence for Lattice Random Variables.” <https://arxiv.org/abs/2608.16144>.





Reeves, Galen. 2020. “A Two-Moment Inequality with Applications to Rényi Entropy and Mutual Information.” *Entropy* 22 (11): 1244. <https://doi.org/10.3390/e22111244>.





Vilenkin, P. A., and A. G. D’yachkov. 1998. “Asymptotics of the Shannon and Rényi Entropies for Sums of Independent Random Variables.” *Problemy Peredachi Informatsii* 34 (3): 17–31. <https://www.mathnet.ru/eng/ppi413>.




