# Question

Let $Q$ be the generator of a finite irreducible reversible chain with stationary law $\pi$, semigroup $H_t$ and Dirichlet form $\mathcal E(f,g)=\langle f,-Qg\rangle_\pi$. In the notation of Hermon and Peres (Hermon and Peres 2018), write $$\tau_{\mathrm{Ent}}=\max_x\inf\{t:D(H_t(x,\cdot)\Vert\pi)\le1/2\},
 \qquad
 c_{\mathrm{MLS}}=\inf_{f>0,\ {\mathrm{Ent}}_\pi(f)>0}
 \frac{\mathcal E(f,\log f)}{{\mathrm{Ent}}_\pi(f)}.$$ Let $\rho_{\mathrm{Ent}}$ be the maximum over starting states $x$ of the smallest $t$ for which $$\mathbb P_x(T_{A^c}>t)\le\min\left\{
 \frac{C_{\mathrm{Ent}}}{\log(1/\pi(A))},\frac{99}{100}\right\}$$ for every connected $A$ of mass $0<\pi(A)\le1/2$, with the fixed absolute constant $C_{\mathrm{Ent}}>0$ in (Hermon and Peres 2018, (1.2)). The same condition then holds for disconnected sets by applying it to the initial component. Their Question 7.3 asks:

> $\displaystyle \tau_{\mathrm{Ent}}\le \rho_{\mathrm{Ent}}+C/c_{\mathrm{MLS}}$

under reversibility, with an absolute constant $C$.



**Theorem 1**. *There is no such constant, even for products of independent two-point chains. More precisely, for a family on $2^m$ states we have $$c_{\mathrm{MLS}}(\tau_{\mathrm{Ent}}-\rho_{\mathrm{Ent}})\sim\log m.$$ For every finite irreducible reversible chain with at least two states, there is instead the bound $$\boxed{c_{\mathrm{MLS}}(\tau_{\mathrm{Ent}}-\rho_{\mathrm{Ent}})
 \le \log(1+\log(1+M))+O(1),\quad M=\log(1/\pi_{\min}).}$$ The constant depends only on the fixed $C_{\mathrm{Ent}}$, and the leading coefficient one of this bound is optimal as $M\to\infty$.*



An arbitrary finite generator may be put into the original continuization convention by dividing by a common rate at least as large as all exit rates. Both sides of the proposed inequality scale identically, and the displayed dimensionless bounds are invariant.

# Independent two-point counterexample

Fix $0<c<\min(1,C_{\mathrm{Ent}})/32$. On bits $i=0,\ldots,m-1$, set $$L_i=e^m2^i,\quad r_i=e^{-L_i},\quad
 \lambda_i=\log(L_i/c).$$ Independently redraw bit $i$ at rate $\lambda_i$ from ${\mathrm{Bernoulli}}(r_i)$. The invariant law is the product $\pi$ of these Bernoulli laws. Starting from a deterministic vector $x$, the bits at time $t$ are independent with probabilities $$u_i(t)=r_i+(x_i-r_i)e^{-\lambda_i t}.$$

#### Exit-tail threshold.

At $t=1$, every start satisfies $u_i(1)\le2c/L_i$ for sufficiently large $m$. Let $A$ have mass at most $1/2$, put $h=\log(1/\pi(A))$, and set $B_0=-\sum_i\log(1-r_i)<(\log2)/2$. Every $y\in A$ obeys $$h\le\log(1/\pi(y))\le\sum_iL_i y_i+B_0.$$ Thus $\sum_iL_i y_i\ge h/2$. Geometric growth of the $L_i$ implies that some occupied bit has $L_i\ge h/4$. Therefore $$\mathbb P_x(X_1\in A)\le\sum_{L_i\ge h/4}2c/L_i
 \le 16c/h.$$ The probability is also at most $4c/L_0<99/100$. Survival entails membership of $A$ at time one, proving $\rho_{\mathrm{Ent}}\le1$. Conversely, use the connected set $\{y:y_0=1\}$ of mass $e^{-L_0}$. From a start in this set the exit time is exponential with rate $\lambda_0(1-r_0)$, so for large $m$ $$\rho_{\mathrm{Ent}}\ge\frac{\log(L_0/C_{\mathrm{Ent}})}{\lambda_0(1-r_0)}
 =1-O(1/m).$$

#### Modified log-Sobolev constant.

For a single redraw operator at rate $\lambda$, Jensen gives $$\mathcal E(g,\log g)=\lambda(\mathbb E[g\log g]-\mathbb Eg\,\mathbb E[\log g])
 \ge\lambda\,{\mathrm{Ent}}(g).$$ The usual entropy tensorization inequality and the sum of coordinate dissipations imply $c_{\mathrm{MLS}}\ge\lambda_0$. For an upper bound take $g$ to be the density of the fair Bernoulli law $\nu$ against the stationary law $\pi_0$ of bit zero, viewed as a function on the product. Then $$c_{\mathrm{MLS}}\le\lambda_0\left(1+\frac{D(\pi_0\Vert\nu)}{D(\nu\Vert\pi_0)}\right)
 =\lambda_0(1+O(1/L_0)).$$ Indeed $D(\pi_0\Vert\nu)\le\log2$, while $D(\nu\Vert\pi_0)=L_0/2-\log2-\frac12\log(1-r_0)$. Hence $c_{\mathrm{MLS}}\sim m$.

#### Entropy mixing time.

At $t=1+s$, $s\ge0$, the divergence is a sum of binary divergences: $$D(H_t(x,\cdot)\Vert\pi)=\sum_i{\mathrm{kl}}(u_i(t)\Vert r_i).$$ The identity ${\mathrm{kl}}(u\Vert r_i)=uL_i-(1-u)\log(1-r_i)-H_{\mathrm{bin}}(u)$, where $H_{\mathrm{bin}}$ is binary entropy, gives $$D(H_t(x,\cdot)\Vert\pi)
 \le c^{1+s}\sum_iL_i^{-s}+\sum_i(L_i r_i+2r_i).$$ The last sum tends to zero. Starting from all ones, $u_i(t)\ge(c/L_i)^{1+s}/2$. For $0\le s\le1$ and large $m$, $\log(1/u_i)+1\le L_i/2$. Since $H_{\mathrm{bin}}(u)\le u(\log(1/u)+1)$, $$D(H_t(\mathbf 1,\cdot)\Vert\pi)\ge
 \frac{c^{1+s}}4\sum_iL_i^{-s}.$$ For every fixed $a>0$, put $s=a\log m/m$. The geometric sum is $$\sum_{i=0}^{m-1} L_i^{-s}
 =m^{-a}\frac{1-2^{-ms}}{1-2^{-s}}
 \sim\frac{m^{1-a}}{a\log2\,\log m}.$$ If $a<1$, the entropy lower bound diverges. If $a>1$, the uniform upper bound tends to zero. Relative entropy is nonincreasing under the semigroup. Consequently $$\tau_{\mathrm{Ent}}=1+(1+o(1))\frac{\log m}{m},\qquad
 c_{\mathrm{MLS}}(\tau_{\mathrm{Ent}}-\rho_{\mathrm{Ent}})\sim\log m .$$

# Sharp general replacement

Set $t=\rho_{\mathrm{Ent}}$, fix $x$, and write $\mu=H_t(x,\cdot)$, $f=d\mu/d\pi$. The exit-tail inequalities hold at $t$ by finiteness and continuity. Let $A=\{f\ge e^z\}$, $a=\pi(A)$, $b=\mu(A)$; then $a\le e^{-z}$. We show $b=O(1/z)$ uniformly for sufficiently large $z$. If $b<1/z$ this is immediate. Otherwise $A$ is nonempty; let $$B=\{y:\sup_{s\ge0}H_s(y,A)>b/2\}.$$ The continuous-time maximal inequality in (Hermon and Peres 2018, Lemma 3.5) gives $$\mathbb E_\pi\sup_{s\ge0}H_s(\cdot,A)\le e a\max(1,\log(1/a)).$$ For large $z$, $a\log(1/a)\le z e^{-z}$. Hence $$\pi(B)\le2e z^2e^{-z}\le e^{-z/2}\le1/2.$$ Also $A\subset B$. At the first exit from $B$, if it occurs by time $t$, the conditional probability of ending in $A$ at time $t$ is at most $b/2$, by the strong Markov property. Thus $$b\le\mathbb P_x(T_{B^c}>t)+b/2\le2C_{\mathrm{Ent}}/z+b/2.$$ This proves the required bound with constants independent of the chain. Because $\log f\le M=\log(1/\pi_{\min})$, integration against $\mu$ yields $$D(\mu\Vert\pi)\le\mathbb E_\mu[(\log f)_+]
 \le K(1+\log(1+M))$$ for some fixed $K$. Entropy dissipates exponentially at rate at least $c_{\mathrm{MLS}}$, since along the reversible semigroup its time derivative is $-\mathcal E(f_s,\log f_s)$. After an additional time $$c_{\mathrm{MLS}}^{-1}\log\bigl(2K(1+\log(1+M))\bigr)$$ the divergence is at most $1/2$, uniformly in $x$. This proves the upper bound. In the example above, $M=\sum_iL_i=e^m(2^m-1)$, so the logarithmic expression on the right is $\log m+O(1)$. The lower bound therefore proves the claimed sharp leading coefficient. $\square$

# Related Work

Hermon and Peres (Hermon and Peres 2018, Theorem 5.2) proved multiplicative equivalence of the two entropy parameters and an additive estimate using a stronger exit-tail threshold. Their preceding Questions 7.1 and 7.2 have negative answers in the reversible setting from the lamplighter analysis of Salez, Tikhomirov and Youssef (Salez, Tikhomirov, and Youssef 2023). We do not claim those earlier refutations. Our example and sharp correction address the distinct Question 7.3, using the original maximal inequality in the universal upper bound. No claim is made of an exact lower-order additive constant or absolute priority beyond the literature and public problem collections checked.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the geometric rarity product, exact entropy and exit asymptotics, and the maximal-inequality argument for the sharp general replacement.

# AI Reviewers

A separate OpenAI Dot agent independently reviewed the counterexample, entropy tensorization, asymptotics and original question. A further independent AI review reconstructed the general replacement using the maximal inequality and confirmed the sharp leading coefficient.





Hermon, Jonathan, and Yuval Peres. 2018. “A Characterization of $L_2$ Mixing and Hypercontractivity via Hitting Times and Maximal Inequalities.” *Probability Theory and Related Fields* 170: 769–800. <https://doi.org/10.1007/s00440-017-0769-x>.





Salez, Justin, Konstantin Tikhomirov, and Pierre Youssef. 2023. “Upgrading MLSI to LSI for Reversible Markov Chains.” *Journal of Functional Analysis* 285 (9): 110076. <https://doi.org/10.1016/j.jfa.2023.110076>.




