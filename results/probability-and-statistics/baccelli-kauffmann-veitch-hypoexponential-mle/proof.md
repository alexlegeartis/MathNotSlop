# Original question

Baccelli, Kauffmann and Veitch (Baccelli, Kauffmann, and Veitch 2009, sec. 4.2.2, p. 83), after proving strong consistency of maximum likelihood for the two exponential rates on a compact domain, ask:

> The question whether the result still holds when taking $\Omega=]0;\infty[^2$ is still open.

The sample in this question is iid. Rates are identifiable as an unordered multiset; we work with sorted coordinates. The dependent-sampling questions of their Section 5.3 are not addressed.

# Unrestricted likelihood



**Theorem 1**. *Fix $k\ge1$ and let $D_1,D_2,\ldots$ be iid sums of $k$ independent exponentials with true sorted rates $0<\gamma^0_1\le\cdots\le\gamma^0_k<\infty$. Almost surely, for all sufficiently large $n$, there exists a finite global maximum likelihood estimate over all positive sorted rates, and every such maximizer converges to $\gamma^0$.*





*Proof.* For a sorted parameter vector $\gamma$, write $a=\gamma_1$ and let $Y$ be the sum of the other $k-1$ exponential variables. The density at $x>0$ is $$f_\gamma(x)=a e^{-ax}\mathbb E[e^{aY}\mathbf 1_{\{Y\le x\}}].$$ For $U\sim\mathrm{Exp}(b)$ with $b\ge a$, its truncated factor is at most $1+ax$: for $b>a$ the factor is $$\frac{b}{b-a}\big(1-e^{-(b-a)x}\big)
 \le 1+ax,$$ and for $b=a$ it is $ax$. Independence gives $f_\gamma(x)\le a e^{-ax}(1+ax)^{k-1}$. The normalized log likelihood therefore satisfies $$\ell_n(\gamma)\le \log a-a\overline D+(k-1)\log(1+a\overline D)$$ by Jensen’s inequality. Almost surely $\overline D$ converges to some $m\in(0,\infty)$ and $\ell_n(\gamma^0)$ converges to a finite number (the integrability bound below applies at $\gamma^0$). The displayed upper bound tends to $-\infty$ at both ends of $a\in(0,\infty)$ uniformly for $\overline D\in[m/2,2m]$. Choose deterministic $0<l<\gamma_1^0<u$ so that eventually no parameter with $a\notin[l,u]$ can maximize.

To avoid assuming an upper bound on the other rates, maximize over $$K=\{l\le a\le u,\ a\le\gamma_2\le\cdots\le\gamma_k\le\infty\}$$ in reciprocal-rate coordinates. A rate $\infty$ contributes zero waiting time. For $x>0$, $f_\gamma(x)$ is positive and continuous on $K$: couple each contribution to $Y$ by a common unit exponential divided by its rate, then use bounded convergence in the expectation defining $f_\gamma(x)$. The limiting $Y$ has no atom at $x>0$. For $k>1$, $$\mathbb E[e^{aY}\mathbf 1_{\{Y\le x\}}]\ \ge\ \Pr(Y\le x)
 \ \ge\ (1-e^{-lx/(k-1)})^{k-1}.$$ For $k=1$ the left-hand side is 1. The upper and lower bounds on the density give a common log-density envelope $C(1+x+|\log(x\wedge1)|)$. It is integrable under the true law, whose mean is finite and whose density is $O(x^{k-1})$ at zero by convolution. Compactness, continuity and the envelope give a uniform strong law: at each parameter, the expected local log-density oscillation tends to zero as the neighborhood shrinks, and a finite cover reduces the assertion to ordinary strong laws for the resulting oscillations and centers.

The limiting likelihood is uniquely maximized at $\gamma^0$ by the Kullback–Leibler inequality. In fact, the Laplace transform $\prod_{\gamma_i<\infty}\gamma_i/(\gamma_i+s)$ has poles at the negatives of the finite rates, with multiplicity, so equality of densities recovers every rate. Thus all maximizers over $K$ converge to $\gamma^0$, and eventually avoid every infinite-rate face. Together with the bound for $a\notin[l,u]$, this gives the desired unrestricted maxima and convergence. ◻



# Two coincident rates



**Theorem 2**. *Under the true rates $(\gamma,\gamma)$ with $\gamma>0$, writing $Z\sim N(0,1)$ and $Z_+=\max(Z,0)$, we have $$n^{1/4}(\widehat\gamma_2-\widehat\gamma_1)
 \ \xrightarrow{\mathrm d}\ 2\cdot3^{1/4}\gamma\sqrt{Z_+}.$$ Almost surely eventually, the fitted rates tie if and only if $\overline{D^2}\le\frac32\overline D^{\,2}$. The probability of a tie tends to $1/2$.*





*Proof.* Use coordinates $r=(\gamma_1+\gamma_2)/2$ and $h=(\gamma_2-\gamma_1)^2/4$. The local parameter constraint is $h\ge0$. The density is $$f_{r,h}(x)=(r^2-h)x e^{-rx} A(hx^2),\qquad
 A(z)=\sum_{j\ge0}\frac{z^j}{(2j+1)!}.$$ For $z\ge0$, termwise coefficient comparison gives $0\le A^{(i)}(z)\le A(z)$ for $i=1,2,3$. Thus the log-density derivatives through order three are bounded by $C(1+x^6)$ in a sufficiently small closed rectangle around $(\gamma,0)$ within $h\ge0$. The score at truth is $$s(X)=\left(2/\gamma-X,\ -1/\gamma^2+X^2/6\right).$$ Using $\mathbb E[X^j]=(j+1)!/\gamma^j$, its covariance and the negative mean Hessian agree, with value $$I=\begin{pmatrix}
 2/\gamma^2&-2/\gamma^3\\
 -2/\gamma^3&7/(3\gamma^4)
 \end{pmatrix}.$$ For the Hessian’s last entry one uses $(\log A)''(0)=-1/90$. The derivative bounds imply uniform convergence of the sample Hessian to its expectation on the rectangle; since $I>0$, shrink the rectangle to ensure strict local concavity eventually. By Theorem 1 all global maxima are eventually in its smaller relative interior, hence are unique there.

Set $Z_n=n^{-1/2}\sum_{i=1}^n s(D_i)$. A quadratic upper bound around truth with negative curvature bounded away from zero gives $\sqrt n((\widehat r,\widehat h)-(\gamma,0))=O_{\Pr}(1)$, since the score is $Z_n/\sqrt n$ and the estimate improves the likelihood. Taylor expansion in these local coordinates gives, uniformly on bounded sets, the quadratic criterion $$(v,w) Z_n-\tfrac12(v,w)I(v,w)^\mathsf T+o_{\Pr}(1),
 \qquad w\ge0.$$ The constrained quadratic maximizer is tight and strict concavity bounds its squared distance to any competitor by a constant times the criterion loss. Thus $\sqrt n\,\widehat h$ differs by $o_{\Pr}(1)$ from $$\max\left(0,\frac{Z_{n,h}-I_{hr}I_{rr}^{-1}Z_{n,r}}{I_{\mathrm{eff}}}\right),
 \quad I_{\mathrm{eff}}=I_{hh}-I_{hr}^2/I_{rr}=\frac1{3\gamma^4}.$$ The score central limit theorem now gives the claimed gap law. This is the one-sided likelihood projection of Chernoff and Self–Liang (Chernoff 1954; Self and Liang 1987).

On $h=0$ the likelihood is maximized at $r_\Delta=2/\overline D$. Strict concavity and first-order optimality imply that the global maximizer lies on this boundary exactly when $$\partial_h\ell_n(r_\Delta,0)=\overline{D^2}/6-\overline D^{\,2}/4\le0.$$ The left side, multiplied by $\sqrt n$, equals $Z_{n,h}-I_{hr}I_{rr}^{-1}Z_{n,r}+o_{\Pr}(1)$ by Taylor expansion and the restricted score equation. Its centered nondegenerate normal limit gives tie probability $1/2$ in the limit. ◻



# Related Work

The original proof assumes compact positive parameter bounds. The compact uniform-likelihood method is classical (Wald 1949; Vaart 1998); the additional step here is to justify both coercivity and exclusion of every collapsed-stage face of the natural compactification. Asmussen, Nerman and Olsson (Asmussen, Nerman, and Olsson 1996) study phase-type fitting by EM, not consistency of arbitrary global maxima in this unrestricted sum model.

# AI Usage

OpenAI Dot developed the slow-rate likelihood bound, compactified the remaining rates, derived the tie and gap laws, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot review verified the exact original scope, uniform coercivity and log-density envelope, Laplace identifiability on the compactification, and the Hessian, projection and tie criterion.





Asmussen, Søren, Olle Nerman, and Marita Olsson. 1996. “Fitting Phase-Type Distributions via the EM Algorithm.” *Scandinavian Journal of Statistics* 23 (4): 419–41.





Baccelli, François, Bruno Kauffmann, and Darryl Veitch. 2009. “Inverse Problems in Queueing Theory and Internet Probing.” *Queueing Systems* 63: 59–107. <https://doi.org/10.1007/s11134-009-9150-9>.





Chernoff, Herman. 1954. “On the Distribution of the Likelihood Ratio.” *Annals of Mathematical Statistics* 25 (3): 573–78. <https://doi.org/10.1214/aoms/1177728725>.





Self, Steven G., and Kung-Yee Liang. 1987. “Asymptotic Properties of Maximum Likelihood Estimators and Likelihood Ratio Tests Under Nonstandard Conditions.” *Journal of the American Statistical Association* 82 (398): 605–10. <https://doi.org/10.1080/01621459.1987.10478472>.





Vaart, Aad W. van der. 1998. *Asymptotic Statistics*. Cambridge University Press.





Wald, Abraham. 1949. “Note on the Consistency of the Maximum Likelihood Estimate.” *Annals of Mathematical Statistics* 20 (4): 595–601. <https://doi.org/10.1214/aoms/1177729952>.




