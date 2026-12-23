# The question

For $t\in\mathbb R^n$ let $D_t=\operatorname{diag}(e^{t_1},\ldots,e^{t_n})$. In the discussion after Theorem 14 of (Eskenazis, Nayar, and Tkocz 2018), p. 2917, the authors ask whether the assumption that $\log Y_i$ is log-concave can be omitted for the strong B-inequality for a product of laws of $X_i=Y_iZ_i$, where $Y_i>0$ is independent of the standard Gaussian $Z_i$.



**Theorem 1**. *Let $\mu$ be any mixture of nondegenerate centered diagonal Gaussian laws, $K$ an origin-symmetric convex body, $0<\lambda<1$, and $t_0,t_1\in\mathbb R^n$. Set $R=\exp(\|t_1-t_0\|_1)$ and, for $R>1$, let $$B=\frac{R^\lambda-1}{R-1},\quad A=1-B,\qquad
 c_\lambda(R)=
 \left(\frac{A}{1-\lambda}\right)^{1-\lambda}
 \left(\frac B\lambda\right)^\lambda .$$ With $c_\lambda(1)=1$, one has $$\mu(D_{(1-\lambda)t_0+\lambda t_1}K)
 \ge c_\lambda(R)\mu(D_{t_0}K)^{1-\lambda}
                  \mu(D_{t_1}K)^\lambda.$$ The factor is sharp over this class, even for dimension one and two-point mixing. At $\lambda=1/2$ it equals $\operatorname{sech}(\|t_1-t_0\|_1/4)$.*



# Proof

For a fixed diagonal Gaussian component $\gamma$, let $g(t)=\gamma(D_t K)$. The Gaussian strong B-inequality (Cordero-Erausquin, Fradelizi, and Maurey 2004), after diagonal rescaling of $K$, implies that $g$ is log-concave. Increasing coordinate $t_i$ by $h\ge0$ gives a ratio between $1$ and $e^h$. Indeed the transformed Gaussian covariance decreases in that coordinate, and Anderson’s inequality (Anderson 1955) implies the lower bound. The upper bound follows by changing variables in the Gaussian integral; the density of a centered diagonal Gaussian can only decrease under stretching one coordinate. Along a coordinate path from $t_0$ to $t_1$, putting $a=\exp\sum_{t_{1i}<t_{0i}}(t_{1i}-t_{0i})$, we obtain $$a\le g(t_1)/g(t_0)\le aR.$$ Tilt the mixing law by $g(t_0)$ and write $U=g(t_1)/(ag(t_0))$. Its support is in $[1,R]$. Averaging the conditional strong B-inequality yields the ratio lower bound $\mathbb E U^\lambda/(\mathbb EU)^\lambda$. By concavity, $U^\lambda\ge A+BU$. The minimum of $(A+Bm)/m^\lambda$ on $1\le m\le R$ occurs at $m=\lambda A/((1-\lambda)B)$ and is $c_\lambda(R)$. The minimizer is interior by strict concavity of $u^\lambda$, and the factor is strictly below one for $R>1$.

For sharpness use $K=[-1,1]$, $t_0=0$, $t_1=\log R$ in dimension one. Write $h_\sigma(s)=\Pr(|\sigma Z|\le s)$. As $\sigma\downarrow0$, $h_\sigma(e^t)/h_\sigma(1)\to1$ for fixed $t$; as $\sigma\uparrow\infty$ this ratio tends to $e^t$. Choose a mixture of small and large variance with weights so that the large-variance component under the tilted law has probability $(m-1)/(R-1)$, where $m$ is the minimizing mean above. The ratios at the two endpoints and the intermediate point then converge to the chord bound with equality. This proves the claimed optimal constant and, by strictness, supplies finite two-component mixtures violating log-concavity.

For example take $\sigma_s=0.1$, $\sigma_l=100$, $R=4$, and choose mixture weights so that the large component has tilted probability $1/3$ at $t=0$. Chebyshev’s inequality gives $h_{\sigma_s}(1)\ge0.99$. The small-component ratio at $s=2$ is at most $100/99$, and at $s=4$ at least one. Direct comparison of the Gaussian density on $[-s,s]$ gives $h_{\sigma_l}(2)/h_{\sigma_l}(1)<2.001$ and $h_{\sigma_l}(4)/h_{\sigma_l}(1)>3.996$. Hence $g_\mu(\log 2)/g_\mu(0)<1.341$ while $g_\mu(\log 4)/g_\mu(0)>1.998$. Squaring the former bound disproves midpoint log-concavity.

# Related work

The Gaussian strong B-inequality and Anderson’s covariance comparison are the ingredients of the proof. The defect calculation concerns arbitrary mixing, including dependent diagonal scales. It does not assert the same sharp constant for every prescribed higher-dimensional direction.

# AI Usage

OpenAI Dot found the original question, derived the two-scale counterexample and the optimal defect bound, and screened the literature.

# AI Reviewers

An independent OpenAI Dot review checked the original statement, conditional Gaussian inequalities, chord extremum and limiting sharpness. No formal proof assistant was used.





Anderson, Theodore W. 1955. “The Integral of a Symmetric Unimodal Function over a Symmetric Convex Set and Some Probability Inequalities.” *Proceedings of the American Mathematical Society* 6: 170–76.





Cordero-Erausquin, Dario, Matthieu Fradelizi, and Bernard Maurey. 2004. “The (b) Conjecture for the Gaussian Measure of Dilates of Symmetric Convex Sets and Related Problems.” *Journal of Functional Analysis* 214 (2): 410–27.





Eskenazis, Alexandros, Piotr Nayar, and Tomasz Tkocz. 2018. “Gaussian Mixtures: Entropy and Geometric Inequalities.” *Annals of Probability* 46 (5): 2908–45. <https://doi.org/10.1214/17-AOP1242>.




