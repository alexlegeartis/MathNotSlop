::: slopquestion
Under the hypotheses of Theorem 3.3, can the permanent ratio of the least majorization exponent be inserted as the lower bound for the homogeneous polynomial ratio?
:::

For nonnegative exponent vectors with common sum $\gamma$ let $M_\alpha(x)=\operatorname{per}[x_j^{\alpha_i}]/n!$. Write $f=\sum_\alpha \lambda_\alpha M_\alpha$ with nonnegative coefficients not all zero and a majorization chain of exponents with least member $\alpha$. Under the source ordering ($X_2>0$, both $X_2$ and $X_1/X_2$ coordinatewise nondecreasing), the additional conjectured comparison is $$\frac{M_\alpha(X_1)}{M_\alpha(X_2)}\le\frac{f(X_1)}{f(X_2)}.$$ The weaker bound of the authors' established Theorem 3.3 remains valid.

# Exact counterexample

Choose $n=3$, $\gamma=5$, $\alpha=(3,1,1)\prec\beta=(3,2,0)$ and $f=(M_\alpha+M_\beta)/2$. These are ordered partitions listed by the source itself. Let $X_2=(1,1,4)$ and $X_1=(1,1,8)$. Both ordering hypotheses hold. For $x=(1,1,t)$ one has $M_\alpha(x)=(t^3+2t)/3$ and $M_\beta(x)=(t^3+t^2+1)/3$. Thus $$\frac{M_\alpha(X_1)}{M_\alpha(X_2)}=\frac{176}{24}=\frac{22}{3}
>\frac{176+577/3}{24+27}=\frac{65}{9}=\frac{f(X_1)}{f(X_2)}.$$ All exponents can be made positive by adding the all-ones vector to both; continuity permits strict coordinate ordering and strict quotient ordering.

# Exact dimension dichotomy

For $n=2$, sorted exponents have the form $(\gamma/2-d,\gamma/2+d)$, where majorization orders $d\ge0$. At positive $x$, $$M_d(x)=(x_1x_2)^{\gamma/2}\cosh(d|\log(x_2/x_1)|).$$ Under coordering, $u=|\log(x_2/x_1)|$ increases from $X_2$ to $X_1$. If $d'\ge d$, the logarithmic derivative of $\cosh(d'u)/\cosh(du)$ is $d'\tanh(d'u)-d\tanh(du)\ge0$. Thus the least exponent ratio is smallest. Since $f(X_1)/f(X_2)$ equals the weighted average of all exponent ratios, with weights proportional to $\lambda_\alpha M_\alpha(X_2)$, the conjectured comparison holds. Zeros in the quotient follow by continuity (with ordinary polynomial convention $0^0=1$). For every $n\ge3$ append zero exponents to the two vectors in the counterexample. More generally, if $\alpha\prec\beta$ are not permutations and share a unique maximal entry $m$, on $x(t)=(1,\ldots,1,t)$ write $$q(t)=\frac{M_\beta(x(t))}{M_\alpha(x(t))}=\frac{\sum_i t^{\beta_i}}{\sum_i t^{\alpha_i}}.$$ Strict Karamata gives $q(t)>1$ for $t>1$, but $q(t)\to1$ at infinity. Thus some $1<t<s$ have $q(s)<q(t)$. The ordered pair $(x(s),x(t))$ then refutes the conjecture for every two-term mixture $f=(1-w)M_\alpha+wM_\beta$, $0<w<1$. Positive real exponents can be scaled to any prescribed degree, with inverse power scaling of $s,t$.

# Sharp ray loss

In the two-term shared-maximum ray family (not necessarily unique maxima), $1\le q(t)\le n-1$ for $t\ge1$. Indeed the least exponent of $\beta$ is at most that of $\alpha$; dividing by $t^m$ and writing $u=t^{\alpha_n-m}$ in descending order, we get a numerator at most $n-1+u$ and denominator at least $1+u$. The inequality is sharp in its limiting effect on ratios: $$\frac{M_\alpha(x(s))/M_\alpha(x(t))}{f(x(s))/f(x(t))}
=\frac{1-w+wq(t)}{1-w+wq(s)}\le1+(n-2)w.$$ For $n\ge3$ take integers $L\to\infty$, $m=(n-1)L+1$, $a=(n-2)L$, and $\alpha=(m,a,\ldots,a)$, $\beta=(m,m-1,\ldots,m-1,0)$. These share maximal entries and satisfy majorization by their equal sums and partial-sum inequalities. Then $$q(t)=\frac{1+(n-2)t^{-1}+t^{-m}}{1+(n-1)t^{a-m}}.$$ At $t=\exp(m^{-1/2})$ this tends to $n-1$, while at $s=\exp(m^{1/2})$ it tends to 1. Hence the factor is sharp. For $n=2$ it is one. There is no dimension-independent factor for the full conjectured comparison, even restricted to this ray family. The best coefficient-uniform replacement for a fixed chain and points is simply the minimum of the individual permanent ratios, by the weighted-average identity. Ordinary Muirhead and the published bounds of Theorem 3.3 are not contradicted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the exact pair, all-dimensional obstruction, and sharp shared-maximum ray construction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the original majorization and coordering hypotheses, rational values, two-dimensional monotonicity and sharp ray limit.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
