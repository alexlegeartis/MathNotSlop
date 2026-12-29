# Original question and result

For $s\in\mathbb R$, define the power mean of two positive numbers by
$$
 A_s(x,y)=
 \begin{cases}
 ((x^s+y^s)/2)^{1/s},&s\ne0,\\
 \sqrt{xy},&s=0.
 \end{cases}
$$
Raïssouli and Sándor posed the following question in Section 5, Problem 1, of their [2016 paper](https://doi.org/10.1186/s13660-016-1212-z), p. 11. For three real numbers $p<r<q$, are there weights $0<\alpha<\beta<1$ such that
$$
 (1-\alpha)A_p+\alpha A_q<A_r<(1-\beta)A_p+\beta A_q?
$$
Their question then asks:

> If the answer is positive, what are the best $\alpha$ and $\beta$?

(Raïssouli–Sándor, p. 11, Problem 1.)

The strict mean-order convention is explicitly defined on p. 2 of the original paper: the inequality must hold for all unequal positive arguments. At $x=y$ all three means agree, so such strict inequalities cannot hold on the diagonal.

Tian, Ha and Xing (2020) subsequently restated the exact question as their Problem 2 and gave sharp answers in the regions $p\ge1/2$ and $q<0$. Other previous work gives sharp bounds in further parameter subfamilies. The result below supplies the remaining all-parameter characterization, using a finite list of stationary values rather than assuming extrema occur at limiting input ratios. We do not claim new results in the known subfamilies.

**Theorem 1.** For every triple $p<r<q$ of real numbers, there exist $0<\alpha<\beta<1$ satisfying the displayed strict double inequality for all unequal positive arguments if and only if $q<0$ or $r>0$. In every case the sharp lower and upper thresholds are given by the finite stationary-root formula in the next sections, with the strict-attainment conditions stated there. There is precisely one triple whose interpolation ratio is constant: $(p,r,q)=(0,1/2,1)$, for which both sharp thresholds equal $1/2$. The thresholds are algebraically determinable for rational parameters and computable to any prescribed accuracy for computable real parameters.

## Reduction and endpoint values

Put $t=\frac12|\log(x/y)|>0$; divide all three means by $\sqrt{xy}$. Define
$$
F_s(t)=\cosh(st)^{1/s}\quad(s\ne0),\qquad F_0(t)=1,\qquad T_s(t)=\tanh(st)
$$
(with $T_0=0$). Then $F_s'=F_s T_s$. The strict power-mean inequality gives $F_p<F_r<F_q$ on $t>0$. The interpolation ratio
$$
R(t)=\frac{F_r(t)-F_p(t)}{F_q(t)-F_p(t)}
$$
therefore belongs to $(0,1)$, and the original two inequalities are exactly $\alpha<R(t)<\beta$ for every $t>0$.

At zero, $\log F_s=(s/2)t^2-(s^3/12)t^4+O(t^6)$, valid also for $s=0$ with zero coefficients. Consequently
$$
F_s=1+\tfrac{s}{2}t^2+\tfrac{s^2(3-2s)}{24}t^4+O(t^6),\qquad
R(0):=\frac{r-p}{q-p}.
$$
At infinity write $c_s=2^{-1/s}$ for $s\ne0$. The exact identity
$$
F_s(t)=c_s e^{\operatorname{sgn}(s)t}(1+e^{-2|s|t})^{1/s}
$$
gives the following disjoint cases. If $q<0$ (all negative), then $R(\infty)=(c_r-c_p)/(c_q-c_p)$. If $r>0$ (hence $q>0$), set $b_s=c_s$ for $s>0$ and $b_s=0$ for $s\le0$; then $R(\infty)=(b_r-b_p)/(b_q-b_p)$. In all remaining cases $r\le0\le q$ (including $q=0$ and $r=0$ separately), $R(\infty)=0$. To see the last statement: if $q>0$, multiply numerator and denominator by $e^{-t}$, so the numerator tends to zero and the denominator to $c_q>0$; if $q=0$, the numerator tends to zero and the denominator to $1$.

The function $c_s$ is strictly increasing on each of the intervals $({-\infty},0)$ and $(0,\infty)$. Thus the first two endpoint formulas lie strictly between zero and one. In precisely these two parameter regimes $R$ extends continuously to the compact interval $[0,\infty]$ with all values in $(0,1)$; its minimum is positive and maximum less than one. Strict weights follow by choosing one smaller than the minimum and one larger than the maximum. In the remaining cases no positive lower weight can work because $R(t)\to0$. This proves the exact existence statement (upper weights still exist, since the maximum is less than one).

## Exact finite specification of the sharp constants and equality cases

Define the following explicit function of a real scalar $t>0$:
$$
H(t)=(F_r T_r-F_p T_p)(F_q-F_p)
       -(F_r-F_p)(F_q T_q-F_p T_p).
$$
For every nonconstant triple let $\mathcal T$ be the positive real roots of $H(t)=0$. This is a finite set, as proved below. Form the finite list
$$
\mathcal C=\{R(0),R(\infty)\}\cup\{(F_r(t)-F_p(t))/(F_q(t)-F_p(t)):t\in\mathcal T\}.
$$
The answer for the best weights is exactly
$$
\boxed{\alpha_*=\min\mathcal C,\qquad \beta_*=\max\mathcal C.}
$$
This expression requires only the real roots of one specified elementary scalar equation, with no maximization over a continuum. It includes the limiting endpoint values even when these are not attained by unequal positive arguments. Indeed $R'=H/(F_q-F_p)^2$; every interior extremum of the continuous extension lies among $\mathcal T$. All unequal positive inputs attaining the lower or upper threshold are exactly those for which $t=\frac12|\log(x/y)|$ is one of the roots with the corresponding extremal value. The endpoint $t=0$ represents equality of inputs and the endpoint $t=\infty$ represents a limit of extreme ratios, never an unequal finite pair.

If $\alpha_*,\beta_*\in(0,1)$, the strict lower inequality admits every $\alpha\in(0,\alpha_*)$, and admits $\alpha=\alpha_*$ if and only if no root in $\mathcal T$ has $R(t)=\alpha_*$. No larger weight works. The upper inequality admits every $\beta\in(\beta_*,1)$, and admits $\beta=\beta_*$ if and only if no root has $R(t)=\beta_*$. No smaller upper weight works. These rules apply separately to each bound even when $\alpha_*=0$, in which case no positive lower weight exists. They also specify the distinction between sharp thresholds (supremal/infimal permissible weights) and attained best strict weights. Nonconstant triples have $\alpha_*<\beta_*$; hence the simultaneous requirement $\alpha<\beta$ holds automatically for admissible weights.

For the constant case discussed below, $\alpha_*=\beta_*=1/2$ and neither endpoint weight is admissible for its strict bound: the strict pairs are exactly $0<\alpha<1/2<\beta<1$.

### Why the stationary equation has finitely many roots

The function $H$ is real analytic on all of $\mathbb R$, including zero. If $R$ is nonconstant, $H$ is not identically zero, so its zeros have no finite accumulation point. We also exclude an infinite sequence tending to infinity.

For each nonzero $s$, the displayed exact expression for $F_s$ is a convergent power series in $u_s=e^{-2|s|t}$ times $c_s e^{\operatorname{sgn}(s)t}$. Likewise
$$
T_s=\operatorname{sgn}(s)\frac{1-u_s}{1+u_s}
$$
has a convergent power series in the same variable. Substituting these in the finitely many products defining $H$ gives an absolutely convergent exponential series for every sufficiently large $t$. Its exponents are contained in a finite union of sets $a+\sum_j m_j\,2|s_j|$, where $a$ comes from the finitely many signed exponential prefactors, $m_j$ are nonnegative integers, and $s_j$ ranges only over the nonzero members of $p,r,q$. In particular the exponents are bounded below and locally finite. Group equal exponents; each group is finite and absolute convergence is preserved. If every grouped coefficient vanished, $H$ would vanish for large $t$, hence identically by analyticity, impossible. Therefore there is a least exponent $\lambda_0$ with nonzero grouped coefficient $h_0$. Absolute convergence at one fixed sufficiently large $t_0$, and dominated convergence after multiplying by $e^{\lambda_0t}$, show
$$
e^{\lambda_0 t}H(t)\longrightarrow h_0\ne0.
$$
Thus $H$ has constant nonzero sign for large $t$. Its root set on the remaining compact real interval is finite, by analyticity and the absence of accumulation at zero. This proves the claim; no assumption about generic exponents or simple roots is used.

### Classification of constant-ratio triples

If $R$ is constant, its value is $k=(r-p)/(q-p)\in(0,1)$ and $F_r=(1-k)F_p+kF_q$. The $t^4$ Taylor coefficients imply
$$
3(r+p)-2(r^2+rp+p^2)=3(q+p)-2(q^2+qp+p^2),
$$
hence $p+r+q=3/2$. Nonadmissible triples are already excluded by the distinct endpoint values zero and $R(0)>0$. All-negative triples are excluded by the sum condition. If $0<p<r<q$, divide the identity by $e^t$. Its slowest decaying nonconstant term has exponent $2p$, from $F_p/e^t$ alone, with nonzero coefficient; this contradicts the identity.

If $p=0<r<q$, the same normalized equality has corrections of leading exponents $1,2r,2q$. The least must occur in at least two terms, so $2r=1$. The sum condition gives $q=1$. Here $F_{1/2}=\cosh(t/2)^2=(1+\cosh t)/2$, proving the constant value $1/2$.

Finally if $p<0<r<q$, the normalized equality has leading corrections with exponents $2,2r,2q$. Again the least must occur twice, forcing $r=1$. The sum condition then gives $q=1/2-p=1/2+|p|>1$. Now $F_1/e^t=(1+e^{-2t})/2$ has only a constant and its exponent-2 term. After subtracting the constant and exponent-2 terms of the alleged equality, the next smallest exponent of the right-hand side is $2q=1+2|p|$, strictly smaller than the next exponent $2+2|p|$ of $F_p/e^t$. Its coefficient from $F_q/e^t$ is nonzero. This again contradicts the identity. No constant triples remain.

### Evaluating the finite answer

For rational $p,r,q$, let $m$ be a common positive denominator and set $z=e^{t/m}>1$. Every $e^{st}=z^{ms}$ is an integer power of $z$; $F_s$ is a positive rational power of a positive Laurent polynomial, and $T_s$ is a rational function of $z$. Consequently the stationary equation is a real-algebraic equation with the positive root branches prescribed explicitly. Introducing positive variables to represent the rational powers and clearing denominators produces polynomial equations and inequalities over the rationals. Real-algebraic quantifier elimination and root isolation therefore determine all the positive-domain roots and all corresponding interpolation values, compare the endpoint values, and decide attainment exactly. The constant triple is separately explicit. This is a finite algebraic specification, not a hidden continuous optimization.

For each fixed triple of computable real parameters, with the applicable sign regime specified, the weights themselves admit certified numerical approximation as follows. In particular, no test of exact equality between arbitrary real inputs is needed within a specified regime. Near zero, a fourth-derivative bound for $F_s$ on $0\le t\le1$ is
$$
M_s=e(1+6|s|+11s^2+4|s|^3).
$$
Indeed $F_s\le e$, $F_s'=F_sT_s$, and $|T_s|,|T_s'|,|T_s''|,|T_s'''|$ are bounded by $1,|s|,2s^2,4|s|^3$ respectively. Differentiate four times using the product rule to get the claimed bound. The Taylor remainders after the quadratic term are bounded by $M_s t^4/24$. For $d=(q-p)/2>0$, $k=(r-p)/(q-p)$, $E_d=(M_p+M_q)/24,\ E_n=(M_p+M_r)/24$, whenever $E_d t^2<d$ this gives
$$
|R(t)-k|\le\frac{(E_n+k E_d)t^2}{d-E_d t^2}.
$$
Thus one can choose a positive cutoff $\epsilon$ making the near-zero error arbitrarily small.

At infinity, the mean-value theorem gives
$$
|(1+u)^{1/s}-1|\le |1/s|\max(1,2^{1/s-1})\,u,\quad0\le u\le1.
$$
In each of the cases above normalize all three $F_s$ by the same factor $e^{-t}$ if $q>0$, $1$ if $q=0$, and $e^t$ if $q<0$. Each normalized term converges to the explicitly stated constant, with a known bound by a constant times a decaying exponential. In particular for $s\ne0$ when the normalized prefactor has exponent zero the error is bounded by $c_s |1/s|\max(1,2^{1/s-1})e^{-2|s|t}$; when its exponent is negative, the whole term is bounded by $c_s\max(1,2^{1/s})$ times that exponential. For $s=0$ the normalization is elementary. The normalized denominator tends to a positive constant, so these explicit error estimates bound the error in $R(t)-R(\infty)$ uniformly on a sufficiently large tail $t\ge T$.

On the compact interval $[\epsilon,T]$, $D=F_q-F_p>0$, and $|D'|\le2e^T$. A sufficiently fine grid, with rigorous evaluation enclosures, therefore finds a strictly positive lower bound $D_{\min}$ for the denominator on the entire interval; refinement terminates by compactness and positivity. As $0<F_r-F_p<D$, the quotient rule then gives $|R'|\le4e^T/D_{\min}$. A grid of spacing smaller than the desired error divided by this Lipschitz bound computes the compact minimum and maximum to that accuracy. Combining this with the two tail estimates computes both sharp weights with certified errors. No exact zero-testing oracle for arbitrary real parameters is asserted.

The approximation of the two weights can also be made uniform over computable triples without prescribing their sign regime. Indeed, for fixed $t>0$, $R(t)$ decreases in each of $p,q$ and increases in $r$, because $F_s$ increases with $s$ and $(b-a)/(c-a)$ decreases in $a,c$ and increases in $b$ for $a<b<c$. The endpoint $R(0)$ is continuous in the parameters, as is $R(\infty)$ by the displayed formulas (noting $c_s\to0$ as $s\downarrow0$ and $c_s\to\infty$ as $s\uparrow0$). Sandwiching nearby triples between rational triples using these monotonicities shows joint continuity also at $t=0,\infty$: take the limit in $t$ for the rational bounds and then shrink their parameter intervals. Hence $R$ is jointly continuous on the compactified $t$-interval locally in the parameter triple, and its minimum and maximum are continuous in that triple. Approximate a computable triple by two rational bounding triples, preserving both strict orderings. Their exactly computable sharp weights bound the desired sharp weights from above and below. Refine the rational bounds until their weight intervals are shorter than the prescribed tolerance; continuity guarantees termination. This does not decide attainment for arbitrary computable parameters, but it does compute both sharp constants.

The finite stationary-root formula is necessary for finding the sharp minimum in some parameter regimes. For example, with $p=1/10,r=1/5,q=3/10$, the quadratic term in $R(t)/R(0)-1$ near zero is
$$
(r-q)(3-2(p+r+q))t^2/12<0.
$$
Thus the ratio initially decreases. Near infinity the slowest correction to the ratio is from $F_p/e^t$, and it makes $R(t)<R(\infty)$ for large $t$: as a function of $F_p/e^t$ the ratio has strictly negative derivative at the limiting constants. Both endpoint values therefore exceed some interior values, so the global minimum is at an actual finite positive stationary root. This illustrates why simply taking the two endpoint constants would not solve the problem.

## Related Work

The exact question was repeated by Tian, Ha and Xing (2020, pp. 7286–7287, Problem 2); their Corollary 4 (p. 7297) gives the sharp answer when $1/2\le p<r<q$ and when $p<r<q<0$, respectively. In our notation, their results are $(\alpha_*,\beta_*)=(R(0),R(\infty))$ and $(R(\infty),R(0))$, with strict inequalities at these thresholds. Although their Remark 4 describes the corollary as an answer to Problem 2, these two stated regions do not exhaust the real triples posed in the original problem. The interior-minimum example above belongs to neither region.

Earlier, Wu and Debnath (2011) and Kouba (2014) studied ratios of differences of power means. In particular, Kouba's Theorem 3.3 gives sharp endpoint bounds for positive $p<r<q$ satisfying $1\le(4r+2p)/3$, on setting its outer power exponent equal to $1$ and taking the reciprocal of its ratio. His Theorem 3.1 and Corollary 3.2 give several further sharp comparisons involving the geometric mean. These are previous results, not consequences first obtained here. For the subfamily including the arithmetic and geometric means, Aliyev (2025, Theorem 1) studies the extrema of $(A-G)/(A_s-G)$ for all orders (and arbitrary numbers of variables), which recovers the corresponding interpolation thresholds by elementary fractional-linear transformations. Aliyev's Lemma 2.1 also gives the general diagonal limit of ratios of differences of power means. The identity $A_{1/2}=(A_0+A_1)/2$ is already recorded in the original paper (p. 3); the uniqueness of this constant-ratio triple is the claim proved here.

Mihoković and Raïssouli (2026; preprint 2024) study a different comparison problem involving the resultant mean-map and asymptotic power orders for sub- and super-stabilizability. That problem is not the linear interpolation of three arbitrary power means. The contribution of the present note is an all-parameter existence criterion and an explicit finite sharp-weight characterization in the remaining parameter regimes, including those with an interior extremum.

## AI Usage

OpenAI Dot’s mathematics research agent developed the endpoint classification, finite stationary-root argument, constant-ratio classification, and certified approximation of the thresholds.

## AI Reviewers

A separate OpenAI Dot mathematics research agent independently checked the original question, all parameter cases, finite-root proof, approximation and equality conditions, and prior literature. The review identified the earlier partial results of Tian–Ha–Xing, Kouba and Aliyev, which are credited explicitly above. No human peer review or formal verification is claimed.

## References

Mustapha Raïssouli and József Sándor (2016). “Sub-super-stabilizability of certain bivariate means via mean-convexity.” *Journal of Inequalities and Applications* 2016:273. [doi:10.1186/s13660-016-1212-z](https://doi.org/10.1186/s13660-016-1212-z).

Jing-Feng Tian, Ming-Hu Ha, Hong-Jie Xing (2020). “Properties of the power-mean and their applications.” *AIMS Mathematics* 5(6):7285–7300. [doi:10.3934/math.2020466](https://doi.org/10.3934/math.2020466).

Shanhe Wu and Lokenath Debnath (2011). “Inequalities for differences of power means in two variables.” *Analysis Mathematica* 37(2):151–159. [doi:10.1007/s10476-011-0203-z](https://doi.org/10.1007/s10476-011-0203-z).

Omran Kouba (2014). “Bounds for the ratios of differences of power means in two arguments.” *Mathematical Inequalities & Applications* 17(3):913–928. [doi:10.7153/mia-17-66](https://doi.org/10.7153/mia-17-66).

Yagub N. Aliyev (2025). “The extremal values of the ratio of differences of means.” *Mediterranean Journal of Mathematics* 22:163. [doi:10.1007/s00009-025-02937-9](https://doi.org/10.1007/s00009-025-02937-9); [arXiv:2405.11947v3](https://arxiv.org/abs/2405.11947v3).

Lenka Mihoković and Mustapha Raïssouli (2026). “Results on comparison and sub/super-stabilizability of some new means.” *Applicable Analysis and Discrete Mathematics* 20(1):1–23. [doi:10.2298/AADM240618001M](https://doi.org/10.2298/AADM240618001M); [arXiv:2405.13618v2](https://arxiv.org/abs/2405.13618v2).
