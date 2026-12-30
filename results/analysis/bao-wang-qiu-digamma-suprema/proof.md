# Certified evaluation of two sharp digamma suprema (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Exact convergent algebraic representations, with uniform certified error, evaluate two sharp digamma suprema in Bao, Wang and Qiu's Open Problem 3.5(1). The maximizers are unique, the two constants are related by an exact parameter shift, and explicit endpoint and large-parameter asymptotics hold. No elementary closed form is claimed.

## Original question

Qi Bao, Miao-Kun Wang and Song-Liang Qiu, *Monotonicity properties of Gaussian hypergeometric functions with respect to the parameter*, Mathematical Inequalities & Applications 25(4) (2022), 1021–1045, [DOI](https://doi.org/10.7153/mia-2022-25-64). [The 2021 preprint, p. 21](https://arxiv.org/pdf/2112.13993v1#page=21) first asks for the first supremum, and [the published Open Problem 3.5(1), p. 1043](https://files.ele-math.com/articles/mia-25-64.pdf#page=23) asks for both. In its equations (2.16), (2.18) and Lemma 2.3(3),(6), the respective quantities are

$$
\lambda_3^*(c)=\sup_{0<a\le c/2}a[\psi(c-a)-\psi(a)]\quad(c>1)
$$

and

$$
\overline\lambda_6(c)=\sup_{0<a\le c/2}a[\psi(c+1-a)-\psi(a)]\quad(c>0).
$$

For $c\le1$ the first supremum is already known to equal $1$. The separate part (2) on $\overline\lambda_{10}$ has an [existing answer by TruReTuring](https://www.trureturing.org/research/bao-wang-qiu-2022-elliptic-tail-exponent/) (release 36a49830636b) and is not part of this result.

## Complete mathematical proof

### 1. A single function gives both constants
For d>0 let
$
H_d(a)=a[\psi(d-a)-\psi(a)]\quad(0<a\le d/2),\qquad H_d(0)=1,
$
and define $\Lambda(d)$ on all d>0 as its sharp supremum including the continuous endpoint. The standard digamma series (source Eq. (1.14)) gives, on the whole closed interval,
$
H_d(a)=1-\frac{a}{d-a}+\sum_{n=1}^\infty\left[\frac a{n+a}-\frac a{n+d-a}\right].
\tag{1}
$
Indeed the n=0 reciprocal difference multiplied by a is $1-a/(d-a)$, and the difference of remaining terms is $a(d-2a)/[(n+a)(n+d-a)]$. Its uniform nonnegative bound is $d^2/(8n^2)$. Thus the series converges uniformly up to 0. On compact d-intervals in (0,∞), the first derivatives of the summands converge uniformly: each $n/(n+a)^2=1/n+O_d(n^{-2})$, and $(n+d)/(n+d-a)^2=1/n+O_d(n^{-2})$, uniformly in 0≤a≤d/2. Second derivatives similarly have summable bounds. In particular
$
H_d''(a)=-\frac{2d}{(d-a)^3}
-2\sum_{n\ge1}\left[\frac{n}{(n+a)^3}+\frac{n+d}{(n+d-a)^3}\right]<0.
\tag{2}
$
The upper endpoint derivative is $-d\psi'(d/2)<0$. Expanding the digamma function at 0, or differentiating (1), gives $H_d'(0)=\psi(d)+\gamma$, whose sign is the sign of d−1 because $\psi(1)=-\gamma$, $\psi'>0$. Consequently $\Lambda(d)=1$ when 0<d≤1 (supremum approached as a→0, not attained in original open-left domain). For d>1 there is a unique strict interior maximizer u(d), with H'_d(u)=0 and Λ(d)>1. It depends real-analytically on d>1 by the analytic implicit-function theorem, since H_d''(u)<0. Also Λ is strictly increasing on (1,∞): fix u(d)>0 and increase d, so ψ(d−u) increases and u remains admissible.

The second requested supremum uses H_{c+1} restricted to 0<a≤c/2 rather than its full interval 0<a≤(c+1)/2. At b=c/2>0, the recurrence of ψ and its derivative implies
$
H_{c+1}'(b)=\psi(b+1)-\psi(b)-b[\psi'(b+1)+\psi'(b)]
=2/b-2b\psi'(b)<0,
$
since $\psi'(b)=\sum_{n=0}^\infty(n+b)^{-2}>1/b^2$. Its unique maximizer therefore lies strictly below b. Hence the exact requested constants are
$
\boxed{\lambda_3^*(c)=\Lambda(c)\quad(c>1),\qquad
\bar\lambda_6(c)=\Lambda(c+1)\quad(c>0).}
\tag{3}
$
In particular the second is greater than the first for c>1, and greater than 1 for every c>0. The v1 preprint wrote an unshifted equality for part (6) after switching a fixed parameter to a joint supremum, whereas the published Lemma 2.3(6) only asserts ≥1. Equation (3) gives the actual fixed-parameter relation, without relying on that v1 step.

### 2. Exact algebraic approximants, explicit uniform error and no transcendental evaluations
For d>0 and integer N≥1 define the finite rational function
$
R_{d,N}(a)=1-\frac a{d-a}+\sum_{n=1}^N\frac{a(d-2a)}{(n+a)(n+d-a)}.
$
Define a_{d,N}=0 if
$
R_{d,N}'(0)=-1/d+\sum_{n=1}^N(1/n-1/(n+d))\le0;
$
otherwise define it as the unique zero in (0,d/2) of the rational function
$
D_{d,N}(a)=-\frac d{(d-a)^2}+
\sum_{n=1}^N\left[\frac n{(n+a)^2}-\frac{n+d}{(n+d-a)^2}\right].
\tag{4}
$
Existence and uniqueness are explicit: R'' is the truncated strictly negative series (2); D_{d,N}(d/2) equals $-\sum_{n=0}^N d/(n+d/2)^2<0$. Thus a_{d,N} is uniquely specified by rational operations, comparisons and a polynomial root in a known interval after clearing positive denominators. For rational (or real algebraic) d, both a_{d,N} and $L_{d,N}:=R_{d,N}(a_{d,N})$ are real algebraic. No special-function optimization remains.

Every summand omitted from (1) is nonnegative for a∈[0,d/2], and by maximizing the elementary quadratic a(d−2a) we have
$
0\le H_d(a)-R_{d,N}(a)
\le\frac{d^2}{8}\sum_{n>N}n^{-2}\le\frac{d^2}{8N}.
\tag{5}
$
Strict concavity verifies that R's maximum on the interval is precisely L_{d,N}, not another local stationary value. Comparing at their maximizing points proves the certified formula
$
\boxed{\Lambda(d)=\lim_{N\to\infty}L_{d,N},\qquad
L_{d,N}\le\Lambda(d)\le L_{d,N}+\frac{d^2}{8N}.}
\tag{6}
$
The lower approximants increase nonstrictly with N, as each R_{d,N} increases pointwise. This is an exact convergent representation in finite algebraic terms, not a renamed digamma supremum; choosing $N=\lceil d^2\rceil 2^j$ gives width at most $2^{-j}/8$, uniformly over all d>0. For d>1, also (2) gives $H_d''\le-2/d^2$, hence strong concavity gives $|a_{d,N}-u(d)|\le d^2/\sqrt{8N}$ by (5). This remains true if a_{d,N}=0.

For clarity, even the algebraic root need not be evaluated by a polynomial solver. If D(0)>0, do k exact bisections on [0,d/2] with its known strict decreasing sign, and set b to the resulting midpoint (an exact zero terminates). Otherwise set b=0. Uniformly on this interval
$
|R_{d,N}''(a)|\le 16/d^2+6\zeta(2)=16/d^2+\pi^2,
$
because n/(n+a)^3≤1/n² and (n+d)/(n+d−a)^3≤2/n² for n≥1, and the n=0 term is ≤16/d². When the root is interior, Taylor's theorem at it gives
$
0\le\Lambda(d)-R_{d,N}(b)
\le d^2/(8N)+(16+\pi^2d^2)/2^{2k+5}.
\tag{7}
$
Here the interval after k bisections has width d/2^{k+1}, and midpoint distance at most d/2^{k+2}. If b=0 is the known maximizing endpoint, the second term is unnecessary. All finite arithmetic for rational d is rational, including certified error if replacing π² by 10. Thus arbitrarily many digits of either requested constant can be certified with a prescribed bound for every parameter. This does not claim an elementary closed form.

### 3. Behavior at both ends, including explicit constants

Near d=1 from above, put δ=d−1. The recurrence ψ(a)=ψ(1+a)−1/a and analyticity at 1 give
$
H_{1+\delta}(a)=1+a[\psi(1+\delta-a)-\psi(1+a)].
$
The right hand side is analytic on a neighborhood of (δ,a)=(0,0). Its derivative in a is $\zeta(2)(\delta-4a)+O((|\delta|+|a|)^2)$ because $\psi'(1)=\zeta(2)$; its second derivative in a at (0,0) is $-4\zeta(2)$. The implicit-function theorem gives a unique analytic solution a=δ/4+O(δ²) near zero, positive and less than (1+δ)/2 for small δ>0; strict concavity identifies it as u(d). Substituting the same Taylor expansion yields
$
u(1+\delta)=\delta/4+O(\delta^2),\qquad
\Lambda(1+\delta)=1+\frac{\pi^2}{48}\delta^2+O(\delta^3).
\tag{8}
$
This gives in particular λ6(c)=1+π²c²/48+O(c³) as c↓0.

At d→∞, write t=a/d. For any compact subinterval of (0,1/2), the standard positive-real asymptotic expansions
$\psi(z)=\log z-1/(2z)+O(z^{-2})$, $\psi'(z)=1/z+O(z^{-2})$
give uniformly in t there
$
H_d(dt)=d f(t)+g(t)+O(d^{-1}),\quad
H_d'(dt)=f'(t)+O(d^{-1}),
\quad
f(t)=t\log\frac{1-t}{t},\quad
g(t)=\frac12\left(1-\frac{t}{1-t}\right).
\tag{9}
$
The digamma remainder can be bounded by 1/(12z²) from DLMF 5.11.2 and §5.11(ii); trigamma expansion is DLMF 5.15.8. The function f has one critical point in (0,1/2), since
$
f'(t)=\log((1-t)/t)-1/(1-t),\quad
f''(t)=-1/(1-t)-1/t-1/(1-t)^2<0.
$
Let w=W(e^{-1})>0, the unique positive solution of we^w=e^{-1}. Then t0=w/(1+w) is that root: log(1/w)=1+w, and f(t0)=w, g(t0)=(1−w)/2. Choose fixed interior t_-<t0<t_+ in (0,1/2). The derivative approximation in (9) gives positive and negative signs at those two points for all sufficiently large d, and strict concavity then places t_d=u(d)/d in their compact interval. By H'_d(u)=0 and the negative continuous f'' bounded away from zero there, the mean value theorem implies t_d=t0+O(d^{-1}). Taylor's theorem for f, using f'(t0)=0, and Lipschitz estimate for g on this interval give
$
\boxed{u(d)=\frac{dw}{1+w}+O(1),\qquad
\Lambda(d)=dW(e^{-1})+\frac{1-W(e^{-1})}{2}+O(d^{-1}).}
\tag{10}
$
All remainders in (8) follow from analytic Taylor estimates at (0,0); in (9) both arguments dt,d(1−t) are comparable to d uniformly on the chosen compact interval. For λ6 substitute d=c+1, an exact consequence of (3). These asymptotics, strict uniqueness, shifted equality and rational-algebraic approximation with rigorous arbitrary-accuracy error complete the entire requested determination, not just a bound on the unknown supremum.

## Related work

The original Lemma 2.3(3) already establishes the endpoint behavior and the value $1$ for $0<d\le1$. Its part (6) establishes the pointwise identity $\lambda_6(a)=\lambda_3(a)-\lambda_1(a)$ and the two endpoint values. The proof above establishes the fixed-parameter equality of suprema, unique interior maxima and a certified algebraic evaluation. Wen and Ma, *Monotonicity Properties of Gaussian Hypergeometric Functions with Respect to the Parameter*, Pure Mathematics 13 (2023), 3742–3748, [DOI](https://doi.org/10.12677/pm.2023.1312387), Lemma 2.5, p. 3745, reproduce the unknown $\lambda^*$. Bao, Wang and Zhang, *One answer to an open problem on the monotonicity of Gaussian hypergeometric functions with respect to parameters*, RACSAM 116 (2022), article 115, [DOI](https://doi.org/10.1007/s13398-022-01258-w), study the distinct path with fixed $b$ and $c=a+b$. Standard digamma series and expansions are from the [NIST DLMF, §5.7](https://dlmf.nist.gov/5.7), [§5.11](https://dlmf.nist.gov/5.11) and [§5.15](https://dlmf.nist.gov/5.15). No elementary closed-form claim or additional historical count is made.

## AI Usage

OpenAI Dot developed the strict-concavity argument, algebraic approximants, shifted identity and asymptotic formulas.

## AI Reviewers

A separate OpenAI Dot research agent independently verified the original question, all mathematical arguments and relevant prior work.
