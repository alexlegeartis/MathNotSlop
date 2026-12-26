# The global Simpson reversal frequency in Farey sequences

Original: Rasa Šleževičienė-Steuding and Jörn Steuding, *Simpson’s paradox in the Farey sequence*, Integers 6 (2006), Article A04, pp.8–9, https://emis.de/ft/19373#page=9. They define the global proportion λ(n) as the number of ordered quadruples of Farey fractions (a/b,A/B,c/d,C/D) with a/b<A/B, c/d<C/D and (a+c)/(b+d)>(A+C)/(B+D), divided by the number obeying just the first two inequalities. They ask whether λ(n) has a positive limit, estimating around .04 from numerical values. A later Farey-sequence monograph discussion repeats the conjecture. We prove that the displayed ratio converges to an exact positive constant; we also separately resolve the unweighted average conditional probability suggested by their preceding prose, whose limit is indeed close to .04.

## Theorem
For the exact ratio λ(n) defined on p. 8,
\[
 \lim_{n\to\infty}\lambda(n)=\frac54-\frac{16}{9}\log2
 =0.0177383456712083388\ldots.
\]
If instead upper target fractions are drawn uniformly, then each lower fraction uniformly among fractions less than its respective target, the limiting reversal probability is the positive constant
\[
 \Lambda=\frac12\int_{0<u<v<1}
 \frac{(v-u)^2\log(v/(v-u))\,v(1-v)}
 {\max(u,1-u)^4\max(v,1-v)^4}\,du\,dv .
\]
This integral equals \(4\pi^2/9+(8/3)(\log2)^2-(14/3)\log2-517/216=0.03949352091221\ldots\), as evaluated below. Neither positive-limit statement depends on numerics.

## 1. The Farey sampling limit
For a uniformly selected element a/b of \(F_n\), the vector (a/n,b/n) converges in law to the uniform probability measure on the triangle \(0\le a\le b\le1\). This follows by Möbius inversion of visible integer lattice points: for any axis-aligned rectangle intersected with the triangle, \(\#\{(a,b)\in nD\cap \mathbb Z^2:\gcd(a,b)=1\}=\operatorname{area}(D)n^2/\zeta(2)+O(n\log n)\). Indeed for each common divisor e the point count equals \(\operatorname{area}(D)(n/e)^2+O(n/e+1)\); summing errors and the tail of \(\sum\mu(e)/e^2\) gives the bound. Such sets determine the weak limit, and the endpoints 0/1 and 1/1 are negligible. Changing variables to \(x=a/b,t=b/n\) gives joint density \(2t\) on the unit square, so the value x is uniform and independent of the normalized denominator t, which has density \(2t\) on [0,1].

Take four independent draws. The strict comparison events defining λ have boundary measure zero under the continuous limiting laws: the pairwise ties do, and so does equality of mediants, which for fixed nonzero denominators is one affine hyperplane in the four values. Thus the exact count ratio converges to the conditional probability of the reversal given the pairwise inequalities, since that denominator probability is 1/4.

Let \(x_1=a/b,\ x_2=A/B,\ x_3=c/d,\ x_4=C/D\), in the limiting model, and put \(u=b/(b+d)\), \(v=B/(B+D)\). The weights are independent of all four values and each has density
\[
 f(u)=\frac{u(1-u)}{\max(u,1-u)^4},\quad 0<u<1.
\]
To see this, write independent denominator variables as \(ut,(1-u)t\); their joint density after the Jacobian is \(4u(1-u)t^3\) and \(0<t<1/\max(u,1-u)\). Integrating t yields f.

## 2. Only disjoint value intervals can reverse
Condition on \(x_1<x_2,\ x_3<x_4\). Six strict total orders are equally likely. A reversal requires the maximum of the two lower values to exceed the minimum of the two upper values, since the mediants are convex combinations. Therefore only the two orders \(x_3<x_4<x_1<x_2\) and \(x_1<x_2<x_3<x_4\) can reverse. Their contributions are equal by interchanging the pairs.

For the first order define gaps \(g_1=x_4-x_3,\ g_2=x_1-x_4,\ g_3=x_2-x_1\). The reversal is equivalent to
\[
 (u-v)g_2>(1-u)g_1+v g_3.
\]
It requires u>v. The spacings of four ordered independent uniform values, including the two endpoint spacings, are jointly Dirichlet(1,1,1,1,1), by the constant density of the uniform order statistics on the increasing simplex. Equivalently they are five independent exponential random variables of mean one divided by their sum. Our event is homogeneous, so its probability conditional on u>v and this order is
\[
 \mathbb E\exp\left(-\frac{(1-u)E_1+vE_3}{u-v}\right)
 =\frac{(u-v)^2}{u(1-v)}.
\]
Here \(E_1,E_3\) are independent mean-one exponentials, and we integrated the independent exponential tail of the middle gap. Averaging the two equally weighted orders gives
\[
 \lim\lambda(n)=\frac13\int_{0<v<u<1}
 \frac{(u-v)^2(1-u)v}{\max(u,1-u)^4\max(v,1-v)^4}\,du\,dv .\tag{1}
\]
The integrand is positive on the interior, proving positivity already.

## 3. Evaluation of the literal ratio
The symmetry \((u,v)\mapsto(1-v,1-u)\) leaves the integrand in (1) invariant. The two regions where both coordinates are below, or both above, 1/2 give the same integral A; the remaining rectangle gives B:
\[
 A=\int_0^{1/2}\int_0^u
    \frac{(u-v)^2 v}{(1-u)^3(1-v)^4}\,dv\,du,
 \quad
 B=\int_{1/2}^1\int_0^{1/2}
    \frac{(u-v)^2(1-u)v}{u^4(1-v)^4}\,dv\,du.
\]
The inner integrals are respectively
\[
 \frac{-u^3/6-u^2/2+u+(1-u)\log(1-u)}{(1-u)^4},
 \qquad
 \frac{-5u^3+9u^2-9u+5+6(u-1)\log 2}{6u^4}.
\]
These follow by expanding \((u-v)^2\) and using \(s=1-v\), and their outer integrals give
\[
 A=\frac{23}{18}-\frac{11}{6}\log2,\qquad
 B=\frac{43}{36}-\frac53\log2.
\]
Substituting in (1) yields the claimed \((2A+B)/3=5/4-(16/9)\log2\).

## 4. Alternative sampling convention
The preceding prose in the source speaks of choosing upper target fractions randomly. If each pair of lower fractions is subsequently chosen uniformly below those targets, instead of giving equal weight to all quadruples, this produces a different conditional law. The empirical Farey joint measures converge as above; the lower-uniform law truncated below any fixed positive target converges to the uniform value on [0,target] independent of the denominator. The convergence holds for target values varying in any compact subinterval of (0,1], since weak convergence to a continuous limiting measure gives convergence of the distribution functions of the value/denominator vector uniformly over rectangular lower and upper thresholds. Thus the joint sampling law converges too, by approximation of bounded continuous test functions with rectangular step functions and excluding upper values below ε, which cost O(ε) probability. The resulting mediant-comparison boundary has probability zero for the same hyperplane reason as before. This proves convergence of the unweighted sampling rule.

By symmetry order the upper targets A<C (here A,C denote the real fraction values), and their ratio \(x=A/C\) is uniform on [0,1], independent of the denominator weights and the two independent uniform relative lower values. Write lower values as \(A(1-r),C(1-s)\) for independent uniform r,s. With u and v now the weights of the lower target A on the left and right mediant, the reversal inequality is
\[
 (v-u)(1-x)>uxr+(1-u)s.
\]
It requires v>u. Put a=v-u and \(x_0=a/v\). For fixed x,r, the allowed interval of s has length \([a(1-x)-uxr]_+/(1-u)\), never exceeding one. Integrating over r gives
\[
 \frac1{1-u}
 \begin{cases}
 a(1-x)-ux/2,&0\le x\le x_0,\\
 a^2(1-x)^2/(2ux),&x_0<x\le1.
 \end{cases}
\]
Integrating x and simplifying gives precisely
\[
 \frac{(v-u)^2}{2u(1-u)}\log\frac{v}{v-u}.
\]
Multiplying by the densities f(u)f(v) and integrating u<v proves the formula for Λ. It is finite because it is a probability, and positive because the integrand is positive on the interior.

The source's printed numerical values .03755, .03750, .03847 for n=10,20,30 do not match its displayed λ formula: a direct exact enumeration of all allowed ordered pairs for the displayed strict conditions gives 6496/528², 1293026/8256², 26959216/38781², respectively (about .02330, .01897, .01793). These diagnostics are not used in the proof. The distinct unweighted limiting probability is close to .04, so the numerical guess is consistent with the alternative sampling convention. We do not infer which algorithm the authors used; their numerical methodology is not specified. Our main theorem concerns the explicit formula on p.8, not their previously solved fixed-target asymptotics. We count one original whole question; the alternative convention result clarifies the source discrepancy, not an additional independent problem. No prize claim.

## Exact evaluation of the alternative integral

In the inner integral substitute w=v-u. Write a=1-v. On the region v<1/2 the inner primitive is
\[
\frac1{3a}\left[\frac{w^3}{(w+a)^3}\log\frac vw+\log(w+a)+\frac{2a}{w+a}-\frac{a^2}{2(w+a)^2}\right].
\]
The inner bounds 0,w=v give \([-\log a+2a-a^2/2-3/2]/(3a)\). Multiplying by the outer density \(v/(2a^3)\) and integrating over v gives \(A_1=-7/54+7\log2/36\). For v>1/2, split u below and above 1/2; the two inner integrals are
\[
\frac{-8(v-1/2)^3L_v+\log2-2a+3a^2/2}{3a},
\qquad
\frac{8(v-1/2)^3L_v+3/2+2v^2-4v+\log(2v)}{3v},
\]
where \(L_v=\log(v/(v-1/2))\). These follow by integration by parts using the primitive \(w^3/[3v(v-w)^3]\) for the second denominator. Multiply both by \(a/(2v^3)\). The terms without \(L_v\) integrate to \(B_1=-17/216+7\log2/36\); the rest is \(-J/6\), where \(J=\int_0^1t^4(2-t)^{-2}\log(2/t)dt\) after \(t=2-1/v\). The rational decomposition is \(t^2+4t+12-32/(2-t)+16/(2-t)^2\). The polynomial contribution is \(43\log2/3+118/9\), while the two nonpolynomial integrals are \((\log 2)^2+\operatorname{Li}_2(1/2)\) and \(\log2\), respectively. The standard reflection identity gives \(\operatorname{Li}_2(1/2)=\pi^2/12-(\log2)^2/2\). Thus \(J=91\log2/3+118/9-16(\log2)^2-8\pi^2/3\), and \(\Lambda=A_1+B_1-J/6\) gives the formula above.

The finite diagnostic counts can be reproduced without floating-point comparisons by the following standard-library Python code (the n=30 run may be slow; it is not needed for the proof):
```python
from fractions import Fraction
from itertools import combinations
from math import gcd, comb
for n in (10, 20, 30):
    F = sorted(Fraction(a,b) for b in range(1,n+1)
               for a in range(b+1) if gcd(a,b)==1)
    count=0
    for x0,x1,x2,x3 in combinations(F,4):
        a=x0.numerator+x2.numerator
        b=x0.denominator+x2.denominator
        c=x1.numerator+x3.numerator
        d=x1.denominator+x3.denominator
        count += 2*(a*d > b*c)
    print(n,count,comb(len(F),2)**2)
```

Independent root review: PASS on the exact question, limiting law, order and spacings argument and both sampling rules. The fully evaluated alternative integral was added with explicit elementary/dilogarithm calculation. No human or Lean verification claimed.

Priority completed: the source primary pp8–9 and Guthery 2011 p34 repetition were checked. Current MathNotSlop main no source/title hit; full LTS 91,297 records only unrelated numeric substring hits; direct EulerSolve complete catalogue of 482 headings no hit; aiXiv and ProbXiv exact three queries returned zero; indexed current literature and Zenodo/Hexagon no exact prior found.

