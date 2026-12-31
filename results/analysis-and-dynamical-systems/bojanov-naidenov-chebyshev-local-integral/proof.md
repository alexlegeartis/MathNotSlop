# Chebyshev derivative integrals on consecutive extremal intervals (2012)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 25 December 2026; revised 31 December 2026

## Abstract

We disprove Bojanov's local integral inequality as recorded by
Naidenov in 2012. A finite Chebyshev expansion obtained from a
Blaschke factor gives a degree-eleven counterexample with rational
coefficients and an explicit convex power. The same family supplies
counterexamples of exact degree $n$ for every $n\ge100000$.

Let $T_n$ be the Chebyshev polynomial of degree $n$,
$T_n(\cos\theta)=\cos(n\theta)$, and put
$\eta_k=\cos((n-k)\pi/n)$ for $0\le k\le n$. These are its
extrema in increasing order. In his account of problems posed by
Borislav Bojanov, [Naidenov, pp. 407–408](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=8)
asks whether, for every real polynomial $P\ne\pm T_n$ of degree
at most $n$ with $\|P\|_{[-1,1]}\le1$, every $1\le k\le n$, and
every strictly increasing convex $\varphi:[0,\infty)\to\mathbb R$,

$$
 \int_{\eta_{k-1}}^{\eta_k}\varphi(|P'(x)|)\,dx
 <
 \int_{\eta_{k-1}}^{\eta_k}\varphi(|T_n'(x)|)\,dx.
$$
We construct a strict reversal on the third interval from the left.
A derivative gap is enough, provided it persists on a subinterval
of positive length: a large convex power will amplify that gap.

**Theorem.**
There is a real polynomial $P\ne\pm T_{11}$ of degree eleven
with rational coefficients and $\|P\|_{[-1,1]}\le1$ for which
$$
 \int_{\eta_2}^{\eta_3}|P'(x)|^{61306}\,dx
 >
 \int_{\eta_2}^{\eta_3}|T_{11}'(x)|^{61306}\,dx.
$$
For each integer $n\ge100000$ there is an admissible polynomial
of exact degree $n$ and a positive integer $p$ giving the same
strict reversal with exponent $p$, on the corresponding third
interval. Thus Problem 2 has a negative answer.

**Proof.**
*The bounded polynomial family.*
Use the recurrence $T_0=1$, $T_1=X$,
$T_{j+1}=2XT_j-T_{j-1}$. For $n\ge1$ and $0<a<1$, put
$$
 e=(1+a)a^{2n},\qquad
 S(w)=a+(1-a^2)\sum_{j=1}^{2n}(-a)^{j-1}w^j.
$$
The finite geometric sum gives
$$
 (1+aw)S(w)=a+w-Kw^{2n+1},\qquad K=(1-a^2)a^{2n}.
$$
If $|w|=1$, then $|a+w|=|1+aw|$ and
$|1+aw|\ge1-a$. Hence $|S(w)|\le1+K/(1-a)=1+e$.
Define
$$
P_{n,a}(X)=\frac{aT_n(X)+(1-a^2)
  \sum_{j=1}^{2n}(-a)^{j-1}T_{|n-j|}(X)}{1+e}.\tag{1}
$$
For $w=\exp(-i\theta)$, the numerator at $X=\cos\theta$ is
$\operatorname{Re}(w^{-n}S(w))$. Thus
$\|P_{n,a}\|_{[-1,1]}\le1$, and its degree is at most $n$.

Multiply the finite identity by $w^{-n}(1+a/w)$ and take real
parts. With $D(X)=1+a^2+2aX$, we obtain the polynomial identity
$$
\begin{split}
 (1+e)DP_{n,a}&=N,\\
 N&=(2a-aK)T_n+T_{n-1}+(a^2-K)T_{n+1}.
 \end{split}\tag{2}
$$
Since $K<a^2$ and $T_{n+1}$ has degree $n+1$,
$N$ has degree $n+1$. As $D$ has degree one,
$P_{n,a}$ has degree exactly $n$.

*The degree-eleven example.*
Take $a=6/11$ and write $P=P_{11,a}$.
For $n=11$ the third interval is
$$
 I=[-\cos(2\pi/11),-\cos(3\pi/11)].
$$
Let $x_0=-8412/10000$ and $J=[x_0,x_0+10^{-8}]$.
We first certify $J\subset I$, and then bound the two derivatives
using rational arithmetic. The following explicit bounds suffice:
$$
0.8412<\cos(2\pi/11)<0.8413,\qquad
 0.6548<\cos(3\pi/11)<0.6549.\tag{3}
$$

For completeness, here are rational certificates for these bounds.
Use $3.141592<\pi<3.141593$ and, for $0\le u\le1$,
$|\cos u-(1-u^2/2)|\le5u^4/96$ (Taylor's inequality).
For $m=2,3$ set $u=m\pi/(11\cdot128)$ and enclose it
between $l$ and $h$ by substituting the two bounds for $\pi$.
Let $B=10^{14}$. Start with
$$
 L_0=B^{-1}\lfloor B(1-h^2/2-5h^4/96)\rfloor,\qquad
 U_0=B^{-1}\lceil B(1-l^2/2+5h^4/96)\rceil.
$$
Repeat the double-angle formula seven times, rounding outwards:
$$
 L_{r+1}=B^{-1}\lfloor B(2L_r^2-1)\rfloor,\qquad
 U_{r+1}=B^{-1}\lceil B(2U_r^2-1)\rceil.
$$
All intermediate lower bounds are positive, so squaring preserves
the bounds. The endpoint numerators over denominator $B$ are
| $m$ | $BL_0$ | $BU_0$ |
|–-:|–-:|–-:|
| 2 | 99999004307059 | 99999004311824 |
| 3 | 99997759685074 | 99997759707413 |

| $m$ | $BL_7$ | $BU_7$ |
|–-:|–-:|–-:|
| 2 | 84125292220446 | 84125366116097 |
| 3 | 65485794250112 | 65486117094232 |
These give (3). In particular $J\subset I\subset[-1,1]$
and $x^2\in[21/50,36/50]$ on $I$.

To bound $T_{11}'$, write $T_{11}'(X)=G(X^2)$, where the
Chebyshev recurrence gives
$$
 G(u)=11264u^5-25344u^4+19712u^3-6160u^2+660u-11.
$$
For each $j=21,\ldots,35$, transform $u=(j+t)/50$,
$0\le t\le1$, and write
$$
 G((j+t)/50)=\sum_{\ell=0}^5 b_{j\ell}
                \binom5\ell t^\ell(1-t)^{5-\ell}.
$$
The coefficients can be found by expansion in the Bernstein basis:
$$
 b_{j\ell}=\sum_{m=0}^{\ell}
    \frac{\binom\ell m}{\binom5m}
    \frac{G^{(m)}(j/50)}{m!\,50^m}.
$$
The weights are nonnegative and sum to one. The integer maxima
$9765625\max_{0\le\ell\le5}|b_{j\ell}|$ are as follows,
computed by this displayed formula:
| $j$ | Maximum | $j$ | Maximum | $j$ | Maximum |
|–-:|–-:|–-:|–-:|–-:|–-:|
| 21 | 17726489 | 26 | 149056039 | 31 | 148778927 |
| 22 | 49428511 | 27 | 160705061 | 32 | 127848589 |
| 23 | 79802173 | 28 | 164953723 | 33 | 98588611 |
| 24 | 107421875 | 29 | 165013365 | 34 | 61664273 |
| 25 | 130925377 | 30 | 161115625 | 35 | 30256523 |
Every entry is at most $16.91\cdot9765625$. Consequently
$$
|T_{11}'(x)|\le16.91\qquad(x\in I).\tag{4}
$$

For the polynomial $P$ of (1), write
$$
 P(X)=M^{-1}\sum_{m=0}^{11}A_m X^m,\qquad
 M=895432480824202690787843.
$$
Expansion by the same recurrence gives
| $m$ | $A_m$ |
|–-:|–-:|
| 0 | -484787858235594071087435 |
| 1 | -7873706863195845171973176 |
| 2 | 26342267184022707371672350 |
| 3 | 143478345400547291812776120 |
| 4 | -224205466153334719209503600 |
| 5 | -739001551887583320479480832 |
| 6 | 658378094133385120154575520 |
| 7 | 1566471777869157758864512896 |
| 8 | -781195306360704573690922240 |
| 9 | -1463211446569755415763890176 |
| 10 | 322060627850283554552573440 |
| 11 | 500136582840559753791657984 |
The two required rational comparisons are
$$
 \sum_{m=1}^{11}m A_m x_0^{m-1}>16.9228 M,\qquad
 \sum_{m=2}^{11}m(m-1)|A_m|\le376384 M.
$$
The first shows $P'(x_0)>16.9228$; the second bounds $|P''|$ on
$[-1,1]$ by $376384$. By the mean value theorem,
$$
P'(x)>16.9228-376384\cdot10^{-8}>16.918
 \qquad(x\in J).\tag{5}
$$
Also $A_0\ne0$ whereas $T_{11}(0)=0$, so $P\ne\pm T_{11}$.

Put $p=2114\cdot29=61306$. By Bernoulli's inequality,
$$
 \left(\frac{16.918}{16.91}\right)^{2114}
 \ge1+\frac{2114\cdot8}{16910}>2.
$$
Taking the twenty-ninth power yields
$(16.918/16.91)^p>2^{29}>2\cdot10^8$. Since $|J|=10^{-8}$
and $|I|\le2$, inequalities (4)–(5) give
$$
 \int_I |P'|^p\,dx
 \ge10^{-8}(16.918)^p
 >2(16.91)^p
 \ge\int_I |T_{11}'|^p\,dx.
$$
The function $\varphi(t)=t^p$ is strictly increasing and convex
on $[0,\infty)$, as required.

*All degrees $n\ge100000$.*
Now set $c=2\pi$, $t=c/n$, $a=1-t$,
$x_*= -\cos t$, and $I_n=[x_*,-\cos(3\pi/n)]$.
In particular $0<t\le10^{-4}$. At the point $x_*$,
write $\theta=\pi-t$ and $\sigma=(-1)^n$.
The identity $T'_j(\cos\theta)\sin\theta=j\sin(j\theta)$ gives
$$
 \begin{array}{lll}
 T_n(x_*)=\sigma,&T_{n-1}(x_*)=\sigma x_*,
   &T_{n+1}(x_*)=\sigma x_*,\\
 T'_n(x_*)=0,&T'_{n-1}(x_*)=-(n-1)\sigma,
   &T'_{n+1}(x_*)=(n+1)\sigma.
 \end{array}
$$
Differentiate (2), substitute these values and put
$d=D(x_*)$. Multiplication by $-\sigma$ yields
$$
\begin{split}
 -(1+e)\sigma P'_{n,a}(x_*)d^2
 &=n(1-a^2)d-(1-a^2)^2\\
 &\qquad+K(n+1)d-2aK(a+x_*).
\end{split}
$$
Here $a+x_*\le-t+t^2/2<0$ and $d=t^2+2a(1-\cos t)>0$.
Both terms involving $K$ on the right are therefore nonnegative.
Writing $r=(1-a^2)/(nd)$, we deduce
$$
(1+e)|P'_{n,a}(x_*)|\ge r(1-r)n^2.\tag{6}
$$

The small-angle bounds
$\sin s\ge 0.9999s$ for $0\le s\le10^{-4}$
and
$$
 \tfrac{999}{2000}t^2\le1-\cos t\le t^2/2
$$
follow from $s-s^3/6\le\sin s\le s$ and
$1-\cos t=2\sin^2(t/2)$. Since $a\ge 0.9999$,
we have $1.998t^2\le d\le2t^2$.
Using $6.28<c<6.3$, the equality $nt=c$ gives
$$
 0.158\le\frac{(2-t)t}{nd}=r\le 0.160.
$$
The normalization satisfies
$e=(1+a)a^{2n}\le2\exp(-2nt)<2\exp(-12)<0.001$,
since $\exp(1)>2$. Thus (6) implies
$$
 |P'_{n,a}(x_*)|\ge\frac{0.158\cdot 0.84}{1.001}n^2
 >0.1325n^2.
$$

In contrast, for $x=-\cos s\in I_n$, we have
$c/n\le s\le3\pi/n\le10^{-4}$.
With $u=ns-c\in[0,\pi]$,
$$
 |T'_n(x)|=\frac{n\sin u}{\sin s}.
$$
For $u\in[0,\pi]$ we claim $\sin u\le0.1315(c+u)$.
When $u\ge4/3$, the right side exceeds one.
For $u\le4/3$, the double-angle formula and
$\cos(2/3)\ge7/9$ give
$\cos(4/3)\ge17/81>1/6$. Hence $\sin u-u/6$ is
increasing on $[0,4/3]$, so that
$$
 \sin u\le1-(4/3-u)/6\le 0.1315(c+u).
$$
The last comparison uses $c>6.28$ and $0.1315<1/6$;
it suffices to check it at $u=4/3$.
Using the small-angle bound for $\sin s$,
$$
 |T'_n(x)|\le\frac{0.1315}{0.9999}n^2<0.132n^2
 \qquad(x\in I_n).
$$
The strict gap at $x_*$ shows $P_{n,a}\ne\pm T_n$.
By continuity there are $L>U=0.132n^2$ and a subinterval
$J_n\subset I_n$ of positive length on which $|P'_{n,a}|\ge L$.
Choose a positive integer $p$ sufficiently large that
$|J_n|L^p>|I_n|U^p$. It follows that
$$
 \int_{I_n}|P'_{n,a}|^p\,dx
 >\int_{I_n}|T'_n|^p\,dx.
$$
This proves the claimed reversal for every $n\ge100000$.
∎

## Related Work
Naidenov ([p. 408](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=8)) already points out that the
pointwise extremal derivative need not come from a Chebyshev
polynomial when the integration interval shrinks.
The classical pointwise Markov envelope, including Zolotarev
polynomials, is discussed by [Shadrin, §2.3](https://www.damtp.cam.ac.uk/user/na/people/Alexei/papers/markov.pdf#page=18).
Neither observation gives the comparison of the two suprema over a
whole consecutive extremal interval used above. Problem 1 of
Naidenov's account concerns a different, global integral inequality.
[Zavalani](https://arxiv.org/abs/2606.23020v2) (first preprint June 2026, revised
December 2026) treats quartics and the second derivative in that
global problem. [Sroka, Remark 4](https://doi.org/10.1007/s13324-022-00711-8) discusses related
global $L^p$ inequalities, and [Asadova and Kofanov](https://doi.org/10.15421/241901)
study the trigonometric-polynomial and periodic-spline setting.
We make no exhaustive priority claim and do not address Problems
1, 3 or 4 of Naidenov's account, nor claim that eleven is the
smallest degree admitting a local counterexample.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/68d41e24bb88403582ef6bd65be83bc23d690f52/results/analysis-and-dynamical-systems/bojanov-naidenov-chebyshev-local-integral/lean) checks the finite
Chebyshev expansion, the original Problem 2 and its explicit
degree-eleven strict reversal with $p=61306$, the exact-degree
property, and the same reversal for every $n\ge100000$ with a
positive integer exponent depending on $n$. All eighteen modules
were independently replayed using Lean 4.33.1 and Mathlib.
There are no added mathematical hypotheses; the finite
coefficient comparisons and trigonometric bounds are exact.
The revised proof above follows the checked argument: a
Bernstein-basis certificate replaces critical-point isolation,
and the finite rational identity replaces the limiting expansion.

## AI Usage
OpenAI Dot developed the counterexample family and its proof,
including the exact rational bounds and the formalization.

## AI Reviewers
Separate AI reviewers checked the source question, the proof and the
formal statements. An independent Lean replay checked all eighteen
modules, including the final axiom reports.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/bojanov-naidenov-chebyshev-local-integral/note.pdf)
gave the same polynomial family and the counterexamples in degree
eleven and in all sufficiently large degrees. This revision
replaces two estimates by exact rational certificates, specifies
an exponent for the degree-eleven example and the cutoff
$n\ge100000$, proves exact degree, and records the formalization.

## References

1. E. V. Asadova and V. A. Kofanov. The Bojanov–Naidenov problem for trigonometric polynomials and periodic splines. *Researches in Mathematics*, 27(1):3–13, 2019. [DOI](https://doi.org/10.15421/241901).
2. Nikola Naidenov. [Some problems posed by Borislav Bojanov](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf). In Geno Nikolov and Roumen Uluchev, editors, *Constructive Theory of Functions, Sozopol 2010: In Memory of Borislav Bojanov*, pp. 407–409. Prof. Marin Drinov Academic Publishing House, Sofia, 2012.
3. Aleksei Shadrin. [Twelve proofs of the Markov inequality](https://www.damtp.cam.ac.uk/user/na/people/Alexei/papers/markov.pdf). In *Approximation Theory: A Volume Dedicated to Borislav Bojanov*, pp. 233–299. Prof. Marin Drinov Academic Publishing House, Sofia, 2004.
4. Grzegorz Sroka. Constants in Markov's and Bernstein inequality on a finite interval in $\mathbb R$. *Analysis and Mathematical Physics*, 12:128, 2022. [DOI](https://doi.org/10.1007/s13324-022-00711-8).
5. Gentian Zavalani. Sharp Markov-type integral inequalities for second derivatives of quartic polynomials, 2026. [arXiv:2606.23020v2](https://arxiv.org/abs/2606.23020v2).
