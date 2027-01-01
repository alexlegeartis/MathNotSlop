# Sharp averaged power bounds for Seiffert and Neuman–Sándor means (2016)

Note 1030

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

## Abstract

We determine the optimal power orders for the three averaged-mean comparisons posed by Raïssouli and Sándor (2016). The second Seiffert exponent is the proposed $\log 2/\log(2\pi/(8-\pi))$; the Neuman–Sándor exponent is $5/3$, not the proposed value. For the first Seiffert comparison the sharp threshold is strictly below $1/3$, is specified exactly by a finite stationary system, and is not an admissible order for the strict inequality.

For unequal positive $x,y$, let $A=(x+y)/2$ and

$$
A_r=\left(\frac{x^r+y^r}{2}\right)^{1/r}\quad(r\ne0),\qquad A_0=\sqrt{xy}.
$$

The two Seiffert means $P,T$ and the Neuman–Sándor mean $NS$ are

$$
P=\frac{x-y}{2\arcsin\!\left(\frac{x-y}{x+y}\right)},\quad
 T=\frac{x-y}{2\arctan\!\left(\frac{x-y}{x+y}\right)},\quad
 NS=\frac{x-y}{2\operatorname{arsinh}\!\left(\frac{x-y}{x+y}\right)}.
$$

Raïssouli and Sándor [1, Problem 3, p. 11] ask for the best orders in three comparisons, with their convention (p. 2) that each inequality is strict for every unequal pair of positive arguments:

>
> 
> $$
> T<\frac{A+A_r}{2},\qquad NS<\frac{A+A_r}{2},\qquad
>  \frac{A+A_r}{2}<P.
> $$
> 
> Find the least orders $r>1$ for the first two inequalities and the best order $r<1$ for the last.
>
> [Raïssouli and Sándor, Problem 3, p. 11 (2016), paraphrased](https://link.springer.com/content/pdf/10.1186/s13660-016-1212-z.pdf#page=11)

Their conjectured orders are approximately $2.695325$, $1.524164$ and $0.348218$.

**Theorem 1.** The second Seiffert inequality holds for all unequal positive arguments and $r>1$ if and only if

$$
r\ge r_T=\frac{\log 2}{\log(2\pi/(8-\pi))}.
$$

The Neuman–Sándor inequality holds in the same range if and only if $r\ge5/3$. The first Seiffert inequality holds for all unequal positive arguments if and only if $r<\theta$, where $0<\theta<1/3$ is the smallest order among the finitely many solutions of the explicit stationary system (4) below. Equality occurs at some unequal positive arguments at $r=\theta$.

Thus the second Seiffert conjecture is correct, the Neuman–Sándor conjecture is false, and the proposed first Seiffert order

$$
r_P=\frac{\log 2}{\log(2\pi/(4-\pi))}>\frac13
$$

is false. The last threshold is a supremum, not a greatest admissible strict order. The source's Remark 4.2 (p. 10) already excludes the Neuman–Sándor decimal $1.524164$ by the necessary bound $r\ge5/3$. Moreover, as printed in Problem 3 its formula for $\alpha$ is $\log(2/(\log(1+\sqrt2)-1))$, whose argument is negative. We answer the comparison itself without guessing a correction of the formula. No other problem in §5 is being addressed.

*Proof.* Write $a=(x+y)/2$ and $t=|x-y|/(x+y)\in(0,1)$. Exchanging the arguments if necessary, $x=a(1+t)$, $y=a(1-t)$. By homogeneity, the normalized power mean is

$$
B_r(t)=\tfrac12((1+t)^r+(1-t)^r),\qquad
 M_r(t)=B_r(t)^{1/r}\ (r\ne0),\qquad M_0(t)=\sqrt{1-t^2}.
$$

The normalized second Seiffert, first Seiffert and Neuman–Sándor means are respectively $T(t)=t/\arctan t$, $P(t)=t/\arcsin t$, and $NS(t)=t/\operatorname{arsinh}t$, with limiting values 1 at zero. These are the ratios to $a$ of the original means; the inverse functions are odd, so the signed differences give the same expressions. Every $0<t<1$ arises from $(x,y)=(1+t,1-t)$. We may therefore prove the three scalar inequalities, with average $(1+M_r(t))/2$.

For fixed $0<t<1$, $r\mapsto M_r(t)$ is continuous and strictly increasing on the real line. Here is a useful proof that also gives the strictly positive derivative needed below. If $r\ne0$, put $u=(1+t)^r$, $v=(1-t)^r$ and $m=(u+v)/2$. Both $u,v$ are positive and distinct. Differentiation gives

$$
\partial_r\log M_r(t)=\frac{1}{r^2}\left(\frac{u\log u+v\log v}{u+v}-\log m\right)>0.
$$

Indeed, $\log(m/u)<m/u-1$ and the analogous inequality for $v$, multiplied by $u,v$ and added, give the strict positivity. At zero order the derivative of $\log B_r(t)$ at $r=0$ is $\tfrac12\log(1-t^2)$, proving continuity of $\exp(\log B_r(t)/r)$ to $M_0(t)$. Strict monotonicity on the two half-lines now yields it across zero as well.

**Second Seiffert mean.** Let $y=t^2$, $h(y)=\arctan\sqrt y/\sqrt y$ with $h(0)=1$, $g(y)=2/h(y)-1$, and $F_r(y)=B_r(\sqrt y)$. We compare $g^r$ and $F_r$ to a common chord on $[0,1]$. The needed convexity of $g^2$ follows from a rational arctangent bound. Set

$$
H(y)=\frac{15+4y}{15+9y}.
$$

The derivative of $tH(t^2)-\arctan t$ is

$$
\frac{4t^6}{(1+t^2)(3t^2+5)^2}\ge0.
$$

Since the difference vanishes at zero, $h(y)\le H(y)$ for $0\le y\le1$. Both are positive, and $H\le1$. For $0<y<1$, put $q=(1+y)^{-1}$. Direct differentiation gives

$$
h'=\frac{q-h}{2y},\quad h''=\frac{3h-3q-2yq^2}{4y^2},\quad
 (g^2)''=\frac{C(y,h(y))}{h(y)^4y^2(1+y)^2},
$$

where

$$
C(y,z)=z^3(1+y)^2+z^2(1-y)-z(2y+8)+6. \tag{1}
$$

For $0<y\le1$ and $0\le z\le H(y)$, its derivative with respect to $z$ is increasing in $z$ and at $z=H(y)$ equals

$$
\frac{16y^4+74y^3-21y^2-320y-225}{3(3y+5)^2}<0.
$$

The sign follows from $y^3,y^4\le1$ and discarding the other nonpositive terms. Also

$$
C(y,H(y))=\frac{4y^2(16y^3+14y^2+55y+150)}{27(3y+5)^3}>0.
$$

Consequently $C(y,h(y))\ge C(y,H(y))>0$. Continuity at the endpoints and the second derivative sign imply strict convexity of $g^2$ on $[0,1]$. Since $g>0$, raising $g^2$ to the increasing convex power $r/2>1$ gives strict convexity of $g^r$ for $r>2$.

For $2<r<3$, write $b=r-1\in(1,2)$ and $E(t)=(1+t)^b-(1-t)^b$. On $0<t<1$,

$$
E''(t)=b(b-1)\big((1+t)^{b-2}-(1-t)^{b-2}\big)<0.
$$

Thus $E(t)-tE'(t)>0$, because its derivative is $-t E''(t)>0$ and its value at zero is zero. It follows that $E(t)/t$ is strictly decreasing. Now $F_r'(y)=\frac r4 E(\sqrt y)/\sqrt y$ decreases strictly, proving strict concavity of $F_r$ on $[0,1]$ by continuity.

At $y=0$ both $F_r$ and $g^r$ equal one; at $y=1$, $F_r(1)=2^{r-1}$, $g(1)=(8-\pi)/\pi$. The equation $2^{r-1}=g(1)^r$ yields exactly $r=r_T$. Indeed $9/7<2\pi/(8-\pi)<4/3$ by $3.14<\pi<3.15$, giving $2<r_T<3$. Comparing the common chord with the strictly convex and strictly concave functions gives $g(y)^{r_T}<F_{r_T}(y)$ for $0<y<1$. Positive $r_T$-th roots give $2T(t)-1<M_{r_T}(t)$. Strictness thus holds at the proposed least order and, by monotonicity, all larger orders. Conversely, if the inequality holds for $r>1$ throughout $(0,1)$, continuity as $t\uparrow1$ gives $2^{1-1/r}\ge (8-\pi)/\pi=2^{1-1/r_T}$. The left side increases strictly in $r>0$; hence $r\ge r_T$.

**Neuman–Sándor mean.** We first give the local limits that will also be used for $P$. Since $B_r(0)=1$, $B_r'(0)=0$, and $B_r''(0)=r(r-1)$, one has $B_r'(t)/t\to r(r-1)$. For $r\ne0$, differentiation of $M_r=B_r^{1/r}$ and l'Hôpital's rule therefore give

$$
\lim_{t\downarrow0}\frac{M_r(t)-1}{t^2}
 =\lim_{t\downarrow0}\frac{(1/r)B_r(t)^{1/r-1}B_r'(t)}{2t}
 =\frac{r-1}{2}.
$$

For $f=\arcsin$ or $\operatorname{arsinh}$, write $f'(t)=1/\sqrt{1+\sigma t^2}$, with $\sigma=-1$ or $+1$, respectively. L'Hôpital's rule followed by rationalization gives

$$
\lim_{t\downarrow0}\frac{f(t)-t}{t^3}
 =\lim_{t\downarrow0}\frac{1/\sqrt{1+\sigma t^2}-1}{3t^2}
 =-\frac\sigma6.
$$

Since $f(t)/t\to1$, $(t/f(t)-1)/t^2\to\sigma/6$. In particular $(NS(t)-1)/t^2\to1/6$, whereas $(P(t)-1)/t^2\to-1/6$. The Neuman–Sándor comparison for all $t$ forces $1/6\le(r-1)/4$, or $r\ge5/3$.

It remains to show that this necessary order suffices. For $1<r<2$, $x^{r-2}$ is convex on $(0,\infty)$, and hence

$$
B_r''(t)=\frac{r(r-1)}2\big((1+t)^{r-2}+(1-t)^{r-2}\big)\ge r(r-1).
$$

Integrating twice from zero, where $B_r=1,B_r'=0$, gives $B_{5/3}(t)\ge1+5t^2/9$. Put $y=t^2$ and $L(y)=1+y/3-y^2/27>0$ on $[0,1]$. The explicit fifth-power comparison

$$
\begin{split}
14348907\big[(1+5y/9)^3-L(y)^5\big]
= y^3(&y^7-45y^6+675y^5-2430y^4-25515y^3\\
&+137781y^2+688905y+688905)\ge0
\end{split}\tag{2}
$$

follows by bounding each negative term below using $0\le y\le1$ and keeping the positive constant. Taking positive roots shows $L(y)\le(1+5y/9)^{3/5}\le M_{5/3}(t)$.

Define $D(y)=(1+L(y))/2=1+y/6-y^2/54$ and $N(y)=D(y)-2yD'(y)=1-y/6+y^2/18$. Both are positive on $[0,1]$. We compare $t/D(t^2)$ to $\operatorname{arsinh}t$, whose derivative is $1/\sqrt{1+t^2}$. The derivative of the first function is $N(y)/D(y)^2$. Clearing positive denominators and squaring reduces its strict upper bound by $1/\sqrt{1+y}$ to

$$
\begin{split}
54^4[D(y)^4-(1+y)N(y)^2]=y^2(&2440692-1180980y+102789y^2\\
&-23328y^3+270y^4-36y^5+y^6)>0,
\end{split}\tag{3}
$$

again by discarding nonconstant positive terms and bounding negative terms below by their values at one. Both original functions vanish at zero, so strict derivative comparison yields $t/D(t^2)<\operatorname{arsinh}t$ for $0<t<1$. Thus

$$
NS(t)<D(t^2)\le(1+M_{5/3}(t))/2.
$$

Monotonicity completes the assertion for all $r>1$.

**First Seiffert mean.** Write $G(t)=2P(t)-1$. For every $0<t<1$, $M_0(t)<G(t)<M_1(t)=1$. To see this, put $u=\arcsin t\in(0,\pi/2)$. The first inequality is $u(1+\cos u)<2\sin u$, equivalent by the half-angle identities to $u<2\tan(u/2)$; the second follows from $\sin u<u$. By the strictly increasing continuous order map, there is a unique order $s(t)\in(0,1)$ with $M_{s(t)}(t)=G(t)$. The comparison of interest is exactly $r<s(t)$ for every $t$.

We establish its sharp threshold using an interior contact rather than merely the limiting endpoint order. First, $s$ is continuous: two orders slightly below and above $s(t_0)$ give strict inequalities with $G(t_0)$, which persist by continuity for nearby $t$ and trap $s(t)$ between the two orders. The function $Q(t,r)=M_r(t)-G(t)$ is jointly real analytic on $0<t<1,r>0$, since the bases $1\pm t$ and their power average are positive, and $\arcsin$ is analytic where $|t|<1$. Its order derivative is positive by the entropy computation. More explicitly, the analytic map $(t,r)\mapsto(t,Q(t,r))$ has an invertible triangular derivative at every $(t,s(t))$; the analytic inverse-function theorem on a neighbourhood and the continuity just proved give an analytic function $s(t)$. Differentiating the defining equality yields

$$
s'(t)=0\quad\Longleftrightarrow\quad
 \partial_t M_r(t)\big|_{r=s(t)}=G'(t),
$$

where the partial derivative treats the order as fixed.

The endpoint limits of $s$ are different. The local limits proved above give $(G(t)-M_r(t))/t^2\to(1-3r)/6$ for any fixed nonzero order. For fixed $a<1/3<b$ with $a>0$, this implies $M_a(t)<G(t)<M_b(t)$ for sufficiently small positive $t$, and hence $s(0+)=1/3$. For every fixed positive $r$, $M_r(1)=2^{1-1/r}$ and $G(1)=4/\pi-1$. The unique positive order for equality there is $r_P=\log2/\log(2\pi/(4-\pi))$. From $2<2\pi/(4-\pi)<8$ one obtains $1/3<r_P<1$. Continuity at $t=1$, strict order monotonicity of the endpoint value, and bracketing as before give $s(1-)=r_P$.

To force a minimum below both endpoints use $t=1/2$. Here $G(1/2)=6/\pi-1<0.91022$, using $\pi>3.1415$. In contrast,

$$
M_{1/3}(1/2)=\left(\frac{(3/2)^{1/3}+(1/2)^{1/3}}2\right)^3
 >\left(\frac{19384}{20000}\right)^3>0.9103,
$$

as is checked by cubing the rational lower bounds $11447/10000$ and $7937/10000$ for the respective roots. Thus $s(1/2)<1/3$. Set $c=(s(1/2)+1/3)/2$. The sublevel set $K=\{t\in(0,1):s(t)\le c\}$ is nonempty, and the two endpoint limits bound it away from both ends of $(0,1)$. It is compact by continuity. The minimum $\theta$ of $s$ on $K$ is consequently an interior, global minimum of $s$, with $0<\theta<1/3$. At a minimum $s'=0$.

Because $s$ is analytic on the connected interval and has distinct endpoint limits, the analytic derivative $s'$ is not identically zero. Its zeros in $K$ are isolated, and there are only finitely many on this compact set. Thus the system

$$
\boxed{\begin{gathered}0<t<1,\quad 0<r\le c,\\ M_r(t)=G(t),\qquad \partial_t M_r(t)=G'(t)\end{gathered}}\tag{4}
$$

has a finite nonempty set of solutions. Indeed each solution has $r=s(t)$, $t\in K$, and $s'(t)=0$, and conversely each such stationary point yields a solution. Its smallest order is exactly $\theta$. For $r<\theta$, the desired inequality is strict throughout, whereas at $r=\theta$ equality occurs at a minimizer and at larger $r$ the inequality fails there. This is an exact characterization by finitely many stationary solutions, not a purported closed form or certified decimal approximation. Rescaling back to positive arguments finishes all three comparisons. □ ◻

## Related work

Remark 4.2 of Raïssouli and Sándor [1] already obtains the necessary order $r\ge5/3$ from Yang's sharp direct bound $NS<A_{4/3}$ [2, Theorem 1], which is also established with optimal relative-error bounds in [3, Theorem 1, p. 718]. That direct comparison is not the averaged comparison: the new step here is sufficiency at $5/3$ for $(A+A_r)/2$. Corollaries 4.3, 4.5 and 4.6 in [1] provide nonsharp admissible orders 0, 2 and 3, respectively. Our proof gives the exact thresholds only for Problem 3, without asserting a numerical value for the first Seiffert threshold.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a47c88609128c9898eec8148f75764684c477663/results/analysis/raissouli-sandor-seiffert-power-orders/lean) verifies the three original comparisons for actual unequal positive pairs, including normalization and the signed formulas, strict power-order monotonicity, the rational convexity and polynomial bounds, the two endpoint limits and the finite nonempty stationary system for the first Seiffert threshold. All twenty-three modules were independently replayed and the ten reported conclusions use only standard Lean axioms. No unproved mathematical theorem is an additional input. A local adaptation of [Mathlib's right-sided l'Hôpital lemmas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/LHopital.lean#L53) by Anatole Dedecker is included with its Apache 2.0 license and attribution. The proof uses a rational arctangent estimate, polynomial certificates and local limits rather than the first version's tilted-moment and series calculations.

## AI Usage

OpenAI Dot developed the sharp upper comparisons, analytic threshold argument, revised elementary bounds and Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence, independently replaying the modules. This is not human peer review.

## Revision history

The second and Neuman–Sándor comparisons now use the rational and polynomial proofs, and the local limits are justified directly. We correct the lower bound on $\pi$ used in the interior rational comparison to $\pi>3.1415$, explicitly note the source's problematic printed Neuman–Sándor formula, and retain the exact finite stationary characterization. All three conclusions are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/89be96d106e83930f7b07491ae82e7fad4b4e95d/results/analysis/raissouli-sandor-seiffert-power-orders/note.pdf).

## References

[1] Mustapha Raïssouli and József Sándor. Sub-super-stabilizability of certain bivariate means via mean-convexity. *Journal of Inequalities and Applications*, 2016:273, 2016. [doi:10.1186/s13660-016-1212-z](https://doi.org/10.1186/s13660-016-1212-z)

[2] Zhen-Hang Yang. Sharp power means bounds for Neuman–Sándor mean. 2012. [arXiv:1208.0895v1](https://arxiv.org/abs/1208.0895v1)

[3] Zhen-Hang Yang. Estimates for Neuman–Sándor mean by power means and their relative errors. *Journal of Mathematical Inequalities*, 7(4):711–726, 2013. [doi:10.7153/jmi-07-65](https://doi.org/10.7153/jmi-07-65)
