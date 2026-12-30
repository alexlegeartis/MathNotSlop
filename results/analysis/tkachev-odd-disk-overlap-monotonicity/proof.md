# Monotonicity of the critical disk overlap for odd regular polygons (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We prove that the critical overlap ratios of the positive-definite symmetric disk collections considered by Tkachev increase strictly along the odd orders $3,5,7,\ldots$. The argument combines a first-zero derivative for a rescaled Jacobi equation with a weighted moment comparison for a Bessel function. The even-order assertion in Tkachev's observation already follows from a recent theorem of Castillo and Rafaeli.

## The question
[Tkachev (2006)](https://users.mai.liu.se/vlatk48/papers/3004.pdf) (Theorem 2.1, equation (4.20), and p. 1910) studied positive definite collections of $n$ congruent disks centered at the vertices of a regular $n$-gon inscribed in the unit circle. He identified the critical radius $\rho_n$ for positive definiteness in terms of a Jacobi zero and introduced the overlap ratio


$$
\beta_n=\frac{\rho_n}{\sin(\pi/n)}.
$$


On p. 1910 (also [p. 3 of the arXiv version](https://arxiv.org/pdf/0709.4460v1#page=3)) he observed numerically that $\beta_{2m}$ and $\beta_{2m-1}$ are increasing for $m\ge2$, but could not prove either assertion. In particular, the even sequence starts at $n=4$, not $n=2$; the given values are $\rho_2=\sqrt2$ and $\rho_3=1$.

**Theorem.** For every integer $m\ge2$, $\beta_{2m+1}>\beta_{2m-1}$.

The even-order assertion $\beta_{2m+2}>\beta_{2m}$ already follows from [Castillo–Rafaeli (2026)](https://arxiv.org/abs/2608.08258v1) (Corollary 2.5); we explain this implication below. The theorem above supplies the remaining odd-order assertion. Tkachev's limit $j_{1,1}/\pi$ and inequality $\beta_n>1$ are not new here.

## Jacobi zeros and the earlier angular comparison
For $n=2m+b\ge4$, $b\in\{0,1\}$, the critical radius is $\rho_n^2=(1+z)/2$, where $z$ is the smallest zero other than $-1$ of $P_m^{(b,-1)}(z)$ [Tkachev (2006)](https://users.mai.liu.se/vlatk48/papers/3004.pdf) (Theorem 2.1 and equation (4.20)). The identity


$$
P_m^{(b,-1)}(z)=C(1+z)P_{m-1}^{(b,1)}(z)
$$


with $C\ne0$ follows by substitution into the Jacobi differential equation and uniqueness of its degree-$m$ polynomial solution. Reflection of the parameters shows that $\rho_n^2$ is the least positive zero of


$$
F(y)={}_2F_1(1-m,m+b+1;2;y)
=\frac{P_{m-1}^{(1,b)}(1-2y)}{P_{m-1}^{(1,b)}(1)}.
\tag{1}
$$


The Jacobi zeros all lie in $0<y<1$.

Let $k=m-1$, and let $\theta_k$ be the smallest positive angular zero of $P_k^{(1,b)}(\cos\theta)$. The spectral scale $\gamma_k=k+(b+2)/2$ equals $n/2$. Writing $\lambda_n=\gamma_k\theta_k$, we obtain


$$
\beta_n=\frac{\sin(\lambda_n/n)}{\sin(\pi/n)}.
\tag{2}
$$


Since $\beta_n>1$ by Tkachev, $\lambda_n>\pi$. For fixed $\lambda>\pi$, the right-hand side of (2) increases strictly with $n$ whenever $0<\lambda/n<\pi/2$. Indeed, $x\cot x$ decreases strictly on $(0,\pi/2)$, so the logarithmic derivative in $n$ is positive. For fixed $n$, the ratio also increases with $\lambda$ in this range. [Castillo–Rafaeli (2026)](https://arxiv.org/abs/2608.08258v1) (Corollary 2.5) established increasing spectral-scale angular zeros for parameters $(1,0)$; together with (2), this proves the even assertion. For parameters $(1,1)$, however, their angular ordering is decreasing and does not determine the direction of (2).

[Gautschi–Leopardi (2007)](https://doi.org/10.1007/s11075-007-9067-5) (Sections 2.1 and 3.1) studied the unshifted angular scale $k\theta_k$; [Leopardi (2007)](https://doi.org/10.1007/s11075-007-9073-7) (Theorems 4.1–4.2) developed related differential comparisons. [Schubr (9 December 2026)](https://doi.org/10.5281/zenodo.25032299) (Theorem 1.1) proves increasing first zeros on that unshifted scale using a Wronskian comparison, and his [10 December 2026 study](https://doi.org/10.5281/zenodo.25039598) (Theorem 1.1) studies the adjacent-parameter polynomial-value inequalities. These comparisons use a different normalization. [Castillo–Rafaeli (2026)](https://arxiv.org/abs/2608.08258v1) (Section 3, Lemma 3.1) give the spectral Liouville transformation and its endpoint analysis. The proof here uses a sine rescaling instead: the parameter derivative of the potential need not have a pointwise fixed sign, so we establish the required sign by a weighted first-root moment.

## Rescaling the equation for odd orders
Fix odd $n=2m+1\ge5$, hence $b=1$. Put


$$
a=\sin^2(\pi/n),\qquad H(a)=\frac{\pi^2 a}{(\arcsin\sqrt a)^2}=n^2a.
$$


For $y=as^2$, the first positive zero of $Y(s)=F(as^2)$ equals $\beta_n$. Equation (1) satisfies


$$
y(1-y)F”+(2-4y)F'+(m-1)(m+2)F=0.
$$


Substitution gives


$$
Y”+\left(\frac3s-\frac{4as}{1-as^2}\right)Y'
+\frac{H-9a}{1-as^2}Y=0.
$$


With $u=s^{3/2}(1-as^2)Y$, direct differentiation gives


$$
u”+\left(-\frac{3}{4s^2}+V_a(s)\right)u=0,\qquad
V_a(s)=\frac{H-a}{1-as^2}.
\tag{3}
$$


Now vary $a$ continuously on $0<a\le a_{20}=\sin^2(\pi/20)$, letting $t=\arcsin\sqrt a$ and $m=(\pi/t-1)/2$. The hypergeometric expression in (1) remains a real regular solution for $as^2<1$. On compact subintervals of this region its series and parameter derivatives converge locally uniformly. In particular, $u=s^{3/2}(1+O(s^2))$, $u_a=O(s^{7/2})$ and $u_a'=O(s^{5/2})$ at zero, where subscripts denote differentiation in $a$. We will show that its first positive zero $S(a)$ satisfies $S'(a)<0$. This proves all remaining parity comparisons starting with $n\ge21$.

## Bounds on the first zero
For $0<a\le a_{20}$, we have $0<t\le\pi/20$, $a<1/40$, and


$$
H=\pi^2(\sin t/t)^2\ge H_0
=\frac{49}{5}\left(\frac{239}{240}\right)^2
=\frac{2798929}{288000},\qquad H<10.
$$


Use $49/5<\pi^2<10$ and $\sin t/t\ge 1-t^2/6$. Also,


$$
H'=\frac{\pi^2}{t^2}\left(1-\frac{\tan t}{t}\right)<0,\qquad
-H'<\frac{800}{237}.
\tag{4}
$$


The last bound follows from $\sin t-t\cos t=\int_0^t x\sin x\,dx\le t^3/3$ and $\cos t\ge79/80$.
For $0<s\le4/3$, $V_a(s)\ge H-a>9$. For $0<s\le7/6$,


$$
(7/6)^2 V_a(s)<
\frac{49}{36}\frac{10}{1-49/1440}
< (19/5)^2.
\tag{5}
$$


All these intervals lie in $as^2<1$.

Write $j=j_{1,1}$, the first positive zero of $J_1$. To see that $19/5<j<4$, use


$$
\frac{2J_1(x)}x=\sum_{r\ge0}\frac{(-1)^r y^r}{r!(r+1)!},
\qquad y=x^2/4.
$$


For $0\le y\le361/100$, the truncation through $r=5$ is a lower bound by the alternating tail. Its derivative is at most $-1/2+y/6-y^2/64<0$ on this interval (use $y\le15/4$ for the positive cubic term), and its value at $361/100$ is $5335536865199/864000000000000>0$. At $y=4$, the truncation through $r=4$ is an upper bound equal to $-1/45$. Thus the first zero lies in the stated interval.

The function $B_c(s)=\sqrt{s}J_1(cs)$ satisfies an equation with potential $-3/(4s^2)+c^2$. Sturm comparison is valid at the singular endpoint: regular solutions are constant multiples of $s^{3/2}(1+O(s^2))$, so the boundary Wronskian tends to zero. If one potential is strictly larger, the corresponding first zero occurs earlier: the derivative of the Wronskian has strict sign while both solutions are positive, contradicting its sign at the first zero of the other solution if the asserted ordering fails. With $c=3$ and then $c=j/(7/6)$, (5) proves


$$
7/6<S(a)<4/3.
\tag{6}
$$


The zero is simple because it is an ordinary point of the equation. The implicit-function theorem gives differentiability of $S(a)$; local uniform convergence and the positive regular expansion at zero ensure that the continued zero remains the first one.

## A weighted moment comparison
Fix $a$ and abbreviate $S=S(a)$. Take $B(s)=\sqrt{s}\,J_1(js/S)$, positive on $(0,S)$ and zero at $S$. The potential $V_a(s)$ increases strictly in $s>0$. The Wronskian $W=u'B-uB'$ satisfies


$$
W'=(j^2/S^2-V_a)uB,\qquad W(0)=W(S)=0.
$$


Its derivative can change sign at most once, from positive to negative. Consequently $W\ge0$ on the interval, and $u/B$ is nondecreasing. So is
$g=(u/B)^2(1-as^2)^{-2}$, bounded at both endpoints by the regular expansions and simple zeros. Chebyshev's integral inequality, applied with measure $B^2ds$, yields


$$
\frac{\int_0^S s^2u^2(1-as^2)^{-2}\,ds}
     {\int_0^S u^2(1-as^2)^{-2}\,ds}
\ge
\frac{\int_0^S s^2B^2\,ds}{\int_0^S B^2\,ds}
=\frac{S^2}{3}.
\tag{7}
$$


For completeness, the last equality follows directly from the Bessel equation. Write $\lambda=j^2/S^2$ and $V_0=3/(4s^2)$. Multiply $-B”+V_0B=\lambda B$ by $fB'$ and $f'B$, integrate by parts, and eliminate $\int f'(B')^2$. This gives


$$
\begin{split}
2\lambda\int_0^S f'B^2\,ds={}&f(S)B'(S)^2\\
&+\int_0^S(2f'V_0+fV_0'-f”'/2)B^2\,ds .
\end{split}
$$


All boundary terms at zero vanish for $f=s,s^3$ since $B=O(s^{3/2})$, $B'=O(s^{1/2})$; at $S$ only the displayed term survives. The integrand in parentheses vanishes for both choices. Thus
$2\lambda\int B^2=SB'(S)^2$ and $6\lambda\int s^2B^2=S^3B'(S)^2$, proving (7).

## Sign of the zero derivative
Differentiate the potential at fixed $s$:


$$
\partial_a V_a=\frac{H'-1+(H-aH')s^2}{(1-as^2)^2}.
$$


The threshold for positivity of its numerator satisfies


$$
\frac{1-H'}{H-aH'}\le
\frac{1+800/237}{H_0}
=\frac{99552000}{221115391}<\frac{49}{108}.
$$


By (6)--(7) the weighted mean of $s^2$ exceeds $49/108$. Hence $\int_0^S(\partial_a V_a)u^2\,ds>0$.
Differentiating (3) gives


$$
(u_a'u-u'u_a)'=-(\partial_a V_a)u^2.
$$


At zero the Wronskian tends to zero, while $u_a(S)+u'(S)S'=0$. Integration yields


$$
S'(a)=-\frac{\int_0^S(\partial_a V_a)u^2\,ds}{u'(S)^2}<0.
$$


Since $a=\sin^2(\pi/n)$ decreases with $n$, the odd-order comparisons follow for every odd $n\ge21$.

## Finite initial comparisons
Since $\rho_3=1$, $\beta_3^2=4/3$. The other initial comparisons are verified by rational enclosures for the polynomial (1), with $b=1$. Its coefficients are $c_0=1$ and


$$
c_r=-c_{r-1}\frac{(m-r)(m+1+r)}{r(r+1)},\quad 1\le r\le m-1.
$$


For each row of the table, the root $\rho_n^2$ lies strictly between $L/10^9$ and $U/10^9$. This follows by forming the Sturm sequence $p_0=F,\ p_1=F'$, $p_{i+1}=-\operatorname{rem}(p_{i-1},p_i)$ ending in a constant. The sign variations at $0,L/10^9,U/10^9$, with zero signs omitted, are respectively $m-1,m-1,m-2$; none of the endpoints is a zero of $F$.

The last two columns enclose $\beta_n^2$ strictly between $B_-/10^8$ and $B_+/10^8$.
To reproduce the bounds, use the rational bracket


$$
\frac{314159265358979323846}{10^{20}}<\pi<
\frac{314159265358979323847}{10^{20}}.
$$


It follows from Machin's formula $\pi=16\arctan(1/5)-4\arctan(1/239)$ and 30 terms of the alternating series, with the next term bounding the remainder. Evaluate the alternating sine polynomial through terms $r=9$ and $r=10$, at the lower and upper bounds for $x=\pi/n$, respectively. By monotonicity of sine and the alternating-series bounds this encloses $\sin(\pi/n)$. Squaring and dividing the root bounds gives the last columns.

| n | L | U | B− | B+ |
|---:|---:|---:|---:|---:|
| 5 | 499999999 | 500000001 | 144721359 | 144721360 |
| 7 | 276393202 | 276393203 | 146818441 | 146818442 |
| 9 | 172673164 | 172673165 | 147611936 | 147611938 |
| 11 | 117472338 | 117472339 | 147999939 | 147999942 |
| 13 | 84888051 | 84888052 | 148219147 | 148219149 |
| 15 | 64129925 | 64129926 | 148355247 | 148355250 |
| 17 | 50121002 | 50121003 | 148445599 | 148445603 |
| 19 | 40233045 | 40233046 | 148508663 | 148508667 |
| 21 | 32999284 | 32999285 | 148554436 | 148554441 |

Each same-parity upper endpoint lies below the next lower endpoint, and $4/3<144721359/10^8$. Thus the table proves the comparisons from $3\to5$ through $19\to21$, completing the proof.

## AI Usage

OpenAI Dot carried out the mathematical investigation.

## AI Reviewers

A separate OpenAI Dot research agent verified the source, proof, exact finite enclosures, and relation to prior results.
