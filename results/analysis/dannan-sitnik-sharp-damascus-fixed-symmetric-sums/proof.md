# The sharp Damascus inequality with two fixed symmetric sums (2016)

Alexey Kravatskiy

## The question

Dannan and Sitnik [Dannan and Sitnik (2016), Section 5, Problem 3](https://arxiv.org/pdf/1609.00902v1#page=11) ask for the largest constant $C(a,b)$ such that
$$
\sum_{j=1}^3\frac{x_j-1}{x_j^2-x_j+1}\le 1-C(a,b)
$$
for positive triples with $S_1=a$ and $S_2=b$. There is a notation discrepancy in their paper: Section 5 defines $S_2$ as the sum over ordered distinct pairs, whereas Section 6 uses the usual second elementary symmetric function. We write $B=x_1x_2+x_2x_3+x_3x_1$; the literal Section 5 convention corresponds to $B=b/2$, and the conventional Section 6 notation to $B=b$.

## The formula

The feasible parameters are exactly $a>0$, $0<B\le a^2/3$. For such parameters put
$$
h=\sqrt{a^2-3B},\qquad t_\pm=(a\pm h)/3,\qquad
Q(t)=t^3-at^2+Bt.
$$
Define
$$
\begin{aligned}
c_-&=\max\{0,Q(t_+)\},&c_+&=Q(t_-),\\
d_0&=(a+B-2)/2,&L&=d_0-c_+,\quad U=d_0-c_-,\\
A&=3-B,&K&=-\tfrac12(B-a)(3-4a+B),\\
E^2&=\tfrac34(B-a)^2,&R(d)&=\frac{Ad+K}{d^2+E^2}.
\end{aligned}
$$

**Theorem.** Start with the candidate set $\mathcal D=\{L,U\}$. If $E^2>0$ and $A\ne0$, add
$$
d_*=\frac{-K+\sqrt{K^2+A^2E^2}}{A}
$$
when $d_*\in[L,U]$. If $E^2>0$ and $A=0$, add $0$ when $0\in[L,U]$. If $E^2=0$, add nothing. Then the best constant is
$$
C(a,b)=1-\max_{d\in\mathcal D}R(d),
$$
where $B$ is chosen according to the convention for $b$ above. The constant is positive except at $(a,B)=(6,12)$, where it is zero.

## Proof

### The feasible product interval

Set $c=x_1x_2x_3$. By Vieta's formulas, the coordinates are the roots of $P_c(t)=Q(t)-c$. Necessity of $0<B\le a^2/3$ follows from positivity and $x_1^2+x_2^2+x_3^2\ge B$. Conversely, if $h>0$, the critical points $t_-,t_+$ are positive and distinct, and $P_c$ has three real roots, counting multiplicity, precisely when $Q(t_+)\le c\le Q(t_-)$. This follows from the sign conditions at the two turning points and monotonicity on each of the three intervals they delimit. Moreover, $Q(t_-)=t_-^2(a-2t_-)>0$, so the interval contains positive values of $c$. If $h=0$, the only possible product is $a^3/27>0$, giving the triple $(a/3,a/3,a/3)$.

If $c>0$ and $P_c$ has three real roots, then they are all positive. Otherwise they would be $-u,-v,w$ with $u,v,w>0$; their sum $a>0$ would imply $w>u+v$, and consequently $B=uv-w(u+v)<0$. Thus the exact feasible product set is $[c_-,c_+]\cap(0,\infty)$. Its closure is $[c_-,c_+]$. If it contains $0$, the associated nonnegative triple is a limit of feasible positive triples: the latter have fixed sum $a$ and hence lie in a bounded cube, so a sequence of positive products tending to zero has a convergent subsequence of triples.

### The objective as a rational function

Write $f(x)=(x-1)/(x^2-x+1)$, and let $\omega=\exp(i\pi/3)$. Since $\omega^2=\omega-1$ and $\omega^3=-1$, partial fractions give
$$
f(x)=\frac{\alpha}{x-\omega}+\frac{\bar\alpha}{x-\bar\omega},
\qquad \alpha=\frac{\omega-1}{\omega-\bar\omega}
=\frac12+\frac{i}{2\sqrt3}.
$$
The logarithmic derivative of $P_c$ implies
$$
\sum_{j=1}^3 f(x_j)=-2\operatorname{Re}
     \frac{\alpha P_c'(\omega)}{P_c(\omega)}.
$$
In fact, for $d=d_0-c$, direct substitution yields
$$
P_c(\omega)=d+\frac{i\sqrt3}{2}(B-a),\qquad
2\alpha P_c'(\omega)=B-3+\frac{i}{\sqrt3}(3-4a+B).
$$
Taking the real part gives exactly $R(d)$. Its denominator is nonzero throughout $[L,U]$ because $P_c$ has only real roots there and $\omega$ is not real. The admissible products and their limits give precisely this closed interval of $d$ values. Thus the supremum of the sum over positive triples is the maximum of $R$ on $[L,U]$.

### Maximization and sharpness

Differentiating gives
$$
R'(d)=\frac{A(E^2-d^2)-2Kd}{(d^2+E^2)^2}.
$$
For $E^2>0$ and $A\ne0$, the two distinct stationary roots are $(-K\pm\sqrt{K^2+A^2E^2})/A$. The derivative of the numerator at these points is $-2(Ad+K)$, respectively negative and positive. Therefore only the plus-sign root can be an interior maximum. For $E^2>0$ and $A=0$, the function is constant if $K=0$ and otherwise its only stationary point is $0$. If $E^2=0$, then $K=0$, and $R(d)=A/d$ is monotone or constant on the interval, which does not contain zero. This proves that the finite candidate set contains a maximum, including the case $L=U$. Any endpoint with $c=0$ is approached by positive triples, so that no smaller maximized value is possible. The stated constant is therefore sharp.

Finally,
$$
\frac13-f(x)=\frac{(x-2)^2}{3(x^2-x+1)}\ge0
$$
with equality only at $x=2$. This gives $C(a,b)\ge0$, with equality only if the closed feasible fiber contains $(2,2,2)$, equivalently $(a,B)=(6,12)$.

## An interior maximum

The stationary point cannot in general be omitted. For example, take $a=13$, $B=53$. The product interval has endpoints $(1807\pm20\sqrt{10})/27$. Its lower endpoint is less than $65$, and its upper endpoint exceeds $69$. The plus-sign stationary value corresponds to
$$
c_*=32+\frac{80+\sqrt{3006400}}{50}.
$$
It lies strictly between $68$ and $69$ because $1720^2<3006400<1770^2$. Thus the stationary maximum is interior, the three positive roots are pairwise distinct, and the objective is strictly larger than at either repeated-root endpoint. In this example a reduction to triples with two equal coordinates does not give the sharp constant.

## Relation to previous work

The reduction to elementary symmetric functions is classical; Dannan and Sitnik already use it in the original article. Kalinin and Pankratova [Kalinin and Pankratova (2025)](https://doi.org/10.15393/j3.art.2025.17230) provide another proof of the unit-product Damascus inequality. Sujsuntinukul and Chesneau [Sujsuntinukul and Chesneau (2026)](https://arxiv.org/abs/2601.00916v1) study product-exponent variants and, in Section 3 of their first arXiv version, other inequalities under a fixed sum by the classical ABC method. The question treated here concerns the original rational expression with both symmetric sums fixed, and the explicit sharp constant for every feasible pair. We claim neither a new general symmetric-polynomial method nor a resolution of the other numbered questions in Section 5.

## AI Usage
The mathematical argument and initial proof were developed with OpenAI Dot (Astra).

## AI Reviewers
An independent OpenAI Dot (Astra) reviewer checked the source conventions, feasible product interval, objective identity, global maximization, and the relationship to prior work.
