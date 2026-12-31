# Equality and exact stationary values for bivariate-mean indices

The index of the second Yang mean $V$ and those of the two Raïssouli integral means $R_1,R_2$ have exact values in terms of unique positive stationary points. In addition, the equality case of the reciprocal-index inequality is controlled by joint extremizing sequences, rather than by proportional regularized functions.

## Statement

For $a,b>0$ with $a\ne b$, set
\[
V(a,b)=\frac{b-a}{\sqrt2\,\operatorname{arsinh}((b-a)/\sqrt{2ab})},\qquad
R_j(a,b)=\frac{b-a}{I_j(\log(b/a))},
\]
where $I_1(x)=\int_0^x\sinh(s)/s\,ds$ and $I_2(x)=\int_0^x\tanh(s)/s\,ds$. Their diagonal value is $a$. Let $\tau_V,\tau_R$ be the unique strictly positive solutions of
\[
\log\frac{2\cosh t}{1+\cosh t}
=\frac{t\sinh t}{\cosh t(1+\cosh t)},
\qquad
\log\frac{t}{\tanh t}=1-\frac{2t}{\sinh(2t)},
\]
respectively. Then
\[
\operatorname{ind}(V)=
\frac{2\cosh\tau_V(1+\cosh\tau_V)}{\sinh\tau_V},\qquad
\operatorname{ind}(R_1)=1,\qquad
\operatorname{ind}(R_2)=
\left(\frac1{\tau_R}-\frac2{\sinh(2\tau_R)}\right)^{-1}.
\]
This answers Problems 2 and 3 of Raïssouli (2016). The values are exact implicit values, not elementary closed forms.

## 1. Reciprocal-index identity

For a $\sigma$-regular mean $m$, write $z=A/G\ge1$, where $A=(a+b)/2$ and $G=\sqrt{ab}$. The regularized function is $F_m(z)=m^{-\sigma}(a,b)/G$. By Raïssouli's Theorem B, $m^{-\sigma}(a,b)=b f_m(\sqrt{b/a})$, where $f_m(x)=\frac{d}{dx}[(x-1)/m(x,1)]$. Thus for $z=\cosh t$, $t\ge0$, using $a=e^{-t},b=e^t$, the profile equals $e^t f_m(e^t)$. The substitution parametrizes all $z\ge1$ because cosh is strictly increasing from $1$ to infinity on this half-line.

By Lemma 2.1 the regularized profile satisfies
\[
 z-\sqrt{z^2-1}\le F_m(z)\le z+\sqrt{z^2-1}.
\]
For $z=\cosh t$, the two bounds are $e^{-t},e^t$. Define $W_m(t)=t^{-1}\log F_m(\cosh t)$ for $t>0$. Taking logarithms, admissibility of the $p$th power, for $p\ge0$, is equivalent to $p|W_m(t)|\le1$ for every $t>0$; at $t=0$ the profile is $1$. Hence Definition 5.1 gives
\[
\frac1{\operatorname{ind}(m)}=\sup_{t>0}|W_m(t)|,
\]
with reciprocal zero when the index is infinite. Indeed, writing the right-hand side as $a\in[0,1]$, for $s\ge0$ every exponent through $s$ is admissible precisely when $sa\le1$. Restricting the supremum to nonnegative $s$ loses nothing, since zero is already allowed. If $a>0$, the largest such $s$ is $1/a$; if $a=0$, all nonnegative $s$ are allowed.

In Theorem 8.1(i) and Proposition 8.4, Raïssouli gives the explicit regularized functions (the latter two also appear in Chergui's Theorem 2.2):
\[
 F_V(\cosh t)=\sqrt{\frac{1+\cosh t}{2\cosh t}},\qquad
 F_{R_1}(\cosh t)=\frac{\sinh t}{t},\qquad
 F_{R_2}(\cosh t)=\frac{\tanh t}{t}.
\]
At zero the continuous values are $1$. For completeness, these established profiles can be recovered directly from the literal means, without appealing to the unproved part of any index question.

For $V$, write $x=e^t>0$ and $v(x)=(1-x)/\sqrt{2x}$. Then
\[
  \frac{x-1}{V(x,1)}=-\sqrt2\operatorname{arsinh} v(x)
\]
also at $x=1$ by continuity. Since $v'(x)=-(x+1)/(2x\sqrt{2x})$ and $(\operatorname{arsinh} y)'=(1+y^2)^{-1/2}$, its generated profile is
\[
 x f_{V,\mathrm{gen}}(x)=\frac{\sqrt2(x+1)}{2\sqrt{2x}\sqrt{1+v(x)^2}}.
\]
It is positive and its square is $(x+1)^2/[2(x^2+1)]$, because $1+v(x)^2=(x^2+1)/(2x)$. With $\cosh t=(x+x^{-1})/2$, this is $(1+\cosh t)/(2\cosh t)$.

For the integral means put $g_1(y)=\sinh(y)/y$, $g_2(y)=\tanh(y)/y$, with continuous extensions $g_j(0)=1$. They are even, and changing their values at $0$ does not change the integrals $I_j$. For $x>0$ we have
\[
 \frac{x-1}{R_j(x,1)}=-I_j(-\log x).
\]
Differentiating by the fundamental theorem of calculus gives $g_j(-\log x)/x=g_j(\log x)/x$. Thus their generated profiles at $t$ equal $g_j(t)$, as stated.

## 2. A stationary-point lemma

Suppose $f$ is twice differentiable for $t>0$, positive there, and $h=f-tf'$ has a continuous extension to $0$ with $h(0)=0$. Suppose $f''$ is positive before some $c>0$ and negative afterwards, and $h$ becomes positive somewhere. Then $h'=-tf''$ is negative and then positive. Therefore $h$ decreases from zero and increases from its negative value at $c$, crossing zero at exactly one positive point $\tau>c$. Since $(f/t)'=-h/t^2$, the function $f/t$ has its unique maximum at $\tau$. Its maximum value is $f'(\tau)$, as $f(\tau)=\tau f'(\tau)$.

The elementary monotonicity arguments below use $\cosh t\ge1+t^2/2$, $\sinh t>t$ and $0<\tanh t<t$ for $t>0$. These follow by differentiation, using $\cosh^2 t-\sinh^2 t=1$. In particular $\sinh(t)/t$ extends continuously at $0$ by the derivative of sinh.

## 3. The second Yang mean

Write $C=\cosh t$, $S=\sinh t$. For $t>0$ put
\[
 f_V(t)=\tfrac12\log\frac{2C}{1+C}.
\]
This is positive, and $-\log F_V(\cosh t)=f_V(t)$. Direct differentiation gives
\[
 f'_V=\frac{S}{2C(C+1)},\qquad f''_V=\frac{1+C-C^2}{2C^2(C+1)}.
\]
The latter changes sign once from positive to negative: $C$ increases strictly from $1$ to infinity, and $C^2-C-1$ is strictly increasing for $C\ge1$. The function $h_V=f_V-tf'_V$ is continuous at zero with value zero. For $t\ge1$, $f_V(t)\ge f_V(1)>0$, whereas $t f'_V(t)\le t/[2(C+1)]\le1/t$. Thus $h_V$ is positive eventually. Section 2 yields its unique positive zero $\tau_V$, the first displayed stationary equation, and $1/f'_V(\tau_V)$ is the stated index.

## 4. The integral means

For $R_1$, $S/t\ge1$ and $S/t\le e^t$ for $t>0$ (differentiate $t e^t-\sinh t$ starting at zero). For $t\ge1$ we also have $S\ge e^t/4$, because $e^{2t}\ge2$. Hence
\[
 1-\frac{\log4+\log t}{t}\le \frac{\log(S/t)}{t}\le1.
\]
The left side tends to one, proving the exact reciprocal index $1$.

For $R_2$ put $f_R(t)=\log(t/\tanh t)>0$. Differentiation gives
\[
 f_R'=\frac1t-\frac2{\sinh(2t)},\qquad
 f_R''=-\frac1{t^2}+\frac{4\cosh(2t)}{\sinh^2(2t)}.
\]
It remains to show that $s(u)=\sinh^2 u-u^2\cosh u$ changes sign exactly once from negative to positive, since $f_R''=-s(2t)/(t^2\sinh^2(2t))$. We do this without a series expansion. For $u>0$ let $C=\cosh u,S=\sinh u$ and set
\[
 B=2u C-3S,\qquad A=u(C^2+1)-2SC,\qquad
 g=2\log(S/u)-\log C.
\]
All extend continuously to zero with value zero. Since
\[
 B'=2u S-C,\quad B''=S+2uC>0,
\]
$B'$ increases strictly from $-1$ and is positive at $u=2$, since $B'(2)=3\sinh 2-e^{-2}>0$ by $S>u$. Thus $B'$ changes sign once. Also $B(2)=4C-3S>0$, since $S<C$, so $B$ has exactly one positive crossing. Next,
\[
 A'=SB.
\]
Consequently $A$ decreases and then increases; $A(3)>0$ because $S<C$ and $3(C^2+1)>2C^2$. Therefore $A$ has exactly one positive crossing. Finally
\[
 g'=\frac{2C}{S}-\frac2u-\frac{S}{C}
   =\frac{A}{uSC}.
\]
This derivative switches from negative to positive exactly once. For $u>4$ it is greater than $1/2$ because $C/S>1$, $S/C<1$ and $2/u<1/2$. By the mean value theorem, $g$ becomes positive, with exactly one positive crossing. Since $g=\log(S^2/(u^2C))$, it has the same sign as $s(u)$ for $u>0$, as desired.

To apply Section 2, the expression
\[
 h_R(t)=f_R(t)-1+\frac{2t}{\sinh(2t)}
\]
has continuous zero value at the origin: write $f_R(t)=\log(\cosh t/(\sinh t/t))$ and use the continuous extension of $\sinh t/t$. At $t=e^2$, $f_R(t)>\log t=2$ since $\tanh t<1$, so $h_R(t)>0$. The lemma gives the unique point $\tau_R$ and $\operatorname{ind}(R_2)=1/f'_R(\tau_R)$.

Both exact stationary equations can be evaluated by convergent brackets using the strict sign change. At each refinement evaluate two distinct trisection points to increasing precision: at least one is not the unique root, so a sign is eventually decided. The retained interval has at most two thirds the previous length. The exact values do not require numerical root approximations.

## 5. Equality, and an example already implicit in the source

For compatible $m_1,m_2$, the regularization of $m_1\odot m_2$ is the product of those of $m_1$ and $m_2$. Hence the normalized logarithms add, and the reciprocal-index inequality is the supremum-norm triangle inequality. If $a_i=\sup|W_{m_i}|$, equality holds precisely when there are one common sign $\epsilon\in\{-1,1\}$ and positive $t_j$ with $\epsilon W_{m_i}(t_j)\to a_i$ for both $i$.

For necessity, choose arbitrarily near-extremizers of the sum. If neither sign allowed simultaneous approximation to both suprema, each sign would have a positive tolerance at which simultaneous approximation failed. Taking the smaller tolerance, a near-extremizer of the sum supplies both approximations for its own sign, a contradiction. Thus one fixed sign works for every positive tolerance. Choosing the tolerances $1/(j+1)$ gives the joint sequence by squeezing; sufficiency follows immediately by adding the two limits. This also covers zero norms.

The claimed necessity of the power relation in Problem 1 fails already by taking $m_1=A^{(1/3)}$, $m_2=T^{(1/3)}$, where $T$ is the second Seiffert mean. Raïssouli's Lemma 7.1, Theorem C, Eq. (7.3) and Lemma 2.3 identify these means and their compatible product by
\[
 F_{m_1}(z)=\left(\frac2{z+1}\right)^{1/3},\qquad
 F_{m_2}(z)=z^{-1/3}.
\]
Their actual mean functions are the explicit inverse-transform integrals from Lemma 2.3. To verify the profile identification directly, for any continuous admissible $Z$ define
\[
 m_Z(a,b)=\frac{b-a}{\displaystyle\int_1^{b/a}\frac{1}{u}Z\left(\frac{u^2+1}{2u}\right)\,du}
 \quad(a\ne b),\qquad m_Z(a,a)=a.
\]
Writing $J_Z(v)=\int_1^v u^{-1}Z((u^2+1)/(2u))\,du$, its generated-function primitive equals $-J_Z(x^{-1})=(x-1)/m_Z(x,1)$. The integrand is continuous on the positive half-line, so differentiation gives $Z((x^2+1)/(2x))/x$. Taking $x=e^t$ yields $Z(\cosh t)$ for the generated profile. This applies to each of the two displayed $Z$ functions and their product, which are continuous and admissible.

Write $C=\cosh t$. Both normalized logarithms have absolute value at most $1/3$, using $1\le (C+1)/2\le C\le e^t$. They tend to $-1/3$ together: $C\ge e^t/2$ gives $(C+1)/2\ge e^t/4$ and the two log-ratio lower bounds. Their individual indices are $3$, and the product index is $3/2$ by the equality criterion. Were $m_2$ a power of $m_1$, the profiles would satisfy $\log z=q\log((z+1)/2)$ for all $z>1$. At $z=3,7$ this would force $\log 7=2\log3=\log9$, impossible. Conversely a nonnegative power relation for a compatible pair gives equality since $W_{m_2}=qW_{m_1}$. The example is a direct consequence of known source profiles, not a separate historical result.

## Verification

The accompanying [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/bff6d916e0f6f4e733771b9bbcb9f743d8fae926/results/analysis/raissouli-bivariate-mean-index-exact-values/lean) verifies the three exact source-normalized index values, stationary-root uniqueness, reciprocal-index identity (including infinity), compatible-pair equality criterion, and non-power example. It uses the generated-function normalization of Raïssouli’s Theorem B; the earlier inverse-transform bijection itself is not formalized. The three profiles and explicit integral representation are derived in Lean. No additional mathematical assumptions are needed for the normalized results.

## AI Usage

OpenAI Dot developed the argument and drafted the original note. A subsequent AI formalization replaced the series proof with the elementary derivative chain.

## AI Reviewers

A separate OpenAI Dot reviewer checked the original derivation; another independent review checked the modified proof, source normalization, and all 18 Lean modules by fresh compilation.

## Revision history

First published 29 December 2026; revised 31 December 2026. Compared with the [first published version](https://github.com/alexlegeartis/MathNotSlop/blob/1e431cd90d9cf9e2f42b0fee213ef8251fbc88b3/results/analysis/raissouli-bivariate-mean-index-exact-values/note.pdf), the curvature proof is simplified, the profiles are derived explicitly, and Lean verification is added. Exact mathematical conclusions unchanged.

## References

- M. Raïssouli, *Index of a bivariate mean and applications*, J. Inequal. Appl. 2016:224, DOI [10.1186/s13660-016-1156-3](https://doi.org/10.1186/s13660-016-1156-3). Theorem B, Lemmas 2.1 and 2.3, Definition 5.1, Theorem 6.4 and Problem 1, Lemma 7.1 and Eq. (7.3), Theorem 8.1(i), Proposition 8.4 and Problems 2–3.
- M. Raïssouli, *On an approach in service of mean-inequalities*, J. Math. Inequal. 10(1), 83–99 (2016), DOI [10.7153/jmi-10-08](https://doi.org/10.7153/jmi-10-08).
- M. Chergui, *A note on some inequalities involving the two Raissouli means*, Int. J. Math. Anal. 11(2),79–84 (2017), DOI [10.12988/ijma.2017.612133](https://doi.org/10.12988/ijma.2017.612133), Theorems 2.1 and 2.2.
