# The signed Nagell–Ljunggren equation (2002)

Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

December 16, 2026

## Abstract

We prove the full integer classification in the signed Nagell–Ljunggren problem. The December 14 OpenAI preprint gives the positive-base classification and a spectral height inequality for signed primitive sums. We apply the inequality to a negative base, reduce to four prime indices, and settle the remaining equations using cyclotomic units, Taylor estimates and short exact certificates. The only negative-base solution is $(x,y,n,q)=(-19,7,3,3)$.

## Statement and proof

For $x\ne1$ put $N_n(x)=(x^n-1)/(x-1)$. In 2002, Bugeaud and Mignotte [§ 11](https://www.e-periodica.ch/view/ens-001/2002/48/426) conjectured that $(-19,7,3,3)$ is the only solution with negative base. Bennett and Levin [Eq. (1) and (NL)](https://personal.math.ubc.ca/~bennett/BeLe-Mona-2015.pdf#page=2) later stated the problem in a single signed formulation. We include both signs of $y$ when the exponent is even.

**Theorem 1.** The integer solutions to

$$
N_n(x)=y^q,\qquad |x|>1,\quad |y|>1,\quad n>2,\quad q\ge2
$$

are

$$
(3,\pm11,5,2),\qquad (7,\pm20,4,2),\qquad
(18,7,3,3),\qquad (-19,7,3,3).
$$

*Proof.* The listed tuples are solutions by direct evaluation. The case $x>1$ is OpenAI’s [Corollary 8.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3189-L3195); the left side is positive, so changing the sign of $y$ produces precisely the stated extra square roots. Consider an unlisted solution with $x<0$. By Bennett–Levin [Proposition 1](https://personal.math.ubc.ca/~bennett/BeLe-Mona-2015.pdf#page=2), $q$ is odd, $|x|\ge10^4$, and every prime divisor of $n$ is at least $5$. In particular $n$ is odd and $y>1$. We may replace $q$ by one of its prime divisors $q_0$ and $y$ by $y^{q/q_0}$. An unlisted solution cannot become $(-19,7,3,3)$ because $|x|\ge10^4$.

Lemma 2 gives $n\in\{5,7,11,13\}$, and $n\in\{5,7\}$ if $q\ge5$. Writing $n=p$, the left side is $\Phi_p(x)$. Lemma 3 excludes $p\ne q$. The remaining pairs $p=q=5,7$ are excluded by Lemma 4.

## A signed spectral cutoff

**Lemma 2.** Suppose $u\ge10^4$ is an integer, $n$ is odd with every prime divisor at least $5$, and $N_n(-u)$ is a $q$-th power for an odd prime $q$. Then $n\le13$; if $q\ge5$, then $n\le7$.

*Proof.* Apply [OpenAI’s master inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1184-L1216) for the dihedral cover $D$ to the primitive signed sum

$
A=B+C,\qquad A=1,\quad B=-u^n,\quad
C=u^n+1=(u+1)N_n(-u).
$$

The source equation labelled `eq:master` holds for integer inputs with $|A|\le\min(|B|,|C|)$; it does not require $B,C>0$. Its normalized magnitudes are $(a,1-a,1)$, where $a=C^{-1}$, and its height is $H=\log C$. The Archimedean term from `eq:F3RD` is $R_D=\tfrac12\log Z_{4-2a}(a^{2/3})<.232$, just as in the corresponding small-$a$ estimate in Section 8 of [OpenAI, December 14, 2026](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex). In fact $a^{2/3}<.0025$, and $1.589^3>4+3(.0025)(1.589)$ bounds the positive root. The cover’s finite-place estimates apply to the signed rational input; they use $r^2=-B/C$ and orders of the three terms.

We rule out $n\ge15$ if $q=3$, and $n\ge11$ if $q\ge5$. Use the parameters

$$
\begin{array}{c|r|r|r|r|r}
 &n_{\min}&G&\eta&\rho&s_2\\ \hline
q=3&15&.04202&.031&.235&.2314\\
q\ge5&11&.05112&.043&.244&.23
 \end{array}
$$

and give $B$ target $.146745m-\eta$ at a prime where its order is $m>0$, and $C$ target $Gm$ at order $m>0$. All other targets are zero. Let $E$ be the product of primes where $0<v_\ell(C)<3$ in the first row, or $0<v_\ell(C)<4$ in the second. Because the $q$-th power contributes either zero or at least $q$ to $v_\ell(C)$, one has $E\mid u+1$.

We give the local accounting to record the change from the positive-base argument in [§ 8](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex). At tame primes dividing $B$, the short flag and the choice of weight $w=c/2$ in `eq:gainD` give gain exceeding

$$
.29349c+\frac{c\log(1-1/c)+1}{2.6},\qquad c=m/2.
$$

At $3\mid B$ the same bound has $c=m/2-3/2$ and the finite height correction adds $1/2$. The logarithmic term increases with $c>1$. At $c=7,11/2,5,4$ its respective lower bounds are $-.031,-.043,-.045,-.058$; these imply no loss at the odd primes of $B$ in either row. At $2\mid B$, the lemma labelled `lem:Dtwo` gives a saving at least

$$
.48796+(m-4)T_0/2+.3065-(.146745m-\eta)
 \ \ge\ .48796-.58698+.3065+\eta>s_2
$$

using $T_0\ge.29349$.

At tame primes dividing $C$ the lemma `lem:F4good` meets the target for $m\ge3$ in the first row and $m\ge4$ in the second. At $m=1,2$ the zero-weight bound (`lem:F4off`) gives loss at most $Gm+(5/13)(1-m/2)<\rho$. In the second row a tame prime of order $m=3$ is in $E$, and the order-three estimate gives loss at most $3(.05112-.04202)=.0273<\rho$. At $3\nmid B$, the lemma `lem:Dthree` gives loss at most $7/78$ when $C$ is a unit or of order $m\ge3$. At $m=1,2$ its proof bounds the losses by $G+11/39$ and $2G+7/78$, both at most $7/78+\rho$. At $2\mid C$, `lem:Dtwo` gives saving at least $.3081$ for $m=3$ and $.3097$ for $m\ge4$, at its order-four rate and hence at either target here. At $m=1,2$ the losses are at most $G-1/26$ and $2G-5/26$, both below $\rho-s_2$. At tame primes not dividing $BC$ the loss is zero. Thus the sum of finite losses in the source inequality is at most

$$
\rho\log E+\tfrac7{78}\log3-s_2\log2.
$$

The total target for $B$ is $.146745 n\log u-\eta\log\operatorname{rad}(u)$, while for $C$ it is $G H$. The source constant is $f_D=-.256040$, an upper bound in `eq:Ffee`. Using $\operatorname{rad}(u)\le u$ and $0<H-n\log u=\log(1+u^{-n})$, the master inequality implies

$$
[(.146745+G-1/6)n-\eta]\log u-\rho\log E
 <.2321+f_D+(1/4+7/78)\log3-s_2\log2.
$$

Here the extra $.0001$ more than covers $.146745(H-n\log u)$; the remaining coefficient of $H$ after this substitution is positive. The right side is $<.190$ or $<.200$, respectively. The left side is at least

$$
[(.146745+G-1/6)n_{\min}-\eta-\rho]\log u-\rho/u,
$$

which is $>.60$ or $>.51$ for $u\ge10^4$. The numerical comparisons are rationally certified in [the appendix](#appendix-exact-replay). This is a contradiction in both rows. The assumptions on the prime factors of $n$ now give the claimed remaining indices.

## Distinct exponents

**Lemma 3.** Let $u\ge10^4$. The following equations have no solutions with $y>1$: $\Phi_p(-u)=y^q$ for $p=5,7$ and odd prime $q\ne p$, and for $p=11,13$ and $q=3$.

*Proof.* For $p=5,7$, Mihăilescu’s signed exponent bound [Theorem 1](https://doi.org/10.1016/j.jnt.2006.10.010) gives $q<(p-1)^2$; the coprimality in that theorem follows from $\Phi_p(-u)\equiv1\pmod u$. We use a real cyclotomic unit for $p=5,7,11$.

Put $x=-u$, $\zeta=e^{2\pi i/p}$, $K=\mathbb Q(\zeta)$, $d=(p-1)/2$, and let $K^+$ denote its maximal real subfield. The class number of $K$ is one for these three $p$. The Minkowski bounds are $<2,<5,<59$, respectively. For $p=7$ the residue degrees above $2,3$ are $3,6$, so no nontrivial ideal of norm $<5$ occurs. For $p=11$, primes above $2,3,5,7$ have degrees $10,5,5,10$, and the only nonramified degree-one prime norm $<59$ is $23$. The element $\zeta^3-\zeta+1$ has absolute norm $23$, by the resultant with $\Phi_{11}$, and its conjugates generate all the primes above $23$. The prime above $11$ is generated by $1-\zeta$.

The value $\Phi_p(x)$ is divisible by $p$ only when $x\equiv1\pmod p$, and then to order one, which a $q$-th power cannot have. Thus the ideals of the factors $x-\zeta^a$ are pairwise coprime and are $q$-th powers. Write $x-\zeta=\epsilon\beta^q$ with $\epsilon$ a unit. By Kronecker’s theorem $\epsilon/\bar\epsilon$ is a root of unity, and reduction at $1-\zeta$ puts it in $\mu_p$. Since $q\ne p$, multiplying $\beta$ by a suitable root of unity makes $\epsilon$ real. For $\mu=\beta/\bar\beta$ put

$$
\varphi=(x-\zeta^{-1})\left(\frac{\mu-1}{\zeta-\zeta^{-1}}\right)^q
 =\epsilon\left(\frac{\beta-\bar\beta}{\zeta-\zeta^{-1}}\right)^q.
$$

This is a real unit: $\beta-\bar\beta$ divides $\beta^q-\bar\beta^q=\epsilon^{-1}(\zeta^{-1}-\zeta)$ and is divisible by $1-\zeta$, whereas $\zeta^{-1}-\zeta$ generates that prime. In particular $|\operatorname{N}_{K^+/\mathbb Q}\varphi|=1$. This unit construction is the one used in [Lemma 3](https://doi.org/10.1016/j.jnt.2006.10.010).

Write $\zeta_i=\zeta^i$, $D_i=\zeta_i-\zeta_i^{-1}$, $\theta_i=\arg(u+\zeta_i)$ for $1\le i\le d$. Since $|\theta_i|\le |D_i|/[2(u-1)]$, each conjugate has the phase

$$
\mu_i=\exp(2\mathrm i\theta_i/q+2\pi\mathrm i j_i/q),\quad j_i\bmod q.
$$

At a principal phase $j_i=0$ we have $|\mu_i-1|/|D_i|\le1/[q(u-1)]$. Any phase has ratio at most $p/2$, since $|D_i|\ge4/p$.

First consider $p=5,7$ and $q>d$. With at least one principal phase the norm is at most

$$
2^d u^{d-q}\left[\frac2q(p/2)^{d-1}\right]^q<1.
$$

For each $p$, the expression is maximized by the smallest allowed $u=10^4$ and $q=3$ or $5$, respectively: write it as $2^d u^d [2(p/2)^{d-1}/(qu)]^q$ for the $q$-comparison. Thus no phase is principal. Set $s_j=2\sin(\pi j/q)$, $1\le j\le(q-1)/2$, and replace each $j_i$ by its representative up to sign. We have $s_{j_i}\ge4/q$ and

$$
\bigl||\mu_i-1|-s_{j_i}\bigr|\le2/[q(u-1)].
$$

The absolute logarithmic error in this factor is at most $1/(2u-3)$. Also $|\log(|x-\zeta_i^{-1}|/u)|\le1/(u-1)$; and $\prod_i|D_i|=\sqrt p$, by the norm of $1-\zeta^2$. The norm identity therefore gives

$$
\left|\log\frac{u}{U_0}\right|\le\frac1{u-1}+\frac q{2u-3},
 \qquad U_0=\left(\frac{\sqrt p}{\prod_i s_{j_i}}\right)^{q/d}.
$$

For $q\le31$ and $u\ge10^4$ the logarithmic bound is $<.004$, and $|e^z-1|\le2|z|$ for $|z|\le.004$ gives $|u-U_0|<3(q+1)$. Only the multiset of phases matters. The verifier in [the appendix](#appendix-exact-replay) encloses each $U_0$ in an integer interval of width at most $2$, checks all integers in the resulting intervals and finds no $q$-th power. This covers exactly four pairs at $p=5$ and eight at $p=7$.

For $p=7,13$ and $q=3$, let $h=(p-1)/3$. The truncations through the constant of $u^h(1+1/u)^{-1/3}$ are

$$
u^2-u/3+2/9,\qquad
u^4-u^3/3+2u^2/9-14u/81+35/243.
$$

After clearing the respective denominators, the numerators are nonzero modulo $3$. Thus both approximants have distance at least $1/243$ from every integer. The alternating binomial remainder has absolute value $<1/u$. The additional factor $(1+u^{-p})^{1/3}$ giving the actual cube root changes it by $<u^{h-p}$, so the discrepancy is $<2/u<1/243$.

Finally take $p=11,q=3,d=5$. A nonprincipal phase has $17/10<|\mu_i-1|<7/4$, since the error from $\sqrt3$ is $<2/[3(u-1)]$. At a principal phase, $|\theta_i|\ge|\sin\theta_i|=|D_i|/(2|u+\zeta_i|)$, so the ratio $|\mu_i-1|/|D_i|$ is at least $1/[6(u+1)]$. If the number $j$ of principal phases is $0$ or $1$, the norm is at least

$$
(u-1)^5[6(u+1)]^{-3j}(17/20)^{3(5-j)}>1.
$$

For $j\ge2$, using $\prod_i|D_i|=\sqrt{11}$, the upper bound decreases with $j$. At $j=2$ it is below

$$
\frac{2^{11}(2/3)^6(7/4)^9}{11u}<1.
$$

Both inequalities follow already at $u=10^4$, using $u-1\ge u/2$ and $u+1\le2u$. This exhausts the pairs.

## The two small diagonal exponents

**Lemma 4.** For $p=5$ or $7$, the equation $\Phi_p(x)=y^p$ has no integer solution with $|x|,|y|>1$.

*Proof.* Let $\zeta=e^{2\pi i/p}$, $K=\mathbb Q(\zeta)$, $d=(p-1)/2$, and $\lambda=1-\zeta$. The Minkowski bound

$$
(4/\pi)^d\frac{(p-1)!}{(p-1)^{p-1}}p^{(p-2)/2}
$$

is less than $2$ for $p=5$ and less than $5$ for $p=7$. For $p=7$ the residue degrees of $2$ and $3$ are $3$ and $6$, respectively; hence there is no ideal of norm $2,3,$ or $4$. Both fields have class number one.

If $x\equiv1\pmod p$, lifting the exponent gives $v_p(\Phi_p(x))=1$, which is impossible. Otherwise the ideals $(x-\zeta^j)$, $1\le j<p$, are pairwise coprime, since a common prime would divide $\zeta^i-\zeta^j$ and so lie over $p$. They are therefore $p$-th powers of ideals. Also every rational prime $\ell\mid y$ has $\operatorname{ord}_\ell(x)=p$: if $x\equiv1\pmod\ell$, then $\Phi_p(x)\equiv p\pmod\ell$. In particular $\ell\equiv1\pmod p$; since $\Phi_p(x)>1$ and $p$ is odd, $y>1$ and $y\equiv1\pmod p$.

Write $x-\zeta=\epsilon b^p$ with $\epsilon$ a unit. By Kronecker’s theorem, $\epsilon/\bar\epsilon$ is a root of unity, and it belongs to $\langle\zeta\rangle$ because it is $1$ modulo $\lambda$. Since $b/\bar b\equiv1\pmod\lambda$ and $v_\lambda(p)=p-1$, we have $(b/\bar b)^p\equiv1\pmod{\lambda^p}$. Consequently $(x-\zeta)/(x-\zeta^{-1})\equiv\zeta^s\pmod{\lambda^p}$ for some $s$. In $O_K/(\lambda^4)$, with coefficients in $\mathbb F_p$ and $u=(x-1)^{-1}\bmod p$, we have

$$
\frac{x-\zeta}{x-\zeta^{-1}}
 =1+2u\lambda+(u+2u^2)\lambda^2+(u+3u^2+2u^3)\lambda^3.
$$

Comparison with $(1-\lambda)^s$ gives $s=-2u$ and then $u(u+1)(2u+1)/3=0$. Thus $x\equiv0$ or $-1\pmod p$. As $y^p\equiv1\pmod{p^2}$ and $\Phi_p'(0)=1$, $\Phi_p'(-1)=(1-p)/2$, Taylor expansion at $0$ or $-1$ gives the corresponding congruence modulo $p^2$.

Let $s_0\in\{0,-1\}$ be the resulting residue representative. There exists $\gamma\in O_K$ such that

$$
\gamma^p=(x-\zeta)/(s_0-\zeta).
$$

Indeed the denominator is a unit. The quotient differs from $1$ by an element of valuation at least $2$ at the ramified prime, using $v(p)=1$, so its binomial $p$-th-root series converges: the valuation of the $j$-th binomial coefficient is $-j-v_p(j!)$. At every other prime its valuation is divisible by $p$; after dividing by a uniformizer power to make it a unit, the $p$-th-root polynomial has squarefree reduction. Thus the cyclic Kummer extension is unramified everywhere, and class number one makes it trivial by the Hilbert class field theorem. Integrality of the root follows from its monic equation. With $\sigma_j(\zeta)=\zeta^j$, put $\gamma_j=\sigma_j(\gamma)$; their ideals are pairwise coprime and $|N_{K/\mathbb Q}\gamma_j|=y$.

If $s_0=0$, the algebraic integer $\gamma_1\gamma_{-1}-\gamma_2\gamma_{-2}$ is nonzero, since $|x-\zeta|^2\ne|x-\zeta^2|^2$. All its conjugates have absolute value at most

$$
\frac{4|x|}{p(|x|-1)^{2-2/p}}<1;
$$

apply the mean value theorem to the two $p$-th roots of squared moduli in $[(|x|-1)^2,(|x|+1)^2]$, and use $|x|\ge p^2$. This contradicts integrality of the nonzero norm.

It remains to take $s_0=-1$. Put $X=-x$, allowing either sign, and represent indices by the nonzero integers in $[-d,d]$. For some $k_j\in\mathbb Z/p\mathbb Z$ we have

$$
\gamma_j=X^{1/p}(1+\zeta^j)^{-1/p}\zeta^{k_j}
(1+\zeta^j/X)^{1/p}.
$$

Here $X^{1/p}$ is real, the second factor uses $1+\zeta^j=2\cos(\pi j/p)e^{\pi i j/p}$, and the final factor uses the branch analytic near $1$. Conjugation gives $k_{-j}=-k_j$. Multiplying $\gamma$ by a power of $\zeta$ sets $k_1=0$.

For each of the $p^{d-1}$ phase tuples $(k_1,\ldots,k_d)$, the certificate supplies a vector $t$ of nonnegative integers, a list of exponent tuples $a$ with $0\le a_i\le t_i$, coefficients $c_a\in\mathbb Z[\zeta]$, and a set $D\subseteq\{1,\ldots,d\}$. Write $w=\sum_i t_i\le8$, and define

$$
\Delta=\sum_a c_a\prod_i\gamma_i^{a_i}\gamma_{-i}^{t_i-a_i},
 \qquad J_a=\sum_i\bigl(a_i\zeta^i+(t_i-a_i)\zeta^{-i}\bigr).
$$

All $\sum_i ia_i$ have the same residue modulo $p$. Let $a^0$ be the first tuple in the list and, for $1\le m\le d$, let $j_i$ represent $mi\bmod p$. The integer

$$
r_m(a)=2\sum_i k_{j_i}(a_i-a_i^0)
                 -\frac1p\sum_i j_i(a_i-a_i^0)
$$

describes the phase $\zeta^{r_m(a)}$ of the leading factor in embedding $\sigma_m$, relative to the leading factor for $a^0$. In fact each change in exponent divides the two principal powers of $1+\zeta^{\pm j_i}$ and introduces $\exp(-2\pi i j_i/p^2)\zeta^{2k_{j_i}}$. The linear term in $1/X$ after the leading factor is $\sigma_m(J_a)/p$. The certificate replay checks in $\mathbb Z[\zeta]$ that

$$
\sum_a c_a\zeta^{m^{-1}r_m(a)}=0\quad(1\le m\le d),
 \qquad
 \sum_a c_a\zeta^{m^{-1}r_m(a)}J_a=0\quad(m\in D),
$$

where $m^{-1}$ is taken modulo $p$. After applying $\sigma_m$, these are exactly the cancellations of the constant term and, for $m\in D$, of the linear term.

To see that $\Delta\ne0$, fix $\ell\mid y$. If the minimum exponent of a fixed $\gamma_j$ among supported monomials occurs uniquely at $a_*$, then $\Delta=0$ would imply $\ell\mid N_{K/\mathbb Q}c_{a_*}$: divide by the corresponding minimal power and reduce at a prime over $\ell$ dividing $\gamma_j$, where all the other $\gamma_i$ are units. The replay checks that the gcd of these coefficient norms over all unique minima is nonzero and a power of $p$. This contradicts $\ell\ne p$.

Put $U=|X|$, $b=w/p$, and $L=\sum_a\sum_{j=0}^{p-2}|[\zeta^j]c_a|$. For $r=1$ or $2$, the monomial’s analytic factor after its first $r$ powers of $1/X$ has remainder bounded by

$$
\frac{(b)_r}{r!}U^{-r}(1-U^{-1})^{-b-r}<12U^{-r}
 \qquad(U\ge4).
$$

Indeed the absolute coefficients of each $(1+\eta z)^c$ with $|\eta|=1$, $c\ge0$, are majorized by those of $(1-z)^{-c}$. Multiply and apply Taylor’s inequality to $(1-z)^{-b}$ on $[0,U^{-1}]$. The leading-factor magnitude at $\sigma_m$ is $U^{w/p}\prod_i|1+\zeta^{mi}|^{-t_i/p}$. Since $N(1+\zeta^i)=1$, the product of the last factors over $1\le m\le d$ is $1$. It follows that

$$
\prod_{m=1}^d|\sigma_m(\Delta)|
          \le (12L)^d U^{dw/p-d-|D|}.
$$

The replay checks $e=p(d+|D|)-dw>0$ in every row. An integer $M\ge4$ with $M^e>(12L)^{dp}$ bounds $U<M$, or else the square of this product, the absolute norm of $\Delta$, is less than one. Taking the maximum over all rows gives strict cutoffs $26\,163\,607$ for $p=5$ and $12\,513\,275$ for $p=7$.

Finally, at a split prime $\ell\equiv1\pmod p$, take an order-$p$ root $\omega\bmod\ell$. The equations for the $\gamma_j$ require $(X+\omega^j)/(1+\omega^j)$ to be a $p$-th power in $\mathbb F_\ell$ for $1\le j<p$, with zero allowed. Direct enumeration leaves $X\equiv1\pmod\ell$ in each of the following pairs $(\ell,\omega)$:

$$
\begin{array}{c|l|r}
p &(\ell,\omega)&p^2\prod\ell\\ \hline
 5 &(11,3),(31,2),(41,10),(61,9),(71,5)&1\,513\,792\,775\\
 7 &(29,7),(43,4),(71,20),(113,16)&490\,229\,369.
\end{array}
$$

Together with $X\equiv1\pmod{p^2}$, the strict cutoffs now give $X=1$, contrary to $|x|>1$. All computations in this proof use only the supplied finite table and integer arithmetic ([the appendix](#appendix-exact-replay)).

## Related Work

[Nagell’s 1920 paper](#references) concerns the original equation. Bugeaud and Mignotte [Section 11, p. 164](https://www.e-periodica.ch/view/ens-001/2002/48/426) explicitly conjecture uniqueness of the negative-base solution, in the equivalent normalization $(u^n+1)/(u+1)=y^q$ with odd $n$. Their contemporaneous study [Bugeaud–Mignotte, 2002, pp. 145–151](#references) and survey give restrictions for negative bases. Bennett and Levin [Eq. (1)](https://personal.math.ubc.ca/~bennett/BeLe-Mona-2015.pdf#page=2) give the unified signed formulation used here, and Proposition 1 gives the initial reduction. The positive-index theorem of Bugeaud and Mihăilescu [Bugeaud–Mihăilescu, 2007](https://journals.msp.org/mscand/article/download/659/658) starts with $x>1$; we do not apply it to negative $x$.

For distinct exponents, we use the signed bound and unit construction of Mihăilescu [Mihăilescu, 2007](https://doi.org/10.1016/j.jnt.2006.10.010); the short intervals and their exact verification are developed above. Bugeaud, Hanrot and Mignotte [Bugeaud–Hanrot–Mignotte, 2002](https://doi.org/10.1112/plms/84.1.59) studied small indices using logarithms and superelliptic equations. Mihăilescu [Mihăilescu, 2008](https://doi.org/10.1007/978-3-211-74280-8_15) and Bartolomé and Mihăilescu [Bartolomé–Mihăilescu, 2015](https://arxiv.org/abs/1412.5798v2) treat signed diagonal equations and discuss the small primes. The two diagonal cases are proved here directly; we make no priority claim for those cases.

The distinct-prime criterion of Chen and Mihăilescu [Chen–Mihăilescu, 2026](https://doi.org/10.1007/s11401-026-0018-7) is not needed here. The accessible journal abstract does not specify a sign convention for $x$; Chen’s [summary of the joint work](https://math.xmu.edu.cn/info/1034/25909.htm) states it for positive solutions. Shi and Yang [§§ 12–13](https://arxiv.org/pdf/2612.00065v1) treat the positive-base equation at selected indices and the distinct normalization $\Phi_p(x)=p y^q$ for signed $x\equiv1\pmod p$. Tran Duc Son’s full signed exclusion at $(n,q)=(5,3)$ was retracted by *Integers* [INTEGERS A44, retracted](https://math.colgate.edu/~integers/vol26.html); the separate article [Son, A104](https://math.colgate.edu/~integers/aa104/aa104.pdf) excludes four residue classes modulo $9$ for cubes. Neither is used in the certificate for $(5,3)$.

[OpenAI’s December 14 preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex) proves the positive-base classification and supplies the signed spectral inequality and local tests used here. Its Corollary 8.2 states only $x,y>1$; the signed cutoff and the remaining negative-base proof are given in the present note. The signed classification is not formalized in Lean here.

## Appendix: Exact replay

The scripts require Python 3 and Node.js, with no third-party packages. From the directory containing this manuscript run

```sh
python3 verify-spectral.py
python3 verify-off-diagonal.py
node verify-diagonal.js diagonal-certificate.json
```

Use standard Python execution with assertions enabled. The first script checks the inequalities assembled from the local bounds, using the rational expansion of $\log t$ at $z=(t-1)/(t+1)$ after reducing $1\le t\le2$. It bounds the tail of the first $20$ odd terms by $2z^{41}/[41(1-z^2)]$.

For the off-diagonal search, the second script encloses $\pi$ using Machin’s identity and alternating arctangent series. It bounds $s_j$ by alternating sine series at rational endpoints. If the integral bounds for $W s_{j_i}$ are $l_i\le W s_{j_i}\le h_i$, with $W=10^{74}$, then

$$
\frac{p^qW^{2qd}}{(\prod_i h_i)^{2q}}
 \le U_0^{2d}\le
 \frac{p^qW^{2qd}}{(\prod_i l_i)^{2q}}.
$$

Integer roots of the floored rational endpoints give a closed search interval after expanding by $3(q+1)$. The script unions the intervals for each pair and adds $2\le u<10^4$ as a redundant check. For the $q$-th-power test it may reject first modulo primes congruent to $1$ modulo $q$; any survivor is checked with an exact integer root. The candidate counts include the redundant small values. Every candidate is rejected. The largest number tested is less than $8\cdot10^{25}$, but only $218{,}320$ distinct pairs of exponent row and integer $u$ are tested.

$$
\begin{array}{c|l|l}
p & q\text{ in increasing order} & \text{candidate counts}\\ \hline
5 & 3,7,11,13&9{,}998,\ 9{,}998,\ 10{,}072,\ 10{,}170\\
7 & 5,11,13,17 &9{,}998,\ 10{,}072,\ 10{,}256,\ 11{,}758\\
7 & 19,23,29,31 &13{,}536,\ 20{,}656,\ 44{,}862,\ 56{,}944
\end{array}
$$

The Node.js script verifies all $5+49$ phase rows by exact arithmetic in the integral power basis. It checks cancellation of the specified jets, computes the relevant multiplication determinants exactly, and tests all residues modulo each selected split prime. The inequalities that turn these checks into a finite exclusion are proved in [the diagonal proof](#the-two-small-diagonal-exponents).

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the signed reduction and residual proofs and drafted the note and exact verification code.

## AI Reviewers

Separate OpenAI Dot (Astra 6.3, Max reasoning) passes checked the signed spectral accounting, the cyclotomic phase and valuation arguments, and the exact finite calculations.

## References

T. Nagell, *Note sur l’équation indéterminée $(x^n-1)/(x-1)=y^q$*, Norsk Mat. Tidsskr. **2** (1920), 75–78.

Y. Bugeaud and M. Mignotte, *L’équation de Nagell–Ljunggren $(x^n-1)/(x-1)=y^q$*, Enseign. Math. (2) **48** (2002), 147–168. [Journal scan](https://www.e-periodica.ch/view/ens-001/2002/48/426), especially §11.

Y. Bugeaud and M. Mignotte, *On the Diophantine equation $(x^n-1)/(x-1)=y^q$ with negative $x$*, in *Number Theory for the Millennium I* (Urbana, 2000), A K Peters, 2002, 145–151.

Y. Bugeaud, G. Hanrot and M. Mignotte, *Sur l’équation diophantienne $(x^n-1)/(x-1)=y^q$, III*, Proc. London Math. Soc. (3) **84** (2002), 59–78. [DOI](https://doi.org/10.1112/plms/84.1.59).

Y. Bugeaud and P. Mihăilescu, *On the Nagell–Ljunggren equation $(x^n-1)/(x-1)=y^q$*, Math. Scand. **101** (2007), 177–183. [Article](https://journals.msp.org/mscand/article/download/659/658).

P. Mihăilescu, *New bounds and conditions for the equation of Nagell–Ljunggren*, J. Number Theory **124** (2007), 380–395. [DOI](https://doi.org/10.1016/j.jnt.2006.10.010).

P. Mihăilescu, *Class number conditions for the diagonal case of the equation of Nagell and Ljunggren*, in *Diophantine Approximation*, Developments in Mathematics **19**, Springer, 2008, 245–273. [DOI](https://doi.org/10.1007/978-3-211-74280-8_15).

B. Bartolomé and P. Mihăilescu, *On the equation $X^n-1=B Z^n$*, [arXiv:1412.5798v2](https://arxiv.org/abs/1412.5798v2), 2015.

M. A. Bennett and A. Levin, *The Nagell–Ljunggren equation via Runge’s method*, Monatsh. Math. **177** (2015), 15–31. [Author PDF](https://personal.math.ubc.ca/~bennett/BeLe-Mona-2015.pdf); [DOI](https://doi.org/10.1007/s00605-015-0748-1).

H. Chen and P. Mihăilescu, *New conditions on the Nagell–Ljunggren equation $(x^p-1)/(x-1)=y^q$*, Chinese Ann. Math. Ser. B **47** (2026), 389–412. [DOI](https://doi.org/10.1007/s11401-026-0018-7).

T. D. Son, *On the Nagell–Ljunggren equation $(x^5-1)/(x-1)=y^3$*, Integers **26** (2026), \#A44. [Journal marks this article retracted](https://math.colgate.edu/~integers/vol26.html).

T. D. Son, *A note on the Nagell–Ljunggren equation $(x^n-1)/(x-1)=y^3$*, Integers **26** (2026), \#A104. [Article](https://math.colgate.edu/~integers/aa104/aa104.pdf).

W. Shi and Y. Yang, *Finite simple $C_{pp}$-groups for arbitrary primes*, [arXiv:2612.00065v1](https://arxiv.org/abs/2612.00065v1), 2026.

OpenAI, *Beal’s conjecture and primes of order three*, preprint, December 14, 2026. [Pinned PDF](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf); [pinned TeX source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex).
