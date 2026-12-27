> Paraphrased original question: Determine an asymptotic formula for $\sum_{h\bmod q}^{*}C(h,q)K(h,1,r;q)$ as $q\to\infty$ through arbitrary integers, for each fixed positive integer $r$.

> Source: [original question](https://www.impan.pl/shop/en/publication/transaction/download/product/82450#page=2).


Write $e_m(x)=\exp(2\pi i x/m)$, let $B(x)=x-\lfloor x\rfloor-1/2$ outside integers and $B(x)=0$ at integers, and let stars restrict sums to units. Set $$C(h,q)=\sum_{a\bmod q}^*B(a^{-1}/q)B(ah/q),\qquad
 K(h,1,r;q)=\sum_{b\bmod q}^*e_q(hb^r+b^{-r}).$$ Write $$S_r(q)=\sum_{h\bmod q}^*C(h,q)K(h,1,r;q).$$ Zhang (W. Zhang 2003) conjectured the main term $-q\varphi(q)/(2\pi^2)$; Wang (Wang 2012) repeated the question while printing an odd-squarefull main term with $\varphi(q)^2$ instead of $q\varphi(q)$. The known $r=1$ formula for arbitrary modulus is recorded in (T. Zhang and Zhang 2006, Eq. (2)). Its generalization in (T. Zhang and Zhang 2006, Eq. (4)) prints the same correction factor for general $r$, which turns out not to be correct.

::: theorem
**Theorem 1**. *For fixed positive integer $r$, every $\epsilon>0$, and $q>2$, define $$H_{m,c}(k)=\sum_{b\bmod m}^*e_m(ckb^r),\qquad
 c_{p^a}=(q/p^a)^{-1}\pmod{p^a}\quad(p^a\Vert q).$$ Then $$S_r(q)=-\frac{q\varphi(q)}{2\pi^2}
 \prod_{p\Vert q}\left(1+\frac{H_{p,c_p}(1)}{p(p-1)}\right)
 +O_{r,\epsilon}(q^{3/2+\epsilon}).$$ The product's modulus is bounded above and below by positive constants depending only on $r$. Thus this gives a multiplicative asymptotic as $q\to\infty$.*

::: proof
*Proof.* Put $U_q=\{u\in\mathbb Z:-q/2<u\le q/2,\ u\ne0\}$. The finite Fourier expansion is $$B(x/q)=\sum_{u\in U_q}f_q(u)e_q(ux),\qquad
 f_q(u)=\frac{i}{2q}\cot(\pi u/q).$$ Indeed the zero coefficient is zero, and for $z=e_q(-u)$ the identities $\sum_{x=1}^{q-1}z^x=-1$ and $\sum_{x=1}^{q-1}xz^x=-q/(1-z)$ give the displayed coefficient. In particular $|f_q(u)|\le 1/(2\pi |u|)$.

Substitute $x=a^{-1}$ and $y=ah$ so that $h=xy$, and replace $b$ by its inverse. The substitutions are bijections on the respective units, giving $$S_r(q)=\sum_{u,v\in U_q}f_q(u)f_q(v)T_q(u,v),\quad
 T_q(u,v)=\sum_{b,x,y\bmod q}^*
 e_q(xy/b^r+ux+vy+b^r).$$ The Chinese remainder theorem factors $T_q$ into local sums $T_{p^a,c_{p^a}}$ with the same expression but phase $e_{p^a}(c_{p^a}\cdot)$.

Fix $m=p^a$, a unit $c$, and $t=b^r$. Summing over $y$ leaves $$e_m(ct)\sum_{x\bmod m}^* e_m(cux)R_m(x/t+v),$$ where $R_{p^a}(z)=p^a1_{p^a\mid z}-p^{a-1}1_{p^{a-1}\mid z}$. If $a\ge2$ and $p\mid v$, neither congruence can hold for a unit $x$. Otherwise enumerate the coset $x=-tv+jp^{a-1}$, $0\le j<p$. Its contribution is $$e_m(ct(1-uv))\left(p^a-p^{a-1}\sum_{j=0}^{p-1}e_p(cuj)\right).$$ After summing in $b$ this yields $$T_{p^a,c}(u,v)=p^a1_{p\nmid uv}H_{p^a,c}(1-uv)\quad(a\ge2).$$ For $a=1$, the Ramanujan sum is $p1_{p\mid z}-1$. The first term contributes only for $p\nmid v$, and the second is $-R_p(u)e_p(ct)$. Thus $$T_{p,c}(u,v)=
 \begin{cases}
 pH_{p,c}(1-uv)+H_{p,c}(1),&p\nmid uv,\\
 H_{p,c}(1),&\text{exactly one of }u,v\text{ is divisible by }p,\\
 -(p-1)H_{p,c}(1),&p\mid u,\ p\mid v .
 \end{cases}$$ These formulas include $p=2$.

We next show the uniform elementary bound $$|H_{p^a,c}(k)|\le A_r p^{a/2}(p^a,k)^{1/2}.$$ It is trivial for $p^a\mid k$. Otherwise remove $p^j$, $j=v_p(k)<a$, from the phase, reducing to modulus $p^d$ with $d=a-j$ and unit coefficient, and picking up a factor $p^j$. For $d=1$, the indicator of the nonzero $r$th powers times their fiber size $g=(r,p-1)$ is a sum of $g$ multiplicative characters. The usual prime-field Gauss sum bounds give at most $r\sqrt p$. For $d\ge2$, put $s=v_p(r)$. When $d\ge2s+2$, sum over the lifts $b=b_0+j_0p^{d-s-1}$, $0\le j_0<p^{s+1}$. All terms beyond the linear term in $b^r$ vanish modulo $p^d$. The linear term is a unit multiple of $j_0p^{d-1}$ since $b_0$ is a unit; summing these lifts gives zero. The remaining range $2\le d\le2s+1$ has trivial bound $p^d\le r^{3/2}p^{d/2}$. Undoing the factor $p^j$ proves the claim. Consequently $$|T_q(u,v)|\le (2A_r)^{\omega(q)}q^{3/2}(q,1-uv)^{1/2}.$$

For $uv\ne1$, majorize the last gcd factor by $\sum_{d\mid q,\ d\mid1-uv}\sqrt d$. For each divisor $d$ the sum of $1/|uv|$ over such pairs is bounded by four times $$\sum_{\substack{1\le n\le q^2\\ n\equiv\pm1\bmod d}}\frac{\tau(n)}n,$$ with $n=1$ omitted except for the negative product $uv=-1$ when $d\mid2$. Writing $n=\ell d\pm1$ for $d\ge3$ and using $\tau(n)\ll_\eta n^{\eta/2}$ bounds this by $O_\eta(q^\eta\log(2q)/d)$; the same bound holds for $d=1,2$ with absolute constant changes. Hence the off-diagonal contribution is $$\ll_{r,\eta} (2A_r)^{\omega(q)}q^{3/2+\eta}
 \log(2q)\sum_{d\mid q}d^{-1/2}
 =O_{r,\epsilon}(q^{3/2+\epsilon}),$$ on choosing $\eta$ sufficiently small and using standard divisor bounds.

The only pairs with $uv=1$ are $(1,1)$ and $(-1,-1)$. Their local factors equal $p^a\varphi(p^a)$ for $a\ge2$, and $p(p-1)+H_{p,c_p}(1)$ for $a=1$. The Fourier prefactor is $$f_q(1)^2+f_q(-1)^2=-\frac{\cot^2(\pi/q)}{2q^2}
 =-\frac1{2\pi^2}+O(q^{-2}).$$ Each relative prime factor has modulus in $[1-1/p,1+1/p]$ by the trivial estimate $|H_{p,c}(1)|\le p-1$. The stronger prime-field estimate already proved gives a correction $O_r(p^{-3/2})$, whose sum converges uniformly. The product is therefore bounded above and away from zero, and the prefactor replacement costs $O_r(1)$. Finally $\varphi(q)\ge q^{1-o(1)}$, so the error is little-oh of the main term for any fixed sufficiently small $\epsilon$. ◻

# Related Work

For $r=1$ the local sum $H_{p,c}(1)=-1$ recovers the known formula in (T. Zhang and Zhang 2006). For squarefull $q$ the product is empty and the correct coefficient is $-q\varphi(q)/(2\pi^2)$. In particular the odd-squarefull family $q=3^{2k}$ contradicts the $\varphi(q)^2$ coefficient printed in (Wang 2012); for $r=1$ this correction was already implicit in the earlier formula.

The dependence on $r$ cannot be omitted: at $q=3\cdot5^{2k}$ and $r=2$, the sole first-power prime is $3$, its CRT coefficient is $1\bmod3$, and both nonzero squares equal $1\bmod3$. Thus $H_{3,1}(1)=-1+i\sqrt3$ and $$\frac{S_2(q)}{-q\varphi(q)/(2\pi^2)}\longrightarrow
 \frac56+\frac{i\sqrt3}{6}.$$ The $r$-independent formula in (T. Zhang and Zhang 2006, Eq. (4)) predicts $5/6$, although its condition $(r,\varphi(q))>1$ holds. The complex values are intrinsic to the source's exponential-sum definition. Even the real part distinguishes the formulas if $r=4$ and $q=5\cdot11^{2k}$, because the correction then uses $4e_5(1)$ instead of $-1$. The contribution is the corrected all-modulus, fixed-$r$ formula, not a new claim for the previously known $r=1$ case.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot; mathematical derivation and drafting by the research agent. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical and primary-source audit by OpenAI Dot passed on 27 December 2026. No human peer review or Lean formalization is claimed.


# References

Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.

Wang, Tingting. 2012. "On the hybrid mean value of Cochrane sums and generalized Kloosterman sums." *Acta Arithmetica* 153: 191--97. <https://doi.org/10.4064/aa153-2-4>.

Zhang, Tianping, and Wenpeng Zhang. 2006. "On the $r$-th hyper-Kloosterman sums and its hybrid mean value." *Journal of the Korean Mathematical Society* 43: 1199--1217. <https://doi.org/10.4134/JKMS.2006.43.6.1199>.

Zhang, Wenpeng. 2003. "A sum analogous to Dedekind sums and its hybrid mean value formula." *Acta Arithmetica* 107: 1--8. <https://www.impan.pl/shop/en/publication/transaction/download/product/82450>.
