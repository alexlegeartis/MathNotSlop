# Sharp powers in Philippon’s two logarithmic inequalities (2000)

Written by Alexey Kravatskiy.  
Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## 1. The original questions

In 2000, Patrice Philippon proposed two lower bounds midway between Liouville’s inequality and conjectures about linear forms in logarithms. The first bounds a sum of local logarithms over finite primes, and the second bounds a single real logarithm. Both ask for a fixed integer power and an asymmetric dependence on the two rational heights.

For $r=a/b$ in lowest terms with $b>0$, write $h(r)=\log\max(|a|,b)$, and normalize $|p|_p=p^{-1}$. In both questions one seeks an integer $B\ge 1$ and real constants $0<\varepsilon<1/2$, $\alpha\ge 1$, $\beta\ge 0$, uniform in $x,y\in\mathbb Q^\times$. Write $S=\{p:|xy^B+1|_p<1\}$ if $xy^B+1\ne0$. For the finite-place question the source reads:

> “on ait $xy^B=-1$ ou”:
>
> $$
> -\sum_{p\in S}\log|xy^B+1|_p
>  \le B\bigl(\alpha h(x)+\varepsilon h(y)
>            +(\alpha B+\varepsilon)(\beta+\textstyle\sum_{p\in S}\log p)\bigr).
> \tag{1}
> $$
>
> [Philippon (2000), p. 167, Conjecture](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2F5892A4670BEB35DE6A07EF8A96E3E1/S0004972700022127a.pdf/addendum-a-quelques-remarques-sur-des-questions-dapproximation-diophantienne.pdf#page=1).

For the real question, in the same notation:

> “satisfaisant $xy^B\ne 1$ on ait”:
>
> $$
>  \log|xy^B-1|
>  \ge -B\bigl(\alpha h(x)+\varepsilon h(y)
>              +(\alpha B+\varepsilon)\beta\bigr).
> \tag{2}
> $$
>
> [Philippon (2000), p. 168, Remark (2)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2F5892A4670BEB35DE6A07EF8A96E3E1/S0004972700022127a.pdf/addendum-a-quelques-remarques-sur-des-questions-dapproximation-diophantienne.pdf#page=2).

On p. 169 Philippon explicitly distinguishes the real inequality from the finite-place one and leaves its derivation from strong $abc$ unclear. [Original pp. 168–169](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2F5892A4670BEB35DE6A07EF8A96E3E1/S0004972700022127a.pdf/addendum-a-quelques-remarques-sur-des-questions-dapproximation-diophantienne.pdf#page=2).

**Theorem.** Using the explicit rational $abc$ theorem in [OpenAI, *The abc conjecture*, December 11, 2026, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L113-L132), inequality (1) holds precisely for $B\ge3$, and inequality (2) holds precisely for $B\ge5$. The exclusions at smaller powers are elementary and do not use $abc$. For the admissible powers there are explicit constants uniform in $B$ within each inequality.

## 2. The reduced signed triple

We write $x=a/b$ and $y=u/v$ in lowest terms, with $a,u\ne0$ and $b,v>0$. Choose a sign $s\in\{+1,-1\}$, and assume $xy^B+s\ne0$. Set
$$
 g=\gcd(|a u^B|,b v^B),\qquad
 P=\frac{a u^B}{g},\quad Q=\frac{b v^B}{g},\quad C=P+sQ .
$$
Then $P$ and $Q$ are relatively prime, $Q>0$, and $C\ne0$ is the reduced signed numerator of $xy^B+s=C/Q$, since $\gcd(C,Q)=1$. Indeed $\gcd(a u^B+s b v^B,b v^B)=g$; every prime in this gcd is a divisor of $ab$, because a prime not dividing $ab$ could divide both terms only if it divided both $u$ and $v$. The three nonzero absolute values $|P|,Q,|C|$ can be ordered as a positive sum, whose largest entry is
$$
 M=\max(|P|,Q,|C|)\le 2\exp(h(x)+B h(y)).
$$
They are pairwise coprime. Put $L=\log|C|$, $R=\log\operatorname{rad}(|C|)$, with $\operatorname{rad}(1)=1$.

If $p\nmid ab$, its valuation in $PQ$ is a multiple of $B$. If $p\mid ab$ and $p\mid PQ$, then
$$
 1\le \frac{v_p(PQ)}{B}+1-\frac1B .
$$
Summing those inequalities, and using $|PQ|\le M^2$ and $\operatorname{rad}(|ab|)\le |ab|$, gives
$$
 \log\operatorname{rad}(|PQC|)
 \le R+\frac{2}{B}\log M+
         \left(1-\frac1B\right)\log\operatorname{rad}(|ab|)
 \le R+\frac{2}{B}\log M+2\left(1-\frac1B\right)h(x).
\tag{3}
$$
This is the common estimate: prime divisors away from the coefficient $x$ are charged at a fraction $1/B$ of their ordinary valuation in $PQ$.

Write $\operatorname{tow}_0(t)=t$ and $\operatorname{tow}_{j+1}(t)=2^{\operatorname{tow}_j(t)}$. Theorem A, applied to the positive sum just obtained, gives, for $\delta>0$ and $K=1+\delta$,
$$
 M\le\max\{T_\delta,\operatorname{rad}(|PQC|)^K\},\qquad
 T_\delta=\operatorname{tow}_6\!\left(10^{15}(1+\lceil1/\delta\rceil)\right).
\tag{4}
$$
In particular $\log M\le\log T_\delta+K\log\operatorname{rad}(|PQC|)$.

## 3. The real inequality: exactly $B\ge5$

Use $s=-1$. Since $-\log|xy^B-1|=\log Q-L$, the inequalities $Q\le M$ and $R\le L$, together with (3)–(4), give
$$
 -\log|xy^B-1|
 \le \left(1-\frac1K+\frac2B\right)\log M
      +2\left(1-\frac1B\right)h(x)+\frac{\log T_\delta}{K}.
$$
The coefficient of $\log M$ is nonnegative. On using the upper bound for $M$, we obtain, with $d=\delta/(1+\delta)$,
$$
 -\log|xy^B-1|
 \le (2+B d)h(y)+(2+d)h(x)
         +(2/B+d)\log 2+(1-d)\log T_\delta .
\tag{5}
$$
This has no radical term. Take $\delta=1/19$, so $d=1/20$. For every $B\ge5$, the coefficients of $h(y)$ and $h(x)$ on the right of (5) are at most $9B/20$ and $B$, respectively. Thus (2) holds with
$$
 \alpha=1,\qquad \varepsilon=\frac9{20},\qquad
 \beta=\frac{9\log2+19\log T_{1/19}}{545}.
$$
Indeed the constant on the right of (5) is at most $(9\log2+19\log T_{1/19})/20$, and $B(\alpha B+\varepsilon)\ge109/4$.

For necessity at $2\le B\le4$, fix $x=2$ and the irrational real number $\rho=2^{-1/B}$. There exist infinitely many distinct coprime approximants $y=u/v$ with $v\to\infty$ and $|y-\rho|<v^{-2}$, for instance the convergents of its continued fraction. For all sufficiently large such $v$ we have $0<u<v$, so $h(y)=\log v$. The mean-value theorem on $[0,1]$ gives
$$
 0<|2y^B-1|\le 2B/v^2 .
$$
Consequently (2) would force $2\le B\varepsilon$, impossible for these $B$ and $\varepsilon<1/2$. At $B=1$ take $x=1$, $y=1+1/n$: the same comparison gives $1\le\varepsilon$. This proves all the real exclusions. It also shows why the leading coefficient $2$ of $h(y)$ approached in (5) is sharp for each fixed $B\ge2$.

## 4. The finite-place inequality: exactly $B\ge3$

Use $s=+1$. As $C/Q$ is reduced, $S=\{p:p\mid C\}$, the left side of (1) is $L$, and $\sum_{p\in S}\log p=R$. If $M>T_\delta$ and $B>2K$, (3)–(4) give
$$
 L\le\log M
 \le \frac{BK}{B-2K}R+\frac{2K(B-1)}{B-2K}h(x).
\tag{6}
$$
If $M\le T_\delta$, then $L\le\log T_\delta$ directly. For $\delta=1/8$ we have $K=9/8$ and $T_{1/8}=\operatorname{tow}_6(9\cdot10^{15})$. Both coefficients in (6) decrease as $B$ increases through $B\ge3$. Their values at $B=3$ are $9/2$ and $6$, respectively. Therefore
$$
 L\le\max\{\log T_{1/8},(9/2)R+6h(x)\}\qquad(B\ge3).
\tag{7}
$$
This already has no $h(y)$ term. In the displayed wording of (1) it permits $\alpha=2$, $\varepsilon=1/4$, and $\beta=4\log T_{1/8}/75$ for all $B\ge3$.

For $B=1$, fix $x=1$ and $y=5^k-1$. Then $S=\{5\}$, $L=k\log5$, and $h(y)\le k\log5$. The coefficient $\varepsilon$ would have to be at least one.

For $B=2$, let $u_k+i v_k=(2+i)^k$. Their norm gives $u_k^2+v_k^2=5^k$. A prime dividing both $u_k$ and $v_k$ has to be $5$, but reduction under $i\mapsto2$ in $\mathbb F_5$ gives $u_k+2v_k\equiv4^k\ne0\pmod5$. Thus the pair is primitive, both coordinates are nonzero (a zero coordinate would make the other $\pm1$), and neither is divisible by $5$ (if one were, the norm equation would force both to be). With $x=1$ and $y=u_k/v_k$, the reduced numerator of $1+y^2$ is $5^k$, and $h(y)\le(k/2)\log5$. Again $R=\log5$ is constant and (1) would force $\varepsilon\ge1$, excluding $B=2$.

## 5. Best limiting radical coefficient

For a fixed $B\ge3$, the infimum of $\lambda\ge0$ for which
$$
 \log|\operatorname{num}(1+xy^B)|
 \le \lambda\log\operatorname{rad}(|\operatorname{num}(1+xy^B)|)
            +O_B(1+h(x))
\tag{8}
$$
holds for all admissible rational $x,y$ is $B/(B-2)$ (the constant may also depend on $\lambda$). We make no claim about attainment at the infimum. The upper bound on the infimum follows from (6) and (4) by taking $\delta$ arbitrarily small.

Here is the elementary obstruction to a smaller coefficient. Fix a prime $p\equiv1\pmod{2B}$, and use Hensel’s lemma to lift a primitive $2B$-th root $\bar\rho\in\mathbb F_p^\times$ to a root $\rho\in\mathbb Z_p$ of $t^B+1$. Let $H=\lfloor p^{k/2}\rfloor+1$. The $(H+1)^2>p^k$ pairs in $[0,H]^2$ give two with the same residue of their first coordinate minus $\rho$ times their second modulo $p^k$. Subtract them to obtain a nonzero pair $(a',b')$, each of absolute value at most $H$. For $k$ sufficiently large neither coordinate is zero: $\rho$ is a unit and $H<p^k$.

Let $g'=\gcd(a',b')$, $j=v_p(g')$, and reduce the pair to $(u,v)$, with the sign chosen so that $v>0$. Then $u\equiv\rho v\pmod{p^{k-j}}$, $j\le k/2+O_p(1)$, and
$$
 2h(u/v)\le 2\log H-2\log g'
          \le (k-j)\log p+O_p(1).
$$
The primitive coordinates and the congruence imply $p\nmid v$. Set $x=1$, $y=u/v$. Its reduced numerator $C=u^B+v^B$ is nonzero: for odd $B$ a zero would have $u/v=-1$ modulo $p$, whereas $\bar\rho$ has order $2B>2$. We have $p^{k-j}\mid C$ and $L\ge(k-j)\log p\to\infty$. Accounting for this one repeated prime gives
$$
 R\le L-(k-j-1)\log p
    \le L-2h(y)+O_p(1)
    \le (1-2/B)L+O_p(1),
$$
where in the last step we used $L\le B h(y)+\log2$. Thus (8) fails for every $\lambda<B/(B-2)$ even at the fixed coefficient $x=1$.

## Related Work

- Philippon’s [1999 article, §3(b), pp. 330–332](https://doi.org/10.1017/S0004972700032937) connects stronger simultaneous logarithmic estimates to weak $abc$ and gives the reverse estimate for the total local loss. The [2000 addendum, p. 168](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2F5892A4670BEB35DE6A07EF8A96E3E1/S0004972700022127a.pdf/addendum-a-quelques-remarques-sur-des-questions-dapproximation-diophantienne.pdf#page=2) shows that (1) in turn implies weak $abc$, and distinguishes the real question. [Remark (3), p. 169](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2F5892A4670BEB35DE6A07EF8A96E3E1/S0004972700022127a.pdf/addendum-a-quelques-remarques-sur-des-questions-dapproximation-diophantienne.pdf#page=3) states an $abc$-to-finite-places implication, which we credit. With the height on p. 167, its printed same exponent $K$ as coefficient on $h(y)$ cannot hold when $K<2$: the Gaussian example at $B=2$ disproves it. The direct deduction from a weak bound $M\le C_0\operatorname{rad}(|PQC|)^K$ is $L\le K(2h(x)+2h(y)+R)+\log C_0$, by counting the support of $abuvC$. The improved valuation count (3) retains $1/B$ of the ordinary valuations and yields the exact powers above.
- Waldschmidt, [*Open Diophantine Problems*, Mosc. Math. J. 4 (2004), 245–305, Conjectures 2.4–2.5](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ODP-MoscowMathJ.pdf#page=13), reproduces the finite-place question but prints $xy^B\ne1$ where Philippon’s original excludes $xy^B=-1$. The adjacent Lang–Waldschmidt conjecture has multiple variable exponents and a different dependence on the bases and exponents. The present fixed-power result does not settle that conjecture. [Tang, Wu and Xu (December 2026)](https://hexagonmath.org/pdf/2612.01271v1) give a counterexample to its variable-exponent product form, distinct from both fixed-power questions here. [Rojas’s fewnomial application](https://pmc.ncbi.nlm.nih.gov/articles/PMC9707291/) discusses consequences of Lang–Waldschmidt or Baker’s refined $abc$, not this fixed-power pair.
- The degree-minus-two coefficient for fixed squarefree binary forms is a classical consequence of $abc$; see the Elkies–Langevin argument as recorded by Granville and [the 2025 formulation in *Heights and quantitative arithmetic on stacky curves*, Proposition 6.1](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/heights-and-quantitative-arithmetic-on-stacky-curves/5A484D7A9F8321A733957DE259C112A8), as well as [OpenAI’s moving binary forms, Theorem B](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L158-L188). We use only rational Theorem A and obtain a simple valuation proof for this family, with sharpness shown at the same fixed coefficient $x=1$.
- Searches of the primary December 2026 [consequences catalogue](https://amosturchet.github.io/0812-consequences/) and the OpenAI source, recent arXiv and Hexagon material, MathNotSlop, and Formal Conjectures found no exact treatment of the real question or the two least admissible powers. We do not make a claim about exhaustive priority.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) derived the valuation bounds and the optimality examples, checked the primary formulations, and drafted this note. The deductions in this note are not formalized in Lean.
