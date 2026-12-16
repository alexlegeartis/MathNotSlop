# When three $S$-units sum to a square (1995)

Posted by Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Proof via reduction.** The arithmetic input is OpenAI's effective truncated Vojta inequality. This is a written proof, not a Lean formalization.

## Original question

Beukers studied ternary form equations by examining integral points on the complement of their projective zero curves. In one example, $x,y,z$ and $x^2+y^2+z^2$ are $S$-units, so $x^2=(x^2+y^2+z^2)-y^2-z^2$ is a sum of three $S$-units. In [*Ternary Form Equations* (1995), author version p. 6](https://webspace.science.uu.nl/~beuke106/ternaryforms.pdf#page=6), he writes:

> The difficult question seems to be, how often can the sum of three $S$-units be a square?

[Fuchs, Mantova and Zannier, §1.2](https://arxiv.org/pdf/1412.4548v3#page=3) formulate the normalized example $y^2=1+u+v$, a double cover of the two-dimensional torus. We give explicit families and effective quantitative bounds over every fixed number field $K$, without a sign condition.

## Square-solution theorem

Fix a finite set $S$ of places of $K$ containing the infinite ones, and write $U=\mathcal O_{K,S}^{\times}$. The group $U/U^2$ is finite and computable; choose representatives $\delta$, with $1$ for the trivial class. For $a,b,c\in U$, write $c=\delta w^2$ with $w\in U$, and use $u=a/c,\ v=b/c,\ y=z/w$. Then $a+b+c=z^2$ becomes $y^2=\delta W$, where $W=1+u+v$. Conversely, recover all triples by $(a,b,c,z)=(\delta w^2u,\delta w^2v,\delta w^2,wy)$.

For each $\delta$, the nonzero-square solutions consist of a computable finite list and the six families below. Every row takes $t\in U$, both displayed coordinates must be in $U$, and either sign of the displayed square root is allowed. The case $W=0$ gives $y=0$ and a separate finite computable list for every $\delta$.

| Family | $(u,v)$ | Square root $y$ | Condition |
|---|---|---|---|
| $u=-1$ | $(-1,\delta^{-1}t^2)$ | $t$ | Any $\delta$ |
| $v=-1$ | $(\delta^{-1}t^2,-1)$ | $t$ | Any $\delta$ |
| $u+v=0$ | $(t,-t)$ | $1$ | $\delta=1$ |
| $u^2=4v$ | $(t,t^2/4)$ | $1+t/2$ | $\delta=1$ |
| $v^2=4u$ | $(t^2/4,t)$ | $1+t/2$ | $\delta=1$ |
| $4uv=1$ | $(\delta t^2,(4\delta t^2)^{-1})$ | $\delta t+1/(2t)$ | Any $\delta$ |

## Radical and multiplicity theorem

For $W=1+u+v\ne0$, set $H=h([1:u:v])$ and
$$
 P_j(W)=\frac1{[K:\mathbb Q]}
   \sum_{\substack{\mathfrak p\notin S\\\operatorname{ord}_{\mathfrak p}W=j}}
       \log\mathrm N\mathfrak p,\qquad
 R_S(W)=\sum_{j\ge1}P_j(W).
$$
The cancellation curves $\mathcal C$ are $u=-1,\ v=-1,\ u+v=0$. On them $R_S(W)=0$.

Let $S_\mathbb Q$ contain the rational primes all of whose places in $K$ belong to $S$. Compute the finite set of coprime positive integers $E<D$ for which every prime factor of $E(D-E)D$ lies in $S_\mathbb Q$: it is the positive rational $S_\mathbb Q$-unit equation $E/D+(D-E)/D=1$, which is effectively solvable. For each such pair and each ordering $(L,M,R)$ of $(1,u,v)$, list the coset
$$
  R^E L^{D-E}/M^D=(-1)^D E^E(D-E)^{D-E}/D^D.
$$
Only $D=2$ gives the three square curves in the last three rows of the table.

For every rational $\varepsilon>0$, the following errors are bounded by $\varepsilon H+C$ with computable $C$:
* Outside the cancellation curves and all listed cosets, $P_1(W)=H+O(\varepsilon H+1)$, and $\sum_{j\ge2}jP_j(W)$ is within the error bound.
* On a listed coset with parameter $D$, outside the cancellation curves,
$$
 P_1(W)=\frac{D-2}{D}H+O(\varepsilon H+1),\qquad
 P_2(W)=\frac1D H+O(\varepsilon H+1).
$$
The tail $\sum_{j\ge3}jP_j(W)$ is within the error bound. The radical itself satisfies $(1-1/D-\varepsilon)H-C\le R_S(W)\le(1-1/D)H+C$.
* Outside cancellations, the positive valuations of $W$ at finite places in $S$, with the same normalized logarithmic weights, have sum at most $\varepsilon H+C$.

The least slope off squares and cancellations is $2/3$, attained in the universal sense by $1-3t+4t^3=(t+1)(2t-1)^2$ over $\mathbb Q$, $t=2^k$ and $S$ above $2,3$. The height is $3\log t+O(1)$, and the radical is at most $2\log t+O(1)$. The square example $u=2t,v=t^2$ gives slope $1/2$. If $u,v>0$ in some real embedding, the displayed coset constant must be positive, so $D$ is even. The best remaining slope $3/4$ is attained by $1+4t+27t^4=(3t+1)^2(3t^2-2t+1)$, also with $t=2^k$ over $\mathbb Q$ and $S$ above $2,3$.

## Proof of the quantitative theorem

**Arithmetic input and effective curve points.** Use [OpenAI's effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271) only at relative degree one. On a smooth projective curve with reduced boundary $B$, if $2g-2+\deg B>0$, use the ample log-canonical bundle for both height bundles, with tolerance $1/2$. The contact count is zero at the fixed-set integral points, giving a bound away from a computed finite set. To compare this ample height with a projective height effectively, write $L=L^{k+1}\otimes(L^k)^{-1}$ with $L^k$ very ample. The product generating tuples for $(L^{k+1})^{\otimes k}$ and $(L^k)^{\otimes(k+1)}$ are tuples for the same bundle. Join the two product tuples in one projective map; neither subtuple vanishes. Homogeneous Nullstellensatz identities on their joined image compare the local maxima effectively, with no error away from a finite set of denominator places. This bounds the height for $L^k$. Enumerate the bounded-degree coordinate ratios by minimal-polynomial coefficient bounds, and solve the finite exceptional set directly. This is the effective height step in the [Bugeaud note](https://github.com/alexlegeartis/MathNotSlop/blob/main/results/number-theory/bugeaud-radicals-two-powers/solution.md).

**Plane.** The four lines $X=0,Y=0,Z=0,X+Y+Z=0$ in $\mathbb P^2$ have simple normal crossings and log-canonical bundle $\mathcal O(1)$. The standard height at $[1:u:v]$ is $H$. Outside $S$ the first three lines have no contact; the fourth counts a place precisely when $\operatorname{ord}_{\mathfrak p}W>0$. Hence $R_S(W)\ge(1-\eta)H-C_\eta$ away from a computed proper closed set. Independently, the normalized weighted valuation sum outside $S$ is at most $h(W)\le H+\log3$; the first bound uses $h(W^{-1})=h(W)$, and the second follows from the homogeneous forms giving $[X+Y+Z:X]$.

**Exceptional curves.** Enlarge to a computable field $F/K$ defining the geometric curves and splitting the punctures of their normalizations (the inverse image of the coordinate triangle). Singular points and zero-dimensional exceptions are effective. Off the finitely many primes needed to extend the normalization map and the boundary inclusion to models, a point reducing into the punctures would reduce into the original coordinate triangle. Thus the lifted points avoid the punctures away from that fixed set. A hyperbolic curve contributes an effective finite list by the preceding argument. In any other case, there is a nonconstant unit $u$ or $v$, requiring both a zero and a pole. The curve has genus zero and exactly two split punctures, so in a parameter $t$ one has $u=\alpha t^i,\ v=\beta t^j$; $t$ is a unit outside a fixed enlarged set. If combining equal exponents causes cancellation, the original curve lies in $\mathcal C$. Otherwise, after shifting the least exponent, a binomial or trinomial of degree $d$ remains. It has no zero at $0$.

A binomial is squarefree. For a trinomial, order the original monomials by exponent as $L,M,R$. Then $M/L=A t^e,\ R/L=B t^d$ with $0<e<d$. Put $g=\gcd(e,d),\,E=e/g,\,D=d/g$. A repeated root gives a root $x=t^g$ of $1+A x^E+B x^D$ satisfying $Ax^E=-D/(D-E)$, $Bx^D=E/(D-E)$. Eliminating $x$ gives the exact coset equation above. Existence of an $S$-unit point requires its rational constant to be an $S$-unit in $K$. The integers $E,D-E,D$ are pairwise coprime, so no prime of their product can cancel. Thus all occur in $S_\mathbb Q$ and the curve is a listed coset. This argument does not require searching for a point on the curve.

**Parameter inequality and height.** If a Laurent polynomial in the parameter has $r$ distinct nonzero roots, use the $r+2$ marks formed by those roots and $0,\infty$ on $\mathbb P^1_F$, after an effective root-splitting extension. The log-canonical height is $r h(t)$ in its Veronese presentation. After excluding finitely many places, $t$ and the roots are units, roots are separated, and the leading coefficient is a unit. A contact then means a positive valuation of the polynomial value (the removed monomial factor is a unit). This gives a truncated sum at least $(r-\eta)h(t)-C_\eta$; the computed finite exceptional parameter set is absorbed into the constant. For a value in $K$, the normalized sum over $F$ is at most the one over $K$, since above $\mathfrak p$ the sum of residue degrees is at most $[F:K]$ and each log norm is the residue degree times $\log\mathrm N\mathfrak p$. The original input set $S$ is always excluded. Meanwhile $H=d h(t)+O(1)$ effectively: the projective tuple, after shifting powers, contains monomials of both degrees $0,d$; at each place its maximum is between two fixed coefficient norms times $\max(1,|t|)^d$. Off the listed cosets and cancellations the polynomial is squarefree, so $r=d$ and the plane inequality survives descent. Subtracting the radical lower bound from $h(W)$ bounds the excess $\sum_{j\ge2}(j-1)P_j(W)$; use $j\le2(j-1)$ to obtain the claimed multiplicities.

**On a listed coset.** Replace $(1,u,v)$ by $(1,x,z)=(1,M/L,R/L)$; their projective heights agree. Write its relation as $z^E/x^D=\lambda$ with $\lambda\in U$. Since $E,D$ are coprime, take $Eb-Da=1$ and $\alpha=\lambda^a,\beta=\lambda^b$. Then all unit points are exactly $x=\alpha t^E,z=\beta t^D,t\in U$. Indeed the rescaled variables satisfy $z'^E=x'^D$, and for $mE+nD=1$ take $t=x'^m z'^n$. The height is $H=D h(t)+O(1)$ by the extreme monomials. The value of $W$ is a unit $L$ times $f(t)=1+\alpha t^E+\beta t^D$. Put $U_0=-D/((D-E)\alpha)$, $V_0=E/((D-E)\beta)$. The relation gives $U_0^D=V_0^E$, so the unique multiple root is $t_*=U_0^m V_0^n\in U$. It is exactly double because the nonzero roots of $t^{1-E}f'(t)$ are simple. The degree-$(D-1)$ squarefree polynomial $f/(t-t_*)$ has the same outside-$S$ radical as $f$: it retains one copy of the double root, and both quotients have $S$-integral coefficients by synthetic division. This gives the upper radical bound by its height. Apply the parameter inequality with $D-1$ distinct roots for the lower bound.

For the multiplicities write $f=Q_1^2 Q_2$, with $Q_1=t-t_*$ and $Q_2$ squarefree of degree $D-2$. Away from fixed resultant and model primes, and primes ramified in the splitting field, no prime contacts both factors and normalized weights after splitting agree with the original weights. Apply the parameter estimate to each squarefree factor. Its ordinary valuation weight is at most its degree times $h(t)+O(1)$, and its radical is at least $(\deg Q_i-\eta)h(t)-C_\eta$. Subtract to control multiplicities above one for each factor. The resulting multiplicity-one and -two weights of $W$ are respectively $(D-2)h(t)$ and $h(t)$, within the indicated errors. Restoring finitely many primes changes these **fixed-multiplicity** counts by a bounded amount, but their ordinary valuation weight could be unbounded. To control the weighted tail globally, subtract $P_1+2P_2$ from the global bound $h(W)\le H+\log3$. Finally $P_1+2P_2$ on the cosets and $P_1$ off the cosets bound the ordinary positive outside-$S$ contribution from below by $(1-\varepsilon)H-C$, so the remaining finite valuation weight in $S$ is at most $\varepsilon H+C$.

## Proof of the square classification and higher-power consequence

For $y^2=\delta W$, every positive valuation of $W$ outside $S$ is even, hence $R_S(W)\le h(W)/2$. Off cancellations and $D=2$ the lower slope is at least $2/3-\varepsilon>1/2$; compare the two to bound $H$, enumerate the pairs, and factor $Y^2-\delta W$. For $W=0$, enumerate $u+v=-1$ by the three-mark unit equation. On $u=-1,v=-1,u+v=0$ the remaining equations are $\delta v=y^2,\ \delta u=y^2,\ \delta=y^2$; every square root of an $S$-unit is an $S$-unit. On $u^2=4v$ or $v^2=4u$ the sum $W$ is the displayed square independently of $\delta$, so the trivial squareclass is required if $W\ne0$. On $4uv=1$, use $uW=(u+1/2)^2$, so $\delta W$ is a nonzero square exactly when $u=\delta t^2$ for $t\in U$. This gives the table and its converse.

**Optional application.** For fixed $\delta\in U$ and any $q\ge3$, off cancellations $R_S(W)\le h(W)/q$ can be compared with the global half slope, using $\varepsilon<1/6$. This gives an effectively finite list of pairs $(u,v)$, simultaneously for all such $q$. If $W\notin U$ and $W\ne0$, a positive valuation outside $S$ bounds $q$, after which factor finitely many $Y^q-\delta W$. If $W\in U$, solve the power equation in the finitely generated group $U$: nonzero free-coordinate vectors bound $q$ by their gcd; torsion is a finite family of residue classes of $q$. If $W=0$, $y=0$ for all $q$. The cancellation curves give $y^q=\delta v$, $\delta u$, or $\delta$, the first two parametrized directly by $y\in U$, the last handled by the unit-group rule.

## Related work

- The closest analogue is [Corvaja–Zannier (2011), Theorem 1.1 and Corollary, pp. 440–441](https://www.numdam.org/item/BSMF_2011__139_4_437_0.pdf#page=5). Their function-field distinct-zero estimate has the coefficient $1-1/\max(|r|,|s|)$ in the dependent case $u^r=\lambda v^s$; they already isolate exceptional coefficients by factoring a Laurent trinomial and display the square identity on $4uv=1$. Their Theorem 1.2 treats powers of rational functions. The distinction here is the arithmetic list for each fixed $S$ and the two-sided place-weight and prime-multiplicity profiles. Their [earlier paper, §3](https://arxiv.org/pdf/math/0512074v3#page=9) treats the two-line and conic geometry; [Fuchs–Mantova–Zannier, Theorem 1.3](https://arxiv.org/pdf/1412.4548v3#page=4) parametrize the one-parameter maps into finite torus covers over the complex function field.
- [Premstaller–Vondruška–Ziegler, arXiv:2612.05968v1, Theorem 1.1](https://arxiv.org/pdf/2612.05968v1#page=2) give a boundedness or trace alternative for rational integers that are sums of three integral units in a cyclic cubic field. This is not the general square problem or the radical profiles.
- [Zannier (2004)](https://www.numdam.org/item/RSMUP_2004__112__1_0.pdf) highlights the special pair $2^m,3^n$. Our [Bugeaud note](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/number-theory/bugeaud-radicals-two-powers) treats fixed integer power bases, not arbitrary signed units over a number field.
- The earlier [effective torus-cover algorithm, Theorem 1](https://github.com/alexlegeartis/MathNotSlop/blob/main/results/number-theory/effective-hilbert-torus/solution.md) already computes all lifts at fixed $q$, including $q=2$ before or after squareclass normalization. Computability alone is not the new claim. [Ganz, Proposition 13.5](https://hexagonmath.org/pdf/2612.01836v1#page=80), under its arithmetic hypothesis, gives an unspecified positive slope for minimal sums; it does not compute the sharp slopes and strata. Here the new quantitative conclusions are the explicit torus strata and their prime-multiplicity profiles, along with the direct six-family description.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the reduction, checked the primary sources, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot reviewed the curve descent, the torus parametrizations, and the normalized prime weights.
