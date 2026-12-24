# Proof

# Statement

On an open real interval $I$ let $d\nu=q(x)dx$, $q>0$ continuous, possibly with infinite total mass. Let $r>0$ be continuous with $\int r\,d\nu=1$ and $\int |x|^m r\,d\nu<\infty$ for an integer $m\ge1$. Feasible ratios $s\ge0$ have the same mass and first $m$ raw moments, with finite absolute $m$th moment. Write $s\preceq r$ if $\int(s-t)_+d\nu\le\int(r-t)_+d\nu$ for all $t\ge0$, the relative-density majorization order used by [@joe]. Joe asks about beta densities relative to uniform, Jeffreys and Haldane references and the inverse-scale conjugate priors, noting that the necessary condition does not imply minimality:

> This however is an open problem (a similar comment holds for cases (a) and (b) in the preceding paragraph). [@joe p. 154]

::: theorem
The ratio $r$ is minimal among feasible ratios if and only if a nonconstant real polynomial $P$ of degree at most $m$ satisfies $$P(x)>P(y)\quad\Longrightarrow\quad r(x)\ge r(y).$$ In this case every feasible $s\preceq r$ equals $r$ almost everywhere.
:::

Joe's Theorem 3.8.1 treats the single-mean case, while Theorem 3.8.2 gives necessary shape conditions for two moments. The two conjugate-prior questions are on p.154; the theorem below provides a full criterion instead of only those shapes.

# Necessity

Set $b(x)=(x,\ldots,x^m)$ and let $V$ consist of $b(y)-b(x)$ for pairs with $r(x)>r(y)$. If zero is not interior to $\operatorname{conv}V$, finite-dimensional separation gives a nonzero $a$ with $a\cdot v\le0$ for every $v\in V$. Then $P=a\cdot b$ has the required order. (If $V$ is empty, choose any nonzero $a$.)

Otherwise finitely many pairs $(x_i,y_i)$ have zero in the interior of the convex hull of their moment directions. For one of these pairs, choose small disjoint compact neighborhoods of $x_i,y_i$ and nonnegative continuous bumps $w_E,w_F$ therein with equal $\nu$-integrals $\tau>0$ and $0\le w=w_E+w_F\le1$. Define $$M=\frac{\int wr\,d\nu}{2\tau},\qquad u=(1-w)r+wM .$$ This preserves mass. Jensen's inequality twice, first pointwise and then for the probability $w\,d\nu/(2\tau)$, gives $u\preceq r$. For the strictly convex test $\phi(z)=z^2/(1+z)$, bounded above by $z$, it gives strictly smaller integral since the two neighborhoods have separated ratio values.

The moment change $\Delta_i=\int b(u_i-r)d\nu$, normalized by $\tau_i(r(x_i)-r(y_i))/2$, tends to $b(y_i)-b(x_i)$ as the neighborhoods shrink. The property of containing zero in the interior persists for a finite set of directions under small perturbation. Thus the actual $\Delta_i$ admit a nonnegative convex combination equal to zero: take the coefficients for normalized vectors, divide by the positive scales and renormalize. The corresponding mixture of the $u_i$ is feasible, is majorized by $r$ by convexity of the hinges, and has strictly smaller $\phi$-integral. Such a strict improvement contradicts minimality.

# Sufficiency

Suppose $P$ orders $r$. For a regular value $a$ in the interior of $P(I)$, all preimages have the same ratio value $t(a)>0$: otherwise varying a higher-ratio preimage slightly to smaller $P$ reverses the order. The regular inverse branch and continuity give continuity of $t$ locally. On $E_a=\{P>a\}$, $r\ge t(a)$, and outside $E_a$, $r\le t(a)$. As $\int r=1$, this upper set has finite $\nu$-measure. Thus for feasible $s\preceq r$, $$H(a)=\int_{E_a}(s-r)d\nu
 \le\int(s-t(a))_+d\nu-\int(r-t(a))_+d\nu\le0.$$ The signed measure $(s-r)\nu$ is finite, and every level of $P$ has zero $\nu$-measure. Hence $H$ is continuous, and $H\le0$ on all of $\mathbb R$ by density of regular values and mass equality outside the range. Furthermore, $$\int_{\mathbb R} H(a)\,da=\int P(s-r)\,d\nu=0.$$ For negative $a$ use the complementary upper-set expression and mass equality; absolute integrability follows from the moment assumption. Thus $H=0$ everywhere. Equality in the first hinge inequality implies $s\ge t(a)$ on $E_a$ and $s\le t(a)$ outside it almost everywhere, for each regular $a$. Taking a countable dense set of regular $a$ and squeezing along a local inverse branch shows $s(x)=r(x)$ for almost every $x$; the finitely many critical levels have zero measure. This proves sufficiency even for improper $q$.

# The conjugate-prior questions

For beta density $f(x)\propto x^{\alpha-1}(1-x)^{\beta-1}$, $\alpha,\beta>0$, set $q_c(x)=[x(1-x)]^{-c}$, $c=0,\tfrac12,1$, covering the uniform, Jeffreys and Haldane references. The ratio has exponents $A=\alpha-1+c$, $B=\beta-1+c$. Under two moments the exact minimality condition is $$\alpha=\beta\qquad\text{or}\qquad AB\le0 .$$ If $AB\le0$ the ratio is monotone, so a linear score works. If $\alpha=\beta$, a quadratic score $\pm x(1-x)$ orders it. Conversely, if $AB>0$ and $A\ne B$, the interior extremum is at $x_0=A/(A+B)\ne1/2$. Each nonextremal equal-ratio pair $x< x_0<y$ must have equal polynomial score (otherwise a slight perturbation contradicts the order). The score cannot be linear; a quadratic would force $x+y$ constant. But this sum tends to $2x_0$ at the extremum and to $1$ at the common endpoint ratio limit. Contradiction. Thus beta $(2,3)$ is nonminimal relative to all three references, and simultaneous minimality holds exactly for symmetric beta laws.

For scale reference $q(\sigma)=1/\sigma$, the two ratios in [@joe p.154] are proportional to $\sigma^{-\alpha}e^{-\beta/\sigma}$ and $\sigma^{-2\alpha}e^{-\lambda/\sigma^2}$, respectively. Both vanish at zero and at infinity. No nonconstant polynomial can order either: positive leading coefficient contradicts vanishing at infinity; negative leading coefficient gives large $x$ whose score is smaller than the score of sufficiently small $y$, contradicting vanishing at zero. They are therefore never minimal when the stipulated moments exist, in fact for every finite number of consecutive raw moments. Pareto's already-known one-moment case is not claimed.

# Related Work

The earlier paper by Joe, *Majorization and divergence* (J. Math. Anal. Appl. 148, 287--305, 1990), is the precursor; the 1993 paper explicitly states that its techniques do not settle the two-moment questions. Targeted later literature through December 2026 on constrained majorization did not reveal the same classification.

#### AI Usage.

OpenAI Dot derived the moment-cone necessity, tail sufficiency and full prior classifications.

#### AI Reviewers.

Independent mathematical and source review checked the exact original questions, moment preservation, improper reference and all parameter cases.
