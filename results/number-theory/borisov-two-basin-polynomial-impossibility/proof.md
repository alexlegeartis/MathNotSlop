::: slopquestion
Can one find an integer polynomial self-map whose sufficiently high iterates modulo every prime send all inputs to two distinct fixed points according as the initial first coordinate is zero or nonzero?
:::

Suppose the integer polynomial map $F=(f,f_2,\ldots,f_d)$ has the proposed property for almost all primes $p$, even allowing the distinct fixed points $A_p,B_p$ to depend on $p$. Each basin is forward invariant, so $$f(x,y)=0\quad\Longleftrightarrow\quad x=0
 \qquad ((x,y)\in\mathbb F_p\times\mathbb F_p^{d-1})
 \label{eq:basin}$$ for every prime under consideration. Distinct integer fixed points stay distinct modulo almost all primes.

# Polynomial rigidity

In particular $f(0,y)=0$ identically over the integers: for every fixed integer tuple $y$ its value is divisible by infinitely many primes, and an integer polynomial vanishing at all integer tuples is identically zero by repeated univariate root counting.

We claim that $$f(x,y)=c x^k,\qquad c\in\mathbb Z\setminus\{0\},\quad k\ge1.$$ For a fixed integer tuple $b$, the polynomial $P_b(X)=f(X,b)$ is nonzero (test $x=1$) and has zero constant term. Write $P_b(X)=X^m g(X)$ with $g(0)\ne0$. If $g$ were nonconstant, Schur's classical theorem on prime divisors of polynomial values would give infinitely many primes dividing its nonzero values. Exclude the finitely many exceptional primes and the divisors of $g(0)$; one of the remaining primes $p$ then divides $g(t)$ for an integer $t\not\equiv0\pmod p$. This contradicts basin invariance. Thus every $P_b$ is a single monomial.

Write $f(x,y)=\sum_j a_j(y)x^j$. For any two different indices $i,j$, the product $a_i(b)a_j(b)$ is zero at all integer tuples $b$. Hence the polynomial $a_i a_j$ is zero. Since $\mathbb Z[y]$ is an integral domain, at most one coefficient polynomial is nonzero. We obtain $f(x,y)=a(y)x^k$ for $k\ge1$.

Every integer value $a(b)$ is nonzero and has prime divisors only among the finite exceptional primes. If $a$ were nonconstant, specializing all but a variable of positive degree to suitable integer constants would produce a nonconstant univariate polynomial. Schur's theorem again contradicts the finite set of possible prime divisors. Thus $a=c$ is a nonzero constant.

Schur's theorem used here is elementary: if all prime divisors of nonzero values of $g$ belong to a finite set $S$, choose $u$ with $A=g(u)\ne0$ and $M=\prod_{p\in S}p$. The nonconstant integer polynomial $h(t)=g(u+AMt)/A$ is $1$ modulo $M$, so its sufficiently large values have a prime divisor outside $S$, a contradiction.

# The obstruction

Choose a prime $q$ not dividing $k$. Infinitely many primes $p$ satisfy $p\equiv1\pmod q$. Indeed, if these primes formed a finite set, choose an integer $N\ge2$ divisible by all of them and by $q$. Every prime divisor $r$ of $1+N+\cdots+N^{q-1}$ is coprime to $N$ and distinct from $q$. Also $N\not\equiv1\pmod r$ since otherwise $r$ would divide $q$. Because $N^q\equiv1\pmod r$, its multiplicative order is exactly $q$, so $r\equiv1\pmod q$. This contradicts the choice of $N$.

Choose such a prime $p$ outside the exceptional set and not dividing $c$. Let $\zeta\in\mathbb F_p^*$ have order $q$, and compare initial points with first coordinates $1,\zeta$ respectively, with other coordinates zero. Their first coordinates remain nonzero. Under each iteration the ratio of these coordinates is raised to the $k$th power, since their common factor $c$ cancels. Thus after $t$ iterations the ratio is $\zeta^{k^t}$, which can never equal one since $q\nmid k$.

Both initial points must eventually reach $B_p$, contradicting the unequal first coordinates. Question 11 (nilpotency loci) is separate.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the proof and checked the literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original question, Schur rigidity and multiplicative-order obstruction.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
