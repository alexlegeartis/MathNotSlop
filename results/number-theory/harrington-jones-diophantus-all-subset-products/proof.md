::: slopquestion
For each integer $k\ge2$, does every sufficiently large prime admit a $k$-element set with property D: its members and one plus every nonempty subset product are nonzero squares modulo that prime?
:::

::: theorem
**Theorem 1**. *For fixed $k\ge1$, the number of $k$-element D-sets in $\mathbb F_p$ is $$\frac{p^k}{k!2^{k+2^k-1}}+O_k(p^{k-1/2}).$$ For $d=k(k+1)/2$ and $C=2+d(d+1)+k(k-1)$, every prime $p>(2^{d+2}C)^2$ admits a D-set of the form $\{x,x^2,\ldots,x^k\}$.*
:::

# Asymptotic count

Write $\chi$ for the quadratic character ($\chi(0)=0$). We use the classical Weil bound for the character sum of a polynomial not proportional to a square over the algebraic closure, in the form $(\deg f-1)\sqrt p$ [@weil]. For distinct nonzero $c_1,\ldots,c_t$ the polynomials $X,1+c_jX$ have distinct roots, so every nonempty product of them is squarefree. Expand $$2^{-(t+1)}\sum_x(1+\chi(x))\prod_j(1+\chi(1+c_jx)).$$ The empty term is $p/2^{t+1}$ and all others have total error $O_t(\sqrt p)$. Removing roots of the polynomials costs $O(t+1)$, so this counts simultaneous nonzero squares. Let $T_j$ count ordered distinct $j$-tuples with property D. Among $(j-1)$-tuples of nonzero elements, a collision of two unequal subset products implies a nontrivial relation $\prod_i a_i^{e_i}=1$, with $e_i\in\{-1,0,1\}$ and some nonzero exponent. Fixing all other variables determines that variable uniquely, giving only $O_j(p^{j-2})$ bad tuples (none for $j=1$). For every good tuple, appending $x$ requires that $x$ and $1+cx$ be nonzero squares for its $2^{j-1}$ distinct subset products $c$, including one for the empty subset. Excluding previous entries, the number of extensions is $p/2^{2^{j-1}+1}+O_j(\sqrt p)$. Bad tuples give an error $O_j(p^{j-1})$. Thus $$T_j=T_{j-1}\frac p{2^{2^{j-1}+1}}+O_j(p^{j-1/2}).$$ Induction from $T_0=1$, then division by $k!$, gives the formula.

# A smaller explicit threshold

Prescribe that $x$ and $1+x^j$ for $1\le j\le d$ are nonzero squares. Assume $p>2d$. Every nonempty product of selected polynomials $X,1+X,\ldots,1+X^d$ is nonsquare over the algebraic closure. If a positive exponent occurs, choose the largest $j$. A primitive $2j$-th root of unity is a simple root of $1+X^j$ but not of any smaller $1+X^i$, and is nonzero. If only $X$ occurs, use its simple root zero. Set $B=1+d(d+1)/2$, the total degree. Expanding the quadratic-character product as before, and excluding at most $B$ zeros, gives at least $p/2^{d+1}-B\sqrt p-B$ choices. To make the powers pairwise distinct, additionally exclude roots of $X^r-1$ for $1\le r\le k-1$, at most $k(k-1)/2$ more. Thus the required number is positive when $p>(2^{d+2}C)^2$ as stated. Every nonempty subset of the powers has product $x^s$ for some $1\le s\le d$, and every power is itself a square. This bound is $\exp(O(k^2))$. For each fixed $\epsilon>0$, $k=\lfloor(1-\epsilon)\sqrt{\log_2p}\rfloor$ meets the threshold for all sufficiently large primes, because its base-two logarithm is $k(k+1)+O(\log k)$. The maximal size is therefore at least $(1-o(1))\sqrt{\log_2p}$. No upper or least-prime assertion is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the sequential character count and primitive-root argument for the structured power family. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source all-subset condition, exceptional collision count, nonsquare products, threshold and asymptotic size.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
