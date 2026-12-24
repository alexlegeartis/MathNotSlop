# Statement

Hammer's final paragraph [@hammer p. 525] raises the conjecture. His Theorem II already proves that one equality chord forces a pyramid, and he notes the three-dimensional case; we make the apex explicit and give the all-dimensional reduction.

A full chord $[a,b]$ through the volume centroid $g$ is called extreme if its longer segment has length $n/(n+1)$ times its full length.

::: theorem
**Theorem 1**. *Every extreme chord corresponds to exactly one pyramid apex $b$, with $K=\operatorname{conv}(b,F)$ for a convex $(n-1)$-body $F$ in a hyperplane. Conversely each pyramid apex gives one extreme chord. If $K$ has $r$ distinct such chords, $1\le r\le n-1$, then $K$ is an iterated pyramid with those $r$ apices over an $(n-r)$-dimensional face. Thus $n-1$ extreme chords force a simplex; nonsimplices have at most $n-2$, attained by iterated pyramids over a quadrilateral. A simplex has exactly $n+1$ extreme chords.*
:::

# Apex of an extreme chord

Choose a supporting hyperplane through the shorter endpoint $a$ and an affine height function $l$ vanishing there, nonnegative on $K$ and with $l(b)=1$ for the longer endpoint. The centroid is $g=(na+b)/(n+1)$, so $l(g)=1/(n+1)$. Write $f(t)$ for the $(n-1)$-dimensional volume of the section at level $l=t$. For $0<t_1<t_2<1$, homothety of ratio $(1-t_2)/(1-t_1)$ about $b$ maps the first section into the second. Consequently $u(t)=f(t)/(1-t)^{n-1}$ is nondecreasing. The weight $(1-t)^{n-1}dt$ on $[0,1]$ has mean height $1/(n+1)$, so the covariance inequality for nondecreasing functions shows the mean height weighted by $f(t)$ is at least $1/(n+1)$, with equality only when $u$ is constant almost everywhere. For completeness, the covariance equals half the double integral of $(t-s)(u(t)-u(s))$ with respect to the normalized weight, and vanishes only when $u$ is essentially constant.

Any part of $K$ at height above one would strictly increase this mean (a greater maximum height entails positive such volume by full-dimensional convexity). Since $l(g)=1/(n+1)$, there is no such part and equality holds. Monotonicity makes $u$ constant on $(0,1)$. The homothetic inclusions then have equal section volumes and are equalities of full-dimensional compact convex sections. Closure over inner heights recovers both endpoint sections and all of $K$ by taking convex combinations with an interior point. Thus $K=\operatorname{conv}(b,K_0)$ with full-dimensional base $K_0$ in dimension $n-1$, identifying the apex precisely.

Conversely a pyramid with apex $b$ and base $F$ has centroid $g=(n c_F+b)/(n+1)$, where $c_F$ is the centroid of the base, by integrating the homothetic sections. The chord $[c_F,b]$ is extreme and full since its endpoints lie in opposite supporting heights. For $n>1$ the long endpoint is unique and determines the whole chord through $g$.

# Multiple apices

Let $b_1,\ldots,b_r$ be distinct pyramid apices and $F_i$ their bases. All extreme points other than $b_i$ lie in $F_i$. For every $i$ select an affine $l_i$ vanishing on $F_i$, nonnegative on $K$, and with $l_i(b_i)=1$. Then $l_i(b_j)=\delta_{ij}$ and all extreme points other than the chosen apices belong to $F=\bigcap_i F_i$. The finite-dimensional extreme-point theorem implies $K=\operatorname{conv}(F\cup\{b_1,\ldots,b_r\})$. For $r\le n$ the face $F$ is nonempty since otherwise $K$ would have at most $n$ vertices. For any $p\in F$, evaluating the linear parts of the $l_i$ on $b_j-p$ gives the identity matrix; thus the forms are independent and $\dim F\le n-r$. Full dimension of the join forces the reverse inequality. Each apex lies outside the affine span of the base and previous apices, giving the asserted iterated-pyramid structure.

Take $r=n-1$ to conclude the base is a nondegenerate segment and $K$ a simplex. If there are more apices, select $n-1$ of them to obtain the same conclusion, and the simplex has exactly its $n+1$ vertices as apices. Conversely $n-2$ successive pyramids over a quadrilateral keep all chosen pyramid apices and give a nonsimplex with $n+2$ vertices. For $n=2$ any nonsimplex gives the sharp zero case.

This proves Hammer's last-paragraph conjecture by a short explicit multiple-apex reduction, not a claim that his one-chord theorem or familiar iterated-pyramid structure is new.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the structural reduction and checked the historical statement.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical review checked the chord endpoint identification, section-volume equality, multiple-apex join and sharpness. The reproduced primary paper was inspected; no absolute priority or formal verification is claimed.
