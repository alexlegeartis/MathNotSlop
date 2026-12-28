# The Borel class of the atomicity family (1998)

## Question and theorem

> **Paraphrase.** What is the Borel class of the family of saturated subcontinua with nondegenerate image? [Charatonik and Charatonik (1998), Question 2.19](https://web.archive.org/web/20200213061619id_/http://downloads.hindawi.com/journals/ijmms/1998/956870.pdf#page=5).

Charatonik and Charatonik, [*Atomicity of mappings* (1998), Question 2.19, p. 733](https://web.archive.org/web/20200213061619id_/http://downloads.hindawi.com/journals/ijmms/1998/956870.pdf), ask for the Borel class of the family
$$\mathcal A(X,f)=\{K\in C(X):f(K)\text{ is nondegenerate},\ K=f^{-1}(f(K))\},$$
where $f:X\to Y$ is a continuous surjection of metric continua and $C(X)$ is the hyperspace of nonempty subcontinua with the Hausdorff metric.

**Theorem.** This family is always $G_\delta$. The bound is sharp even for monotone surjections $[0,1]\to[0,1]$. In fact a single monotone retraction of one compact metric dendrite onto another realizes every $G_\delta$ subset of every metric space as a continuous inverse image of its atomicity family.

## Proof of the upper bound

The functions $(K,x)\mapsto d_X(x,K)$ and $(K,x)\mapsto d_Y(f(x),f(K))$ are jointly continuous in the Hausdorff topology, using uniform continuity of $f$. For each integer $j\ge1$ put
$$E_j=\{(K,x)\in C(X)\times X:d_X(x,K)\ge1/j,\ f(x)\in f(K)\}.$$
Each set is closed, and its projection $P_j$ onto $C(X)$ is closed since $X$ is compact. Saturation fails exactly when some $x\notin K$ has $f(x)\in f(K)$, which is equivalent to membership in $\bigcup_jP_j$. Therefore the saturation family is $C(X)\setminus\bigcup_jP_j$, a $G_\delta$. The additional nondegeneracy condition is open, being $\operatorname{diam} f(K)>0$. The stated family is their intersection and hence $G_\delta$; this includes the empty family for a singleton range.

## Sharpness

Let $C$ be the middle-thirds Cantor set and $\mu$ its ordinary atomless probability measure with full support. The function $f(x)=\mu([0,x])$ is the continuous nondecreasing Cantor function onto $[0,1]$, hence monotone in the continuum-theoretic sense. Its nonsingleton fibers are exactly the closures of the complementary intervals of $C$: there is no mass in their interiors or at the endpoints, whereas equal function values at $u<v$ imply $(u,v)\cap C=\varnothing$ by full support and atomlessness.

Let $C'=C\cap[2/3,1]$ and $K_b=[0,b]$ for $b\in C'$. This is continuous in $b$, and $f(K_b)=[0,f(b)]$ is nondegenerate since $f(b)\ge1/2$. The full inverse image of $f(K_b)$ is the initial interval ending at the rightmost point in the fiber of $f(b)$. Thus $K_b$ is saturated exactly when $b$ is not the left endpoint of a complementary interval of $C$. If $D$ is the set of such left endpoints belonging to $C'$, then
$$\{b\in C':K_b\in\mathcal A([0,1],f)\}=C'\setminus D.$$
The set $D$ is countable and dense in the perfect compact $C'$ (each relative nonempty neighborhood contains a sufficiently small ternary cylinder). Its complement is comeager with empty interior. If the complement were $F_\sigma$, every closed set in its representation would be nowhere dense, contradicting the Baire theorem. Since inverse images under continuous maps preserve $F_\sigma$, $\mathcal A([0,1],f)$ is not $F_\sigma$.

## Universal example

Let $\ell_i=2^{-i}$ for $i\ge1$. Let $X$ be the bouquet of intervals $[0,\ell_i]$ whose origins are identified at $o$, with the path metric. On the same arm the distance is $|s-t|$, on different arms $s+t$. Let $Y$ be the bouquet of the initial half-arms. Both spaces are compact (a sequence either has a subsequence in a fixed arm or converges along increasingly short arms), connected, locally arcwise connected and uniquely arcwise connected. Thus they are dendrites.

The map $f(i,s)=(i,\min(s,\ell_i/2))$, $f(o)=o$, is a $1$-Lipschitz monotone retraction; its only nonsingleton fibers are the terminal halves of the arms. For $t\in[0,1]^{\mathbb N}$ define $K_t$ as the union of initial arm segments of lengths
$$r_i(t)=\ell_i(2-t_i)/4.$$
This is a compact nondegenerate subcontinuum with $f(K_t)=K_t$. The Hausdorff distance between $K_t$ and $K_{t'}$ is at most $\sup_i|r_i(t)-r_i(t')|$. Since tail arms shrink uniformly, the assignment $t\mapsto K_t$ is continuous in the product topology. It is saturated exactly when $t_i>0$ for every $i$: the coordinate $t_i=0$ includes the midpoint of arm $i$, whose fiber also contains the missing terminal half. Otherwise each included point on that arm has singleton fiber.

Given any metric space $Z$ and $G=\bigcap_iU_i$ with the $U_i$ open, put $t_i(z)=\min(1,d(z,Z\setminus U_i))$ when $U_i\ne Z$, and $t_i(z)=1$ otherwise. Each coordinate is continuous and positive precisely on $U_i$. Thus $\Phi(z)=K_{(t_i(z))_i}$ is continuous and $\Phi^{-1}(\mathcal A(X,f))=G$. This establishes universal $\Pi^0_2$ optimality.

## Related Work and scope

The family $\mathcal B(X,f)$ in the original article adds all subcontinua having degenerate image to $\mathcal A(X,f)$, not merely the saturated ones; it must not be identified with the saturation family. Question 2.19 concerns $\mathcal A(X,f)$, not global atomicity or the separate mapping-composition questions. Macías's [2017 study of $\mathcal T$-closed sets](https://topology.nipissingu.ca/tp/reprints/v50/tp50010.pdf) and [2024 result on $\mathcal K$-closed sets](https://doi.org/10.1016/j.topol.2023.108747) concern different families. The interval example alone establishes the optimal uniform bound, and the universal example is a strengthening rather than a separate historical question.

## AI Usage and independent review

OpenAI Dot developed the proof and assisted with sources and exposition. A separate OpenAI Dot researcher independently reviewed the mathematics, exact question and accessible related literature. The priority assessment is limited to those sources.

