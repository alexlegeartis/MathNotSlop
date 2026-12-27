::: slopquestion
Are NPR subsets of infinite-dimensional real C(K) necessarily convex, and does every NPR subspace have the clopen-block form of the finite-dimensional and finite-codimensional cases?
:::

# Clipped paths and convexity

Work over real scalars with the supremum norm. An NPR is a subset $A$ admitting a nonexpansive selection of the metric projection $P:X\to A$; it is closed because a nearest point must exist at every point of zero distance. The proof uses only the weaker property that for each $x$ some nearest point $y\in A$ obeys $\|y-a\|\le\|x-a\|$ for all $a\in A$.

Assume $X$ is a linear function space closed under coordinatewise clipping along pairs of elements, as is $C(K)$. Given $a,b\in A$, let $T=\|b-a\|$, $\delta=b-a$, and define the continuous path $$x_t=a+\operatorname{clip}(\delta,[-t,t]),\quad 0\le t\le T.$$ We show $x_t\in A$. Otherwise choose $t_0$ with $d(x_{t_0},A)>0$ and $0<\epsilon<d(x_{t_0},A)$. By continuity, there is a first $s>t_0$ at distance $\epsilon$, since $x_T=b\in A$; previous distances exceed $\epsilon$. Choose the indicated nearest $y$ at $x_s$, so $\|y-x_s\|=\epsilon$, $\|y-a\|\le s$. Choose $u\in[t_0,s)$ sufficiently close to $s$ that $s-u\le\epsilon$. At each coordinate:

-   If $|\delta|\le u$, then $x_u=x_s$ there, and $|y-x_u|\le\epsilon$.

-   If $\delta>u$, then $x_u=a+u$, $x_u\le x_s$. Hence $y-x_u\ge-\epsilon$ by proximity and $y-x_u\le s-u\le\epsilon$ by comparison with $a$.

-   If $\delta<-u$, negate the preceding inequalities.

Thus $\|y-x_u\|\le\epsilon$, a contradiction to the distance at $u$. This proves the claimed clipped-path property, without a norm-attaining coordinate.

For ordinary midpoint closure let $t=T/2$ and $c=a+\operatorname{clip}(\delta,[-t,t])$, $d=b+\operatorname{clip}(-\delta,[-t,t])$. Then $c,d\in A$, $c+d=a+b$, and $|c-d|\le t$ coordinatewise (if $|\delta|\le t$, the difference equals $\delta$; otherwise its absolute value is $2t-|\delta|$). Repeatedly replace the pair by its clipped pair, keeping its sum and halving its distance. Both converge to $(a+b)/2\in A$ by closure. Dyadic combinations and closure give the entire segment. This proves convexity for arbitrary real $C(K)$.

# Open quotient spaces

Let $q:K\to L$ be a continuous surjection of compact Hausdorff spaces, and let $E=q^*C(L)$. We claim $E$ is an NPR if and only if $q$ is open.

If $q$ is open, both fiber extrema $M_f(l)=\max_{q(k)=l}f(k)$, $m_f(l)=\min_{q(k)=l}f(k)$ are continuous. For example, $\{M_f\ge a\}$ is closed by compactness, whereas $\{M_f>a\}$ is open by the open-map property. Similarly for the minimum. The fiberwise midrange $$Pf(k)=\tfrac12\big(M_f(q(k))+m_f(q(k))\big)$$ is nonexpansive since both extrema are 1-Lipschitz in the supremum norm. It is an exact nearest point: any constant on a fiber has error at least half the range, and this midpoint attains that simultaneously on all fibers.

Conversely, if $q$ is not open, choose open $U\subset K$ and $l_0\in q(U)\setminus\operatorname{int}q(U)$, with $k_0\in U$ mapping to $l_0$. By normality choose $0\le f\le1$ continuous, supported inside $U$, $f(k_0)=1$. If a nonexpansive proximal selection existed, write $Pf=h\circ q$. For any $l\notin q(U)$, choose $0\le g\le1$ on $L$ with $g(l)=1$ and support disjoint from the compact set $q(\operatorname{supp}f)$. The supports of $f,g\circ q$ are disjoint, hence $\|f\pm g\circ q\|=1$. Nonexpansiveness toward the two fixed elements $\pm g\circ q$ forces $|h(l)\pm1|\le1$, so $h(l)=0$. Continuity yields $h(l_0)=0$ since $l_0$ is in the closure of the complement. But now $\|f-Pf\|\ge1$, whereas the constant $1/2\in E$ has error at most $1/2$, contradicting proximity.

Take $K=[0,1]^2,\ L=[0,1]$, $q(x,y)=x$. This open surjection gives a proper unital infinite-dimensional, infinite-codimensional NPR subspace. Indeed functions of the second coordinate vanishing at zero inject into the quotient by $E$. Since $K$ is connected and $E$ is neither constants nor the full space, it contradicts the clopen-block conjecture directly.

# Unital classification

Conversely let $E\subset C(K)$ be a linear NPR containing constants. By the clipped-path property, $\operatorname{clip}(f,[-t,t])\in E$. If $M=\|f\|$, then $f_+=f+M-\operatorname{clip}(f+M,[-M,M])\in E$; hence $E$ is a vector lattice. Put $L=\{(e(k))_{e\in E}:k\in K\}$ with product topology, with the natural continuous onto evaluation map $q$. Each $e$ descends to a continuous function on compact Hausdorff $L$, and the descended family is a closed sublattice containing constants and separating points. Real lattice Stone--Weierstrass therefore gives all $C(L)$, or $E=q^*C(L)$. The preceding necessity theorem makes $q$ open. This characterizes exactly the unital linear NPRs.

# Related work and scope {#related-work-and-scope .unnumbered}

Benyamini, Espínola and López [@bel] already prove the finite-dimensional sup-norm case and the finite-dimensional or finite-codimensional clopen-block descriptions. Their finite first-contact proof motivates our clipped-path argument, which avoids finite active-coordinate counting. Their hexagonal norm example shows that arbitrary Banach spaces need not have this convexity property. We do not classify nonunital linear NPRs or complex spaces.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the clipped-path convexity proof, quotient counterexample and exact unital classification, and drafted the note. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked both original questions, first-contact argument, midpoint contraction, open-map necessity and lattice reduction.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
