::: slopquestion
Is $X\le_{\rm ttt}Y$ equivalent to the existence of a random variable $Z$ such that $X\le_{\rm st}Z\le_{\rm ttt}Y$ and $\mathbb EZ=\mathbb EY$?
:::

The source assumes continuous real-valued integrable laws and uses left-continuous generalized quantiles. We work with arbitrary integrable laws, preserving continuity in the construction. Write $q_X(p)=F_X^{-1}(p)$, $0<p<1$. The total-time-on-test transform is $$T_X(p)=\mathbb E\min(X,q_X(p))
       =(1-p)q_X(p)+\int_0^p q_X(u)\,du.$$ The last formula is exactly the one in Theorem 2.4 of [@hwz]. It follows by taking $X=q_X(U)$ for a uniform $U$ and splitting the expectation at $U=p$, so holds even for distributions with atoms. The order $X\le_{\rm ttt}Y$ means $T_X\le T_Y$ everywhere. The earlier implication $X\le_{\rm st}Y\Rightarrow X\le_{\rm ttt}Y$ follows directly from positivity of this quantile operator and is prior [@kochar; @hwz].

# Positive inversion

For a finite-valued integrable function $q$ on $(0,1)$ let $$(Tq)(p)=(1-p)q(p)+\int_0^p q(u)\,du.$$ For nondecreasing left-continuous $q$, the transform is nondecreasing and left-continuous and $$(Tq)(b)-(Tq)(a)=\int_{[a,b)}(1-u)\,dq(u)\qquad(0<a<b<1)$$ in the left-continuous Stieltjes convention: $dq([a,b))=q(b)-q(a)$. This follows by writing $q(v)=q(a)+\int_{[a,v)}dq(u)$ and exchanging finite integrals. Also $(Tq)(1-)=\int_0^1q$: indeed $(1-p)q(p)\to0$ for an integrable nondecreasing $q$, using the integral of its positive tail when $q(p)\ge0$ and boundedness near one otherwise.

Suppose $h:(0,1)\to[0,\infty)$ is nondecreasing, left-continuous, and $h(1-)=m<\infty$. Let $\nu$ be the finite nonnegative Stieltjes measure on $[0,1)$ with $\nu([0,p))=h(p)$, including an atom $h(0+)$ at zero. Define $$r_h(p)=\int_{[0,p)}\frac{\nu(du)}{1-u}.$$ It is finite, nonnegative, nondecreasing and left-continuous on $(0,1)$. Two applications of Tonelli give $$\int_0^1r_h(p)\,dp=\int_{[0,1)}\nu(du)=m,
 \qquad
 (Tr_h)(p)=\int_{[0,p)}\frac{(1-p)+(p-u)}{1-u}\nu(du)=h(p).$$ Conversely, on the cone of nonnegative nondecreasing left-continuous integrable functions, this inverse is unique: the interior measure of $Tr$ is $(1-u)\,dr(u)$ and $(Tr)(0+)=r(0+)$, determining $r$ completely.

# The conjectured reverse separation

::: theorem
**Theorem 1**. *For integrable real $X,Y$, $X\le_{\rm ttt}Y$ if and only if there is an integrable $Z$ satisfying simultaneously $X\le_{\rm st}Z$, $X\le_{\rm disp}Z$, $Z\le_{\rm ttt}Y$, and $\mathbb EZ=\mathbb EY$. If $X$ is atomless (respectively absolutely continuous), $Z$ may be so chosen. If both $X,Y$ have compact support, so may $Z$.*
:::

The dispersive order is defined by nondecrease of the quantile difference $q_Z-q_X$. Put $$D(p)=T_Y(p)-T_X(p)\ge0,\quad m=\mathbb EY-\mathbb EX\ge0,\qquad
 H(p)=\inf_{p\le v<1}D(v).$$ The limit $D(1-)=m$ implies $0\le H\le m$, $H(1-)=m$, and $H$ is nondecreasing. To see left continuity, if $p_j\uparrow p$, the infimum of $D$ over $[p_j,p)$ tends to $D(p)$ by left continuity of $D$. Taking the minimum of that infimum and $H(p)\le D(p)$ gives $H(p_j)\to H(p)$. Thus Section 1 applies. Let $r=r_H$ and define $$q_Z(p)=q_X(p)+r(p).$$ This is a nondecreasing left-continuous integrable quantile, so defines a law. By positivity and monotonicity of $r$, $X\le_{\rm st}Z$ and $X\le_{\rm disp}Z$. Also $$T_Z=T_X+H\le T_Y,\qquad \mathbb EZ=\mathbb EX+\int_0^1r=\mathbb EY.$$ The reverse implication follows immediately from $X\le_{\rm st}Z\Rightarrow X\le_{\rm ttt}Z\le_{\rm ttt}Y$. In particular the originally conjectured equivalence (without the dispersive condition) is proved.

For atomless $X$, its quantile is strictly increasing, hence so is $q_Z$, making $Z$ atomless. For absolutely continuous $X$, use $Z=\psi(X)$ with $\psi(t)=t+r(F_X(t))$ on the full-measure set where $0<F_X(t)<1$. This realizes the same quantile since $F_X(X)$ is uniform and $q_X(F_X(X))=X$ almost surely. For $t_2>t_1$, $\psi(t_2)-\psi(t_1)\ge t_2-t_1$, so its inverse on its image is 1-Lipschitz. A Lipschitz extension maps null sets to null sets; thus $\psi^{-1}(A)$ is null for every Lebesgue-null $A$, proving absolute continuity of $Z$.

For $0<a<b<1$ we also have $$0\le H(b)-H(a)\le T_Y(b)-T_Y(a).$$ Indeed if $v\ge b$ then $D(v)\ge H(b)$; if $a\le v<b$, monotonicity of $T_X$ yields $D(v)\ge D(b)-(T_Y(b)-T_Y(v))\ge H(b)-(T_Y(b)-T_Y(a))$. Taking the infimum gives the inequality. On the interior interval this is measure domination $dH\le dT_Y$, hence $$r(b)-r(a)\le\int_{[a,b)}\frac{dT_Y(u)}{1-u}=q_Y(b)-q_Y(a).$$ If $Y$ is bounded above, $r$ is bounded above by taking $a=1/2$. Consequently $Z$ is bounded above if also $X$ is, and preserves a lower bound of $X$ since $r\ge0$. This proves compact-support preservation. For nonnegative lifetimes the intermediate law is nonnegative as well.

# Maximality and a finite algorithm

Consider feasible intermediate laws with quantile $q_X+s$, where $s$ is nonnegative, nondecreasing, left-continuous, integrable, and $T s\le D$. Then $Ts$ is nondecreasing, so $(Ts)(p)\le\inf_{v\ge p}D(v)=H(p)$. Our construction attains the pointwise largest attainable TTT profile in this class and is unique at that profile by Section 1. It is not asserted to maximize the quantile pointwise. Scaling $r$ by any $\lambda\in[0,1]$ gives a chain of intermediate laws in stochastic and dispersive order with means $\mathbb EX+\lambda m$ and TTT domination by $Y$.

For two equally weighted empirical lists $x_1\le\cdots\le x_n$, $y_1\le\cdots\le y_n$, the transform is constant on each rank interval $((i-1)/n,i/n]$ and its difference is $$D_i=(1-(i-1)/n)(y_i-x_i)+\frac1n\sum_{j<i}(y_j-x_j).$$ Supposing every $D_i\ge0$, compute $H_i=\min_{j\ge i}D_j$, $r_1=H_1$, and $$r_{i+1}=r_i+\frac{H_{i+1}-H_i}{1-i/n}\quad(1\le i<n),\qquad z_i=x_i+r_i .$$ This is exactly the Stieltjes construction. For sorted lists, one forward prefix sum, one backward suffix minimum, and one forward pass suffice, using $O(n)$ arithmetic.

For a continuous bounded example, let $q_X(p)=3p$ and $q_Y(p)=p+9/10$ for $p\le1/2$, $6p-8/5$ otherwise. Both are strictly increasing continuous quantiles. Here $D(p)=9/10-2p+p^2$ for $p\le1/2$ and $3/20+3(p-p^2/2-3/8)$ thereafter. Thus $D$ is positive, decreases to $3/20$, then increases to $21/40$. Although $X\le_{\rm ttt}Y$, it is not true that $X\le_{\rm st}Y$; a constant shift of $X$ by the mean gap $21/40$ also fails. Our construction yields exactly $r(p)=3/20+3(p-1/2)_+$.

# Scope and prior work

The original paper's proved Theorem 3.2 is the other separation order, $X\le_{\rm ttt}W\le_{\rm st}Y$, with $\mathbb EW=\mathbb EX$, using a cap on $Y$. We do not count that result again. We use its previously established transform identity and the classical TTT order [@kochar; @hwz]; related generating processes for location-independent risk are prior [@lm]. Belzunce, Martínez-Riquelme and Ruiz later studied characterizations and sufficient conditions for TTT order [@bmr]; the full article was not accessible in our priority screen, so no categorical historical firstness is asserted. The later utility/convolution study [@yzh] is also related. We answer precisely Remark 3.3, not the separate comparative-utility question in Section 6.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the future-infimum Stieltjes inverse, dispersive strengthening, regularity preservation and finite algorithm. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original Remark 3.3 and the full mathematical proof, including left-continuous Stieltjes conventions, the two Tonelli identities, the quantile-order implications, and preservation of the source's continuous-law setting.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
