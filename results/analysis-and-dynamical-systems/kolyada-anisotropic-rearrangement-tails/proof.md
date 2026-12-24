# Proof

# Statement

For $f\in L^p(\mathbb R^n)$, $1\le p<\infty$, let $f^*$ denote its nonincreasing rearrangement and $\omega_i(f;h)_p$ its directional modulus in coordinate $i$. Use the average modulus from [@kol (4.12)] $$\bar\omega(f;T)=\inf_{\prod_i h_i=T}\max_i\omega_i(f;h_i)_p .$$ Kolyada asks for inequalities similar to (3.13)

> in terms of partial moduli of continuity [@kol p. 47]

and on p. 52 asks for

> sharp estimates similar to (4.9) [@kol p. 52]

in terms of directional moduli. Write $$\begin{aligned}
 H_T(f)^p&=\int_T^\infty t^{-p/n}\int_0^t(f^*(u)-f^*(t))^p\,du\,\frac{dt}{t},\\
 M_T(f)^p&=\int_T^\infty t^{-p/n}\omega(f^*;t)_p^p\,\frac{dt}{t},
\end{aligned}$$ where the latter modulus is on $\mathbb R_+$. It is considered only for $n\ge2$.

::: theorem
For $T>0$, both tails (in their respective ranges of $n$) are bounded above by $C_{n,p}T^{-1/n}\bar\omega(f;T)$. Further, if $W_i$ are nonnegative nondecreasing subadditive functions continuous at zero with $W_i(0)=0$, then for $$b(T)=\inf_{\prod h_i=T}\max_i W_i(h_i),\quad
 \mathcal C(W)=\{f\in L^p:\omega_i(f;s)_p\le W_i(s),\ \forall i,s\},$$ the supremum of each tail over $\mathcal C(W)$ is comparable to $T^{-1/n}b(T)$ with constants depending only on $n,p$. This holds separately at every fixed $T$.
:::

# Upper bound

Put $\delta=T^{1/n}$ and $A=\operatorname{diag}(h_i/\delta)$ for any positive $h_i$ of product $T$. Then $\det A=1$ and $g=f\circ A$ has the same rearrangement as $f$. Telescoping along coordinates gives the isotropic modulus estimate $$\omega(g;\delta)_p\le\sum_i\omega_i(f;h_i)_p\le n\max_i \omega_i(f;h_i)_p.$$ Apply the known isotropic inequalities [@kol (3.13), (4.9)] to $g$, and optimize the radii. This proves both upper bounds with the desired scale.

# Sharp class envelope

Suppose $b(T)>0$, and choose $0<a<b(T)$. Each $W_i$ has supremum at least $b(T)$: take its argument large and all other arguments tending to zero with product fixed. Continuity (following everywhere from subadditivity and continuity at zero) gives a first positive radius $r_i$ with $W_i(r_i)=a$. Their product is at most $T$, since otherwise proportional shrinking to product $T$ would yield $b(T)\le a$. Enlarge them to $h_i\ge r_i$ with product $T$. For $s\le h_i$, subadditivity and monotonicity give $W_i(h_i)\le\lceil h_i/s\rceil W_i(s)$. For $s\ge h_i$ use monotonicity directly. Thus $$W_i(s)\ge (a/2)\min(1,s/h_i).$$ Fix a nonnegative smooth bump $F$ supported in $(0,1)^n$ with $\|F\|_p=1$ and put $C=\max(2,\max_i\|\partial_iF\|_p)$. The rectangular bump $$f(x)=\frac{a}{2CT^{1/p}}F(x_1/h_1,\ldots,x_n/h_n)$$ has norm $a/(2C)$. The triangle inequality and derivative estimates give $\omega_i(f;s)_p\le(a/2)\min(1,s/h_i)$. Thus $f\in\mathcal C(W)$. Since its support measure is at most $T$, $f^*(t)=0$ for almost every $t\ge T$. The inner integral in $H_T$ equals $\|f\|_p^p$ there, as does the $p$th power of the modulus of $f^*$ at scale $t$ (use the shift $t$ and monotonicity). Both tails are therefore $(n/p)^{1/p}T^{-1/n}a/(2C)$. Let $a\uparrow b(T)$; the case $b(T)=0$ follows from the upper bound. This proves optimal dependence on all directional majorants jointly at a fixed scale.

# Related Work

The average modulus, Oswald's rearrangement bound (4.13), and the isotropic estimates are prior work as surveyed in [@kol]. Kolyada's later Theorem 1.1 [@recent] provides directional estimates with scale-dependent functions whose product is bounded by the scale, and discusses the broader size-control problem in the introduction. Our result concerns the two specific integrated tails and their sharp fixed-$T$ class envelopes. It is not a solution of all anisotropic embedding problems, does not determine the sharp numerical constants, and does not construct one function simultaneously attaining all scales.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the mathematical argument, checked the source literature, and prepared this note.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent mathematical review by OpenAI Dot checked the proof, source scope, and priority limitations. No formal proof or external referee is claimed.
