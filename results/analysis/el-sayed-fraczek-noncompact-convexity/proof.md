# The questions

Write $\alpha$ for the Kuratowski measure of noncompactness, the infimum of finite-cover diameter bounds. For a Banach space $E$, the modulus $\Delta_E(2)$ is the infimum of $1-\operatorname{dist}(0,C)$ over closed convex $C\subseteq B_E$ with $\alpha(C)\ge2$. El-Sayed and Frączek (El-Sayed and Frączek 1996, sec. 4, p. 21) ask for $\Delta_H(2)$, or whether it is nonzero, for $H=(\bigoplus_{n\ge2}\ell_n)_2$; whether $\Delta_E(2)\ne 0$ is equivalent to near strict convexity; and whether $H$ has property $(\alpha')$. Near strict convexity means that every convex subset of the unit sphere is relatively compact. Property $(\alpha')$ requires a uniform $\delta>0$ such that every norm-one functional has slice at depth $\delta$ of $\alpha$-measure less than 1 (García-Falset and Lloréns-Fuster 1996).

We use $\alpha(B_E)=2$ in every infinite-dimensional space: close a hypothetical finite cover of diameter strictly less than 2, restrict to a sufficiently high-dimensional norm sphere, and apply the antipodal-cover consequence of Borsuk–Ulam.

# The modulus on $H$

Let $C\subset B_H$ be closed convex with positive distance from zero. Separate it by a continuous real functional $f$ with $f|_C\ge\eta>0$. As the norm of the omitted dual tail tends to zero, some finite prefix $H_F$ satisfies $f(x_F)\ge\eta/2$ uniformly on $C$. In particular $\|(x_F+y_F)/2\|\ge c>0$ for all $x,y\in C$.

In any uniformly convex space, unit-ball $a,b$ satisfying $\|(a+b)/2\|\ge c>0$ obey $$\left\|\frac{a-b}{2}\right\|^2
 \le\frac{\|a\|^2+\|b\|^2}{2}-\kappa$$ for some $\kappa>0$ depending only on the space and $c$. Otherwise the deficit tends to zero along a sequence. It bounds $(\|a\|-\|b\|)^2/4$ from above by the triangle inequality, so along a subsequence both norms have a common limit, positive by the lower bound on the midpoint. The average of the normalized $a$ and $-b$ has norm tending to one; uniform convexity forces $a+b$ to tend to zero, a contradiction.

The finite $\ell_2$-sum $H_F$ is uniformly convex. Use the strict inequality on this prefix and the ordinary squared triangle inequality on the tail, then add: $\|(x-y)/2\|^2\le 1-\kappa$. Thus every such $C$ has diameter less than 2, so any admissible $C$ has distance zero. The unit ball itself is admissible, proving $\Delta_H(2)=1$.

# The two implications both fail

For $0<a<1$, equip $\mathbb R\oplus\ell_2$ with $$N(t,x)=\max\{\|(t,x)\|_2,|t|/a\}.$$ The sphere contains the noncompact face $\{a\}\times\sqrt{1-a^2}B_{\ell_2}$. For a convex subset $C$ of the ball at $N$-distance $d>0$ from zero, its Hilbert distance is at least $ad$. Midpoints and the parallelogram identity give Hilbert diameter at most $2\sqrt{1-a^2d^2}<2$. Splitting the bounded $t$-range into finitely many bins of length at most $a$ bounds the $N$-diameter within each bin by the maximum of 1 and this Hilbert diameter. So $\alpha(C)<2$, and $\Delta(2)=1$.

For the reverse failure let $E=\mathbb R\oplus(\bigoplus_{n\ge1}H_n)_{c_0}$ with infinite-dimensional Hilbert spaces $H_n$. For $p_n=n+2$ put $$N_n(t,x)=\left(|t|^{p_n}+\|x_n\|^{p_n}
       +\sum_{j\ne n}(2^{-j}\|x_j\|)^{p_n}\right)^{1/p_n},
 \qquad N=\sup_n N_n .$$ This is an equivalent norm, since the weights are geometrically summable and all coordinates are dominated. Each $N_n$ is strictly convex, by its realization as the pullback of a strictly convex Hilbert-block $\ell_{p_n}$-sum under an injective map. For each fixed point, $N_n(t,x)$ tends to $\max(|t|,\sup_j2^{-j}\|x_j\|)$: the weighted sequence is in $\ell_2$, deleting its $n$-th term changes its norm by at most $2^{-n}\|x_n\|$, and $\|x_n\|\to0$. If $x\ne0$ and $\sup_j\|x_j\|>|t|$, an index of maximal $\|x_j\|$ gives a branch larger than this limit. If $x\ne0$ and $\sup_j\|x_j\|\le|t|$, every branch exceeds the limit $|t|$. For $x=0$ all branches agree. Therefore the supremum is attained at every point; testing a maximizing branch at a midpoint proves strict convexity of $N$.

Fix $0<t<1$. The section of the $N$-unit ball at scalar coordinate $t$ has distance at least $t$ from zero. For large $n$ it contains the translate of the $n$-th Hilbert ball of radius $r_n=(1-t^{p_n})^{1/p_n}$. The $n$-th branch allows exactly that radius, and the other branches are bounded in their $p_k$-th powers by $t^2+2^{-2n}<1$. On pure block $n$ the norm is its Hilbert norm. Thus this section has $\alpha\ge 2r_n$ for every sufficiently large $n$, whence $\alpha=2$. Taking $t\uparrow1$ gives $\Delta(2)=0$, although the norm is strictly convex.

# Failure of property $(\alpha')$

Fix $0<\delta<1$ and choose the first coordinate functional of block $\ell_n$ in $H$. At first coordinate $1-\delta/2$ its slice contains a translated infinite-dimensional ball of radius $\big(1-(1-\delta/2)^n\big)^{1/n}$ in the remaining coordinates. The radius tends to one. The $\alpha$-measure of these slices therefore has supremum 2 over the norm-one functionals at every fixed depth. This is failure of the uniform slice property, not a claim about the drop property $(\alpha)$ that tests each functional separately.

# Related work

The 1996 source points out that Xu’s asserted zero endpoint does not follow from his estimates below 2. Such estimates do not decide the endpoint. Targeted searches of the later literature and Left to Solve did not locate an earlier answer to these three questions.

# AI Usage

OpenAI Dot developed the finite-prefix separation and the two renorming examples, checked the uniform-slice definition, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the exact 1996 questions, the endpoint diameter argument, both renormings and the slice counterexample.





El-Sayed, Wagdy Gomaa, and Krzysztof Frączek. 1996. “Remarks on Some Properties in the Geometric Theory of Banach Spaces.” *Commentationes Mathematicae Universitatis Carolinae* 37 (1): 17–22. <https://ftp.gwdg.de/pub/misc/EMIS/journals/CMUC/pdf/cmuc9601/elsayed.pdf#page=5>.





García-Falset, J., and E. Lloréns-Fuster. 1996. “Normal Structure and Fixed Point Property.” *Glasgow Mathematical Journal* 38 (1): 29–37. <https://doi.org/10.1017/S0017089500031220>.




