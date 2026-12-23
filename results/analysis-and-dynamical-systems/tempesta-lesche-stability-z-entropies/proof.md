# Question and answer

Tempesta (Tempesta 2016, sec. 11, p. 15) asks:

> *An open problem is to establish whether the $Z$-entropies are Lesche stable.*

On probabilities $p=(p_i)_{i=1}^W$, write $$P(p)=\sum_{i=1}^Wp_i^\alpha,\qquad
 Z(p)=\frac{L(P(p))}{1-\alpha}\qquad(0<\alpha\ne1).$$ Here $L$ is the continuous, strictly increasing, strictly concave group logarithm on $(0,\infty)$ with $L(1)=0$ (Tempesta 2016, Definitions 4.1 and 6.2). Let $t$ denote total variation, half the $\ell^1$ distance. The Lesche modulus $\Omega(t)$ is the supremum of $|Z(p)-Z(q)|/Z(u_W)$ over $W\ge2$ and all pairs at distance at most $t$, where $u_W$ is uniform. Jensen’s inequality gives $Z(u_W)=\max Z$ and $Z(e_1)=\min Z=0$. Stability means $\Omega(t)\to0$ as $t\downarrow0$.



**Theorem 1**. *For $0<\alpha<1$, put $h(x)=L(1+x)$. Stability is equivalent to either of the following conditions: $$\exists A>1:\quad\liminf_{x\to\infty}\frac{h(Ax)}{h(x)}>1,
 \qquad
 \liminf_{x\to\infty}\frac{xh'_+(x)}{h(x)}>0 .$$ When stable, $\Omega(t)\le C t^b$ for some $C,b>0$. For $\alpha>1$, stability is equivalent to $L(0+)>-\infty$. In either regime failure implies $\Omega(t)=1$ for every $0<t\le1$.*



# The large-power-sum regime

Suppose $0<\alpha<1$ and put $x_W=W^{1-\alpha}-1$. By subadditivity of the power $\alpha$ and Jensen applied to the positive coordinate gains of total mass at most $t$, $$|P(p)-P(q)|\le W^{1-\alpha}t^\alpha .$$ Since $h$ is concave, increasing and zero at zero, $h(v+s)-h(v)\le h(s)$ for $v,s\ge0$. The normalized change is therefore at most $h((1+x_W)t^\alpha)/h(x_W)$.

Under the dilation condition one can choose $r>1$ with $h(Ax)\ge rh(x)$ for *all* $x>0$. Indeed the ratio is everywhere strictly greater than one, and tends to $A$ at zero because $0<L'_+(1)<\infty$. Iteration gives $h(sx)/h(x)\le r s^{\log_A r}$ for $0<s\le1$. Since $(1+x_W)/x_W$ is uniformly bounded, the power estimate follows. Concavity gives $h(Ax)-h(x)\le(A-1)xh'_+(x)$; conversely a positive lower bound on $xh'_+(x)/h(x)$ gives positive increase by integrating $(\log h)'$ on $[x,Ax]$.

If the dilation condition fails, fix $0<t<1$ and $A>t^{-\alpha}$. Choose $x_j\to\infty$ with $h(Ax_j)/h(x_j)\to1$. Let $W=W_j$ be least with $x_W\ge Ax_j$; then $x_W/(Ax_j)\to1$ and concavity gives $h(x_W)/h(x_j)\to1$. Move mass $t$ from $e_1$ equally to the other coordinates. The new power sum minus one is $(1-t)^\alpha+t^\alpha(W-1)^{1-\alpha}-1\ge x_j$ eventually. Its normalized entropy is at least $h(x_j)/h(x_W)\to1$.

In fact the whole small-$t$ modulus is comparable to $R(t^\alpha)$, with$$R(s)=\sup_{x>0}h(sx)/h(x).$$ The upper bound follows from the power-sum estimate and concavity. For the lower bound put $D=(W-1)^{1-\alpha}$. Then $D\ge1$ and $D\ge x_W$. Since $(1-t)^\alpha\ge1-t$, the preceding spike has power sum minus one at least $t^\alpha D-t\ge t^\alpha x_W/2$ for all sufficiently small $t$. This bounds $\Omega(t)$ below by half the supremum on the grid $x_W$. The grid has bounded consecutive ratios. Monotonicity and concavity thus compare its supremum with that over $x\ge x_2$. For $x<x_2$, the inequalities $h(sx)\le h'_+(0)sx$ and $h(x)\ge xh(x_2)/x_2$ bound the ratio by a constant times $s$, already no greater than a constant times the grid supremum.

# The small-power-sum regime

For $\alpha>1$ put $F(z)=L(z^\alpha)$. If $L(0+)$ is finite, extend $F$ continuously to $[0,1]$ and let $\omega_F$ denote its ordinary modulus of continuity. Then $$\frac{\omega_F(t)}{|L(0+)|}\le\Omega(t)\le
 \frac{\omega_F(t)}{|L(2^{1-\alpha})|}.$$ Indeed $\big|\|p\|_\alpha-\|q\|_\alpha\big|\le t$ by adjoining the positive coordinate gains to the smaller vector and using the triangle inequality. Here $L(P(p))=F(\|p\|_\alpha)$. For the reverse bound compare $(u,(1-u)/(W-1),\ldots)$ with the analogous vector for $v$. Their total variation is $|u-v|$ and their norms tend to $u,v$ as $W\to\infty$. If instead $L(0+)=-\infty$, compare $u_W$ with $(1-t)u_W+te_1$. The latter has power sum at least $t^\alpha$, while $P(u_W)=W^{1-\alpha}\to0$. Their distance is less than $t$ and their normalized change tends to one.

# Examples and related work

The ordinary logarithm fails both tests, recovering Lesche’s instability theorem for Rényi entropy (Lesche 1982). The group logarithm $(x^\kappa-1)/\kappa$ with $0<\kappa<1$ passes both. The Kaniadakis logarithm $(x^\kappa-x^{-\kappa})/(2\kappa)$ with $0<\kappa<1$ passes only the low-order test. The results also hold for the spectral $Z$-entropy of density matrices with trace distance: ordered eigenvalue lists contract trace distance, and diagonal states realize every classical pair. Hanson and Datta (Hanson and Datta 2017) give sharp fixed-dimensional continuity bounds for a concave family that includes the low-order case. Our question concerns a single normalized bound uniform over all dimensions; the criteria read it directly from $L$. Results about sums of one-coordinate entropies need not apply to a nonlinear function of a power sum.

# AI Usage

OpenAI Dot developed the two endpoint criteria, the concentration examples and the dimension-free modulus comparisons.

# AI Reviewers

A separate OpenAI Dot research pass checked Tempesta’s question and definitions against the published paper, and verified the proofs in both regimes and the quantitative modulus estimates. No human or proof-assistant verification is claimed.





Hanson, Eric P., and Nilanjana Datta. 2017. “Tight Uniform Continuity Bound for a Family of Entropies.” <https://arxiv.org/abs/1707.04249>.





Lesche, Bernhard. 1982. “Instabilities of Rényi Entropies.” *Journal of Statistical Physics* 27: 419–22. <https://doi.org/10.1007/BF01008947>.





Tempesta, Piergiulio. 2016. “Formal Groups and $Z$-Entropies.” *Proceedings of the Royal Society A* 472: 20160143. <https://doi.org/10.1098/rspa.2016.0143>.




