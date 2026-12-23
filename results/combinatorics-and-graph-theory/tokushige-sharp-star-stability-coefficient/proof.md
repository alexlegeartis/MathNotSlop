# The original question

Write $\mu_p$ for Bernoulli-$p$ product measure on $2^{[n]}$ and $S_z=\{A\subseteq[n]:z\in A\}$ for a star. A family is $r$-wise intersecting if every $r$ members, allowing repetitions, have nonempty common intersection. For $r=3$, fixed $1/2<p<2/3$, and $\mu_p(\mathcal F)=p-e$ with small $e>0$, Tokushige (Tokushige 2022, Theorem 1.4(ii)) proved that some star $S$ satisfies $$\mu_p(\mathcal F\triangle S)<(C_p+o(1))e,\qquad
 C_p=\frac{16p(1-p)^2}{(2p-1)(3-4p)}.$$ [Conjecture 4.7, p. 554](https://www.numdam.org/item/10.5802/alco.222.pdf#page=19) asks whether the coefficient can be replaced by $C'_p\le C_p$ increasing in $p$ on $[1/2,2/3)$. It first appeared as [Conjecture 4 of the 2021 preprint](https://arxiv.org/pdf/2112.07965v1#page=20).



**Theorem 1**. *Fix $r\ge3$ and $0<p\le(r-1)/r$. Suppose $\mathcal F_1,\ldots,\mathcal F_r$ are $r$-cross-intersecting, meaning that every choice $A_i\in\mathcal F_i$ has nonempty common intersection. Put $$\varepsilon=1-\frac{\prod_{i=1}^r\mu_p(\mathcal F_i)}{p^r}.$$ There exists $\eta=\eta(r,p)>0$ such that, as $\varepsilon\downarrow0$, $$\min_z\sum_i\mu_p(\mathcal F_i\triangle S_z)
       =p\varepsilon+O_{r,p}(\varepsilon^{1+\eta}),$$ uniformly over the ground set and families. One common approximating star also satisfies $\mu_p(\mathcal F_i\setminus S_z)=O_{r,p}(\varepsilon^{1+\eta})$ for every $i$.*



# Proof

By the product and stability theorems of Chang, Liu, and Liu (Chang, Liu, and Liu 2026, Theorems 1.1–1.2), $\varepsilon\ge0$ and there is a common star $S_z$ with $\mu_p(\mathcal F_i\triangle S_z)\le C_rp\varepsilon$ for small $\varepsilon$. On the remaining coordinates write $\mathcal F_i^0$ and $\mathcal F_i^1$ for the slices with $z$ absent and present, with $z$ deleted from the latter. Put $$a_i=\mu_p(\mathcal F_i^0),\qquad b_i=1-\mu_p(\mathcal F_i^1).$$ Their weighted sum is the distance to the star, so $a_i,b_i=O_{r,p}(\varepsilon)$.

#### A pair estimate from a forbidden coupling.

Independently at each remaining coordinate, omit a uniformly chosen role in $[r]$ and include it in each other role independently with probability $p/((r-1)/r)$. The resulting sets $X_1,\ldots,X_r$ have Bernoulli-$p$ marginals and empty common intersection. For two distinct roles the one-coordinate pair is exchangeable and its probability of two ones is $$p^2\left(1-\frac1{(r-1)^2}\right).$$ Its Markov conditional-expectation operator $T$ on one Bernoulli-$p$ bit has eigenvalues $1$ and $\rho=-p/((r-1)^2(1-p))$. In particular $|\rho|\le1/(r-1)<1$.

For some $1<u<2$ this two-point operator has $\|Tf\|_2\le\|f\|_u$. Positivity reduces to $f\ge0$; normalize $\mathbb Ef=1$ and write $f=1+tZ$ with $\mathbb EZ=0$, $\mathbb EZ^2=1$, and $t\ge0$ in a compact interval. There are two choices of sign for $Z$. Then $$\|Tf\|_2^2=1+\rho^2t^2,\qquad
 \|f\|_u^2=1+(u-1)t^2+O_p(t^3)$$ uniformly for $u$ near $2$ and small $t$. Choosing $u$ close to $2$ gives the bound near $t=0$; away from zero, the strict inequality at $u=2$ persists by compactness. The bound tensorizes: apply it in successive coordinate blocks and exchange intermediate mixed norms using $\|h\|_{L^2_x L^u_y}\le\|h\|_{L^u_y L^2_x}$ by Minkowski’s inequality. Cauchy–Schwarz gives $$\Pr(X_i\in A,X_j\in B)\le\mu_p(A)^{1/u}\mu_p(B)^{1/2}$$ for any two events in distinct roles.

#### Outside mass has higher order.

If $X_i\in\mathcal F_i^0$, at least one $X_j$ with $j\ne i$ is not in $\mathcal F_j^1$: otherwise insert $z$ in the other roles and obtain a forbidden choice with empty intersection. Thus $$a_i\le a_i^{1/u}\sum_{j\ne i} b_j^{1/2},
 \qquad a_i=O_{r,p}(\varepsilon^\gamma),\qquad
 \gamma=\frac{u}{2(u-1)}>1,$$ with $a_i=0$ immediate. Now $\delta_i=p-\mu_p(\mathcal F_i)=pb_i-(1-p)a_i$ and $D_i=\mu_p(\mathcal F_i\triangle S_z)=\delta_i+2(1-p)a_i$. Since $|\delta_i|\le D_i\le C_rp\varepsilon$, the product expansion gives $$\varepsilon=\sum_i\delta_i/p+O_r(\varepsilon^2),\qquad
 \sum_iD_i=p\varepsilon+O_{r,p}(\varepsilon^{\min(2,\gamma)}).$$ For any other star the total distance is at least $\sum_i\delta_i$, which proves the claim. At zero deficit apply the prior stability theorem with arbitrarily small positive upper bounds on the deficit.

#### The constant in Conjecture 4.7.

Take all $\mathcal F_i=\mathcal F$ and write $e=p-\mu_p(\mathcal F)$. Then $\varepsilon=re/p+O_{r,p}(e^2)$, so $$\min_z\mu_p(\mathcal F\triangle S_z)=e+O_{r,p}(e^{1+\eta}).$$ The ratio cannot have leading coefficient below one, as every star has measure $p$ and there are families approaching that size from below: delete the singleton $\{z\}$ from a star and let $n\to\infty$. Hence $C'_p=1$ is optimal and nondecreasing. For a strictly increasing choice, $1+p-1/2$ also satisfies the requirement, since $C_p\ge8/3$ for $1/2<p<2/3$. At $p=1/2$ the displayed estimate continues to hold.

# Related work

Chang, Liu, and Liu (Chang, Liu, and Liu 2026) prove the sharp order of the distance including the critical bias and already give the one-set deletion example. Their theorem supplies the localization used here. The new conclusion identifies the first-order coefficient by showing that the off-star part is of higher order than the deficit. We make no unequal-bias claim and do not claim uniformity as $p\downarrow0$.

# AI Usage

OpenAI Dot located the exact coefficient conjecture, derived the forbidden-slice coupling and product expansion, and traced the prior linear-order theorem.

# AI Reviewers

An independent OpenAI Dot review checked the source scope, one-bit norm inequality and tensorization, critical coupling, and sharp first-order coefficient. No formal proof assistant was used.





Chang, Fan, Hong Liu, and Miao Liu. 2026. “A Sharp $p$-Biased Product Bound for $r$-Cross-Intersecting Families.” <https://arxiv.org/abs/2606.15618>.





Tokushige, Norihide. 2022. “Application of Hypergraph Hoffman’s Bound to Intersecting Families.” *Algebraic Combinatorics* 5 (3): 537–57. <https://doi.org/10.5802/alco.222>.




