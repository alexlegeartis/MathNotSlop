# Original questions

Take a Poisson process $(\xi_i)$ of intensity $t^{q-1}\,dt$ on $(0,\infty)$, where $q>0$. Its atoms are independent of the i.i.d. marks $X_i$.

> Does each positive pseudo-dimension admit a unique solution to $X\overset d=\min_i(\xi_i-X_i)$, with an endogenous invariant tree process? Does the same hold for the second minimum? *[Aldous and Bandyopadhyay, Problems 63 and 64 (2004)](https://arxiv.org/pdf/math/0401388v1#page=55); equations (100) and (101) in that version and (94) and (95) in the published survey.*

Here endogeny means that the root value is measurable from the Poisson processes attached to the vertices.



**Theorem 1**. *For every $q>0$ and integer $k\ge1$, $X\overset d=\operatorname{kthmin}_{i\ge1}(\xi_i-X_i)$ has a unique probability law on $\mathbb R$. Its invariant recursive tree process is endogenous.*



# The scalar equation

For a law $\mu$, write $H_\mu(x)=\mu((x,\infty))$ and put $A_\mu(x)=\int_0^\infty t^{q-1}H_\mu(t-x)\,dt
           =q^{-1}\mathbb E_\mu(x+X)_+^q,\qquad
 G(a)=e^{-a}\sum_{j=0}^{k-1}a^j/j!.$ By Poisson marking the output survivor is $G(A_\mu(x))$: there must be fewer than $k$ points at or below $x$. Strict and non-strict inequalities in the marks give the same integrated intensity. Finite positive $q$-moment ensures finite counts at each threshold and an attained, finite order statistic: the means tend to zero to the left and infinity to the right. Infinite positive $q$-moment would give infinite counts below every threshold, so cannot occur for a real fixed law.

# Existence

On $\mathcal P([-\lambda,\lambda])$, truncate the output from above at $\lambda>0$. Its survivor is $G(A_\mu(x))$ for $x<\lambda$ and zero above. There is no need to truncate below since $\xi_i-X_i\ge-\lambda$. The map is continuous for weak convergence, since the functions $(x+X)_+^q/q$ are continuous bounded on the cutoff interval, and the output survivor is continuous below the upper endpoint. Schauder–Tychonoff gives a fixed law $H_\lambda$.

Let $b_\lambda=H_\lambda(0)$. If $b_\lambda<1/2$, the survivor passes through $1/2$ at some $m\in(-\lambda,0)$. For $t>0$, $A_\lambda(t-m)\ge t^q/(2q)$ because $\mathbb P(X\ge m)\ge1/2$, and hence $G^{-1}(1/2)=A_\lambda(m)\le
   \int_0^\infty t^{q-1}\min\{b_\lambda,G(t^q/(2q))\}\,dt .$ Above the cutoff the same upper bound on the survivor holds since it vanishes. The integral tends to zero as $b_\lambda\downarrow0$ by dominated convergence. Thus $b_\lambda\ge b_*>0$ uniformly.

It follows that $A_\lambda(x)\ge b_*x^q/q$ for $x\ge0$, and $H_\lambda(x)\le Ce^{-cx^q}$. Inserting this into the formula for $A_\lambda(-x)$, and using $(x+t)^q\ge(x^q+t^q)/2$ and $1-G(a)\le a$, bounds the left tail by the same form. The cutoff laws are therefore tight with uniformly integrable moments of each finite order. Along a weakly convergent subsequence the moment expressions $A_\lambda(x)$ converge. The survivor identity passes first at continuity points and then everywhere by right continuity. This gives a real fixed law.

The same two tail estimates apply to any real fixed law, since $H(0)=G(A(0))>0$. For any such law, $A$ is strictly increasing, continuous, with endpoint limits $0,\infty$, and $H=G(A)$ is a continuous strictly decreasing bijection from $\mathbb R$ to $(0,1)$.

# Uniqueness

For two fixed laws, put $m=\mathbb E X_1-\mathbb E X_2$. Taylor expansion on $\{|X_i|\le x/2\}$ and the stretched tails off it give $A_i(x)=x^q/q+x^{q-1}\mathbb E X_i+O(x^{q-2}),
 \qquad x\to+\infty .$ Taylor expansion is away from zero even when $q<1$. Comparing $A_1(x)$ with $A_2(x+m\pm\varepsilon)$ and applying the decreasing $G$ gives, for large $x$, $H_2(x+m+\varepsilon)\le H_1(x)\le H_2(x+m-\varepsilon)$. Thus $h(x)=H_2^{-1}(H_1(x))-x$ tends to $m$ at $+\infty$. Inserting these right-tail inequalities into the integral for $A_1(-r)$, for large $r$, gives $A_2(-r-m-\varepsilon)\le A_1(-r)\le A_2(-r-m+\varepsilon).$ It follows that $h(x)\to-m$ at $-\infty$.

Let $D=\sup |h|$. If $D>|m|$, it is attained at a finite point. But $H_2(y+D)\le H_1(y)\le H_2(y-D)$ everywhere, with strict inequalities far to the right. Integrating them for $A_1(x)$ gives $A_2(x-D)<A_1(x)<A_2(x+D)$ for every finite $x$, hence $|h(x)|<D$, a contradiction. So $D=|m|$. If $m\ge0$, $X_1$ is stochastically dominated by $X_2+m$, which has the very same mean. Equality in law follows, so $h\equiv-m$ and its right limit forces $m=0$. If $m<0$, the reverse stochastic domination by the same translated law gives the same conclusion.

# Endogeny

Use the symmetric nonnegative kernel $K(x,y)=(x+y)^{q-1}\mathbf1_{\{x+y>0\}},\qquad v=-G'.$ It is defined to be zero at $x+y=0$. The derivative of $A$ exists a.e. and is locally integrable: on a finite interval $[u,w]$, write $A(w)-A(u)=\int_u^w\mathbb E K(x,X)\,dx$ by Tonelli. The fixed law has density $f=v(A)A'$, and $A'=Kf$ a.e., where $K$ also denotes integration against the kernel. This handles the integrable singularity when $q<1$.

Consider a fixed coupling $(X,Y)$ for the bivariate recursion using the same Poisson process in both coordinates, and set $d(x)=H(x)-\mathbb P(X>x,Y>x)\ge0$. At threshold $x$, both Poisson counts have mean $A=A(x)$, and their common part has mean $B=A-(Kd)(x)$. Write $J_A(B)$ for the probability that both counts are below $k$. Differentiating in $B$ adds the common increment and subtracts each individual increment. Acting on the indicator that both counts are below $k$, this mixed increment is exactly $\mathbf1_{\{N_1=N_2=k-1\}}$. Thus $J'_A(B)=\mathbb P(N_1=N_2=k-1)<v(A) \qquad(0<B<A).$ The strict inequality follows since the independent side counts have positive mean $A-B$: one count can be $k-1$ and the other $k$. Poisson probabilities are continuous at the endpoints. Since $J_A(A)=H(x)$, bivariate fixedness gives $d\le v(A)Kd$, strictly wherever $Kd>0$.

Multiply by $A'$ and integrate. Symmetry and Tonelli give $\int_{\mathbb R} A'(x)v(A(x))(Kd)(x)\,dx
   = \int_{\mathbb R} d(y)(Kf)(y)\,dy
   = \int_{\mathbb R} d(y)A'(y)\,dy.$ The common value is finite since $d\le H$ and $\int H(x)A'(x)\,dx=\int_0^\infty G(a)\,da=k$. If $d$ were nonzero, its continuity would make $Kd$ positive on a half-line, and $A'(x)=Kf(x)>0$ there a.e., contradicting the strict inequality. Thus $d=0$; testing rational thresholds shows that $X=Y$ a.s.

The bivariate transform is weakly continuous on couplings with this fixed marginal: for any two thresholds its counts have fixed marginal means and a shared mean given by a marked Poisson integral. Under weak convergence the integrands converge since the marginals are continuous; dominate at infinity by the common stretched tail and near zero by $t^{q-1}$. Thus Theorem 11(b) of (Aldous and Bandyopadhyay 2004, 2005) turns bivariate uniqueness into endogeny.

# Related Work

The $q=1$ logistic first minimum and its endogeny are classical (Bandyopadhyay 2011, preprint 2004). Khandwawala proved marginal uniqueness for every $k$ at $q=1$ (Khandwawala 2014); Salez developed the uncut matching equation and its attraction theory for $q>1$ (Salez 2015). The 2016 preprint of Kleptsyn and Triestino (Theorems 3 and 4) states marginal uniqueness for all $k$, $q\ge1$, and endogeny for all $k$, $q>1$. Their Remark 11 distinguishes Larsson’s cutoff result for $0<q<1$; the author revision notice mentioned in Vine (2026) has not been independently recovered here. Wästlund and Larsson studied finite matching costs (Wästlund 2012; Larsson 2021). Murthy’s 2025–2026 project announcement states endogeny for all $k$, but supplies no proof or specified pseudo-dimension; it should not be read as an established result for all $q>0$.

**Contemporaneous work.** Vine’s preprint of 23 December 2026 (Theorem 2 and §§3,7) also proves existence, uniqueness and endogeny for every order and positive pseudo-dimension (with an equivalent intensity normalization). In particular, its median tail estimate and integrated Poisson coupling inequality use the same mechanisms as those in this note, which was posted on 22 December 2026. Vine (§1.4, p. 5 and reference VV26) also reports a proposed proof of these assertions by Vázquez Velasco (2026, repository version reported by Vine) in a repository dated 22 December 2026. The cited version is not currently accessible to us; the ordering within that day and its precise proof have not been independently established. We therefore make no claim of historical firstness. The present proof covers the uncut recursions uniformly, including the second minimum below $q=1$, without asserting finite-graph cost limits or global attraction from other initial laws.

# AI Usage

OpenAI Dot developed the cutoff median estimate, the horizontal comparison at both tails, and the weighted Poisson coupling argument for endogeny.

# AI Reviewers

An independent OpenAI research agent checked the original scope and the full proof, including the fractional kernel, cutoff tightness, and bivariate continuity. A subsequent independent review on 30 December 2026 rechecked the proof and the related-work chronology.





Aldous, David J., and Antar Bandyopadhyay. 2004. “A Survey of Max-Type Recursive Distributional Equations.” <https://arxiv.org/abs/math/0401388v1>.





———. 2005. “A Survey of Max-Type Recursive Distributional Equations.” *Annals of Applied Probability* 15 (2): 1047–1110. <https://doi.org/10.1214/105051605000000142>.





Bandyopadhyay, Antar. 2011. “Endogeny for the Logistic Recursive Distributional Equation.” *Zeitschrift für Analysis und ihre Anwendungen* 30 (2): 237–251. <https://doi.org/10.4171/ZAA/1433>; preprint (2004), <https://arxiv.org/abs/math/0401389>.





Khandwawala, Mustafa. 2014. “Solutions to Recursive Distributional Equations for the Mean-Field TSP and Related Problems.” <https://arxiv.org/abs/1405.1316>.





Kleptsyn, Victor, and Michele Triestino. 2016. “Cut-Off Method for Endogeny of Recursive Tree Processes.” <https://arxiv.org/abs/1610.06946v1>.





Larsson, Joel. 2021. “The Minimum Perfect Matching in Pseudo-Dimension $0<q<1$.” *Combinatorics, Probability and Computing* 30 (3): 374–97. <https://arxiv.org/abs/1403.3635>.





Salez, Justin. 2015. “The mézard–Parisi Equation for Matchings in Pseudo-Dimension $d>1$.” *Electronic Communications in Probability* 20 (13): 1–8. <https://arxiv.org/abs/1409.2813>.





Wästlund, Johan. 2012. “Replica Symmetry of the Minimum Matching.” *Annals of Mathematics* 175 (3): 1061–91. <https://annals.math.princeton.edu/2012/175-3/p02>.






Murthy, Janaky. 2025–2026. “Endogeny for the k-min Recursive Distributional Equation.” IISc Centre for Networked Intelligence, project announcement. <https://cni.iisc.ac.in/highlights/janakymurthy2025/>.

Vine, Emma. 2026. “Random Tours in Every Positive Pseudo-Dimension.” Preprint, 23 December. <https://doi.org/10.5281/zenodo.25580049>.

Vázquez Velasco, Adrián. 2026. “The Exact Mean-Field Travelling Salesman Limit Below Pseudo-Dimension One.” Repository version with two companion notes, commit 1102b5c, 22 December, as reported by Vine (2026), §1.4 and reference VV26; version not independently recovered. <https://github.com/aadrianvv/kiwi-math-slopdrop/tree/1102b5cd8d5dcbff135217141f64656416e95a94/results/graphs-and-algorithms/s0013-random-link-tsp-subunit>.
