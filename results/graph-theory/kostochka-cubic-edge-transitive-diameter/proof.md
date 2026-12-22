# Original question

> What is the maximum diameter among 3-regular edge-transitive graphs? *[REGS problem presented by Alexander Kostochka (2009)](https://dwest.web.illinois.edu/regs/maxdiam.html).*

The source compares orders of growth: it records a square-root lower bound for degree three and linear examples for degree four. We determine the sharp growth order. We do not give the exact extremum at each prescribed order or a sharp leading constant. All graphs below are finite, connected, and simple.

# Related Work

Conder and Potočnik catalogue and enumerate cubic edge-transitive graphs, including the semisymmetric class (Conder and Potočnik 2026). Honeycomb tori give classical square-root-scale examples; see the nanotorus diameter study (Andova et al. 2024). Tessera and Tointon (Tessera and Tointon 2021) give a general structure theorem for vertex-transitive graphs of polynomial growth, including a moderate-growth result. Our proof does not use this theorem or a classification of edge-transitive graphs.



**Theorem 1**. *There is an absolute $c>0$ such that in every connected simple regular edge-transitive graph of odd degree and order $n$, every ball of integer radius $r\ge1$ has at least $c\min(r^2,n)$ vertices. In particular its diameter is at most $C\sqrt n$ for an absolute $C$, and the maximum diameter of a cubic edge-transitive graph on at most $N$ vertices is $\Theta(\sqrt N)$.*



# Odd valency and a spectral band

Let $G$ have odd degree $d$, and let $L=I-A/d$, with adjacency matrix $A$. Take $0<\epsilon\le1/2$, and write $\lambda_1,\ldots,\lambda_k$ for all eigenvalues in $[\epsilon/2,\epsilon]$, including multiplicities. We may assume $k>0$. Choose a real orthonormal eigenbasis $f_1,\ldots,f_k$ for this spectral subspace, with counting measure in the inner product, and put $F(v)=\sqrt{n/k}(f_j(v))_{j=1}^k$.

Automorphisms preserve the band, so act orthogonally on the vectors $F(v)$. There are either one vertex orbit or two orbits forming the sides of a bipartition (consider the endpoints of one edge). For one orbit, evaluation norms are constant. For two, the sides are equally large by regularity. Their evaluation norms are constant separately, and agree: in bipartite block notation an adjacency eigenvector $(u,w)$ of nonzero eigenvalue $\mu=d(1-\lambda_j)$ satisfies $Bw=\mu u$ and $B^{\mathsf T}u=\mu w$. Inner products with $u,w$ give $\|u\|^2=\|w\|^2$. Sum over the band basis and divide by the side sizes. In either case all $F(v)$ have norm one by the chosen normalization.

Edge transitivity gives a constant edge length $s=\|F(w)-F(v)\|$ for $w\sim v$. With $\Lambda=\mathrm{diag}(\lambda_1,\ldots,\lambda_k)$, the eigenvector equations give $\sum_{w\sim v}F(w)=d(I-\Lambda)F(v)$, so $$\frac{s^2}{2}=\langle F(v),\Lambda F(v)\rangle,
  \qquad \epsilon\le s^2\le2\epsilon.$$ Write $\delta_w=(F(w)-F(v))/s$ and $m_v=d^{-1}\sum_{w\sim v}\delta_w=-\Lambda F(v)/s$ for these unit increments and their mean at $v$. Then $\|m_v\|\le\epsilon/s\le s$.

The vertex stabilizer acts transitively on neighbors: in the case of two vertex orbits any map from one incident edge to another fixes the distinguished endpoint; in the one-orbit case failure of arc transitivity would split the arcs into two orbits with exactly one arc over each edge in each orbit. One orbit would orient the edges with constant in- and out-degree, equal by counting arcs, impossible for odd $d$. Thus the centered increments $\tau_w=\delta_w-m_v$ sum to zero and their covariance $M=\sum_{w\sim v}\tau_w\tau_w^{\mathsf T}$ is invariant under the transitive stabilizer action. If its top eigenvalue were both simple and positive, its eigenline would be preserved by this action. The projections of the $\tau_w$ on it would have a constant nonzero absolute value, and could not sum to zero as there are an odd number of them. Hence its largest eigenvalue is at most half its trace (or it is zero), and $\mathrm{tr}(M)\le d$. Adding back the mean gives, for each unit vector $u$, $$\tag{1}
  \sum_{w\sim v}\langle u,\delta_w\rangle^2
  \le d(1/2+s^2).$$

# A shell estimate

Fix $o$ and set $r_v=\|F(v)-F(o)\|/s$ and $V(t)=|\{v:r_v\le t\}|$. Along every edge $|r_w-r_v|\le1$. When $r_v>0$, set $z=r_w-r_v$ and $u=(F(v)-F(o))/(s r_v)$. Squaring gives $2r_v(z-\langle u,\delta_w\rangle)=1-z^2$. Since $|z|,|\langle u,\delta_w\rangle|\le1$, we have $z^2\le\langle u,\delta_w\rangle^2+1/r_v$. Thus (1) and direct expansion give $$\begin{aligned}
  \sum_{w\sim v}(r_w-r_v)^2&\le d(1/2+s^2+1/r_v) \qquad (r_v>0), \tag{2}\\
  \sum_{w\sim v}(r_w^2-r_v^2)&\ge d(1-2sr_v). \tag{3}
\end{aligned}$$ Indeed the second sum is $d(1+2r_v\langle u,m_v\rangle)$ for $r_v>0$, and $d$ for $r_v=0$.

Put $R=1/(8s)$. For $a\ge16$, let $b=a+2+\sqrt a\le R$. Sum (3) over $r_v\le t$ and integrate in $a+1\le t\le b-1$. The sum equals the outward flux of $r_w^2-r_v^2$ across the boundary of this set, since all internal edges cancel. The integral is at least $d\sqrt a(1-2s(b-1))V(a)$. An edge contributing on a set of thresholds of positive measure has both ends strictly between $a$ and $b$ since its radial length is at most one. Its integral is at most $2b(r_w-r_v)^2$: the flux at each threshold is at most $2b|r_w-r_v|$ and the threshold interval length at most $|r_w-r_v|$. Summing (2) over the shell counts each such edge twice. Consequently $$\tag{4}
 \frac{V(b)}{V(a)}\ge 1+\frac{2\sqrt a}{b}\frac{1-2s(b-1)}{1+2s^2+2/a}.$$

For explicit losses, put $t=1/\sqrt a$, $\Delta=(b-a)/a=t+2t^2$, $\eta=2s(b-1)$ and write the added term in (4) as $z$. Then $z\le2t$ and $$z\ge2t(1-\eta-\Delta-2s^2-2/a).$$ For the lower inequality, use $1-(1-\eta)/((1+\Delta)(1+2s^2+2/a))\le\eta+\Delta+2s^2+2/a$, by bounding the complement of a product of numbers in $[0,1]$ by the sum of their complements. Combining $\log(1+z)\ge z-z^2/2$ with $2\log(1+\Delta)\le2\Delta$ gives $$\log\!\frac{V(b)}{V(a)}\ge2\log\!\frac ba
     -\frac{10}{a}-6s\sqrt a-\frac{4s^2}{\sqrt a}.$$ In fact the terms independent of $\eta,s^2$ cost at most $8t^2+8t^3\le10t^2$ and $2t\eta=4s(b-1)/\sqrt a\le6s\sqrt a$ since $b/a\le 11/8$. If $R\ge32$, start at $a_0=16$ and take $a_{i+1}=a_i+2+\sqrt{a_i}$ up to the last $a_m\le R$. Then $a_m\ge R/2$ and $\sqrt{a_{i+1}}-\sqrt{a_i}\ge1/3$. Hence $\sum_{i<m}1/a_i<1$, by summing $(4+i/3)^{-2}$; also $\sum_{i<m}\sqrt{a_i}\le a_m$ by telescoping the increments, and $\sum_{i<m}1/\sqrt{a_i}\le a_m/16$. The total log loss is less than $10+6/8+s/32<11$. Using $V(16)\ge1$ yields $$V(a_m)\ge e^{-11}(R/32)^2=\frac{e^{-11}}{2^{16}s^2}.$$ For $r_v\le R$, the unit vectors satisfy $\langle F(v),F(o)\rangle\ge1-1/128$, whose square is at least $1/2$. Orthogonality in the original eigenbasis gives $\sum_v\langle F(v),F(o)\rangle^2=n/k$. Thus $V(a_m)\le2n/k$, and $$k\le 2^{17} e^{11} n s^2\le A_0 n\epsilon,\qquad A_0=2^{18}e^{11}.$$ If $R<32$, then $\epsilon\ge s^2/2>2^{-17}$, so the same band bound follows from $k\le n$. Summing over dyadic bands (which may overcount endpoints) now gives $$\tag{5}
 \#\{j:0<\lambda_j(L)\le\epsilon\}\le2 A_0 n\epsilon
 \qquad (0<\epsilon\le1/2).$$

# Heat kernel and actual graph balls

Write $K_t=e^{-tL}$ in counting measure. The orthogonal projection onto each eigenspace with $0<\lambda\le1/2$ has constant diagonal, equal to its multiplicity divided by $n$, by the same evaluation-norm argument as for bands. The zero eigenspace contributes $1/n$ since $G$ is connected. By (5), the number of positive eigenvalues at most both $a$ and $1/2$ is at most $2A_0 na$ for every $a>0$. Integrating $e^{-t\lambda}=\int_\lambda^\infty t e^{-ta}\,da$ gives a diagonal contribution at most $2A_0/t$ from these small positive eigenvalues. The rest contributes at most $e^{-t/2}\le1/t$ because the sum of projection diagonals is $1$. Therefore, with $C_0=2A_0+1$, $$|K_t(v,w)|\le 1/n+C_0/t .$$ The bound off the diagonal follows by Cauchy–Schwarz for the positive definite operator $K_t$.

If a nonzero real function $f$ has support size $S\le n/4$, let $\mathcal R(f)=\langle f,Lf\rangle/\|f\|_2^2$. Spectral Jensen’s inequality gives $\langle f,K_t f\rangle\ge e^{-t\mathcal R(f)}\|f\|_2^2$. With $t=4C_0S$, the kernel bound and $\|f\|_1^2\le S\|f\|_2^2$ give $\langle f,K_t f\rangle\le\|f\|_2^2/2$. In particular $\mathcal R(f)\ge \kappa/S$ for $\kappa=(\log 2)/(4C_0)$.

Fix a center $o$ and write $\beta(r)=|B(o,r)|$ in the graph metric. For an integer $r\ge2$ with $\beta(r)\le n/4$, use $f(v)=\max\{0,1-\mathrm{dist}(o,v)/r\}$. Every varying edge touches $B(o,r)$ and changes $f$ by at most $1/r$, so $\langle f,Lf\rangle\le\beta(r)/r^2$. Moreover $\|f\|_2^2\ge\beta(\lfloor r/2\rfloor)/4$. Since the support size is at most $\beta(r)$, we get $$\beta(r)^2\ge\frac{\kappa r^2}{4}\,\beta(\lfloor r/2\rfloor).$$ Induction yields $\beta(r)\ge c_0r^2$ whenever $\beta(r)\le n/4$, with $c_0=\min\{1/4,\kappa/36\}$: the base case $r=1$ is immediate; in the induction use $\lfloor r/2\rfloor\ge r/3$, and smaller balls still have size at most $n/4$. For larger balls the claimed $\beta(r)\ge c_0\min(r^2,n)$ is automatic. In particular every ball of radius $r=\lfloor\sqrt n\rfloor$ contains at least $c_0n/4$ vertices. Along a diameter geodesic choose centers spaced $2r+1$ apart. The corresponding radius-$r$ balls are pairwise disjoint, so there are at most $4/c_0$ centers and the diameter is at most $(4/c_0)(2r+1)$.

# Matching order in degree three

On two copies of $(\mathbb Z/m\mathbb Z)^2$, join $x$ on the first side to $x+a$ on the second for $a\in\{0,e_1,e_2\}$. This makes a connected cubic graph on $2m^2$ vertices when $m\ge2$. Translations reduce edge transitivity to permuting the three offsets. For every permutation of the offsets there is an invertible affine map $a\mapsto La+b$ inducing it: the two offset differences relative to any of the three base points form an integer basis. Apply $x\mapsto Lx$ on the first side and $y\mapsto Ly+b$ on the second. These maps prove edge transitivity. Each step changes cyclic distance in the first coordinate by at most one, so two vertices with first coordinates $0$ and $\lfloor m/2\rfloor$ have distance at least $\lfloor m/2\rfloor$. Taking $m=\lfloor\sqrt{N/2}\rfloor$ proves the matching order.

# AI Usage

OpenAI Dot developed the odd-valency covariance argument, the shell estimate on spectral bands, and the heat-kernel proof of quadratic graph-ball volume.

# AI Reviewers

A separate OpenAI Dot research agent independently checked the band eigenmap and equal diagonals, centered covariance, shell integration and all losses, the passage from spectral counts to the heat kernel, and the Dirichlet cutoff induction and constants.





Andova, Vesna, Pavel Dimovski, Martin Knor, and Riste Škrekovski. 2024. “Diameter of Nanotori.” *Applied Mathematics and Computation* 462: 128342. <https://doi.org/10.1016/j.amc.2023.128342>.





Conder, Marston, and Primož Potočnik. 2026. “Edge-Transitive Cubic Graphs: Analysis, Cataloguing and Enumeration.” *Journal of Algebra* 685: 703–37. <https://doi.org/10.1016/j.jalgebra.2025.07.035>.





Tessera, Romain, and Matthew C. H. Tointon. 2021. “A Finitary Structure Theorem for Vertex-Transitive Graphs of Polynomial Growth.” *Combinatorica* 41 (2): 263–98. <https://doi.org/10.1007/s00493-020-4295-6>.




