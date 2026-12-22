# Original question

> What is the maximum diameter among 3-regular edge-transitive graphs? *[REGS problem presented by Alexander Kostochka (2009)](https://dwest.web.illinois.edu/regs/maxdiam.html).*

The source compares orders of growth: it records a square-root lower bound for degree three and linear examples for degree four. We determine the sharp growth order. We do not give the exact extremum at each prescribed order or a sharp leading constant. All graphs below are finite, connected, and simple.

# Related Work

Conder and Potočnik catalogue and enumerate cubic edge-transitive graphs, including the semisymmetric class (Conder and Potočnik 2026). Honeycomb tori give classical square-root-scale examples; see the nanotorus diameter study (Andova et al. 2024). The external input to the upper bound is the moderate-growth theorem of Tessera and Tointon (Tessera and Tointon 2021, Corollary 2.8). We use it only in the regime where diameter is already at least the square root of the order.



**Theorem 1**. *There is an absolute $C$ such that a regular edge-transitive graph of odd degree and order $n$ has diameter at most $C\sqrt n$. The maximum diameter of a cubic edge-transitive graph on at most $N$ vertices is $\Theta(\sqrt N)$.*



# The spectral lower bound

Let $G$ have odd degree $d$ and let $\lambda$ be the first positive eigenvalue of $I-A/d$, where $A$ is its adjacency matrix. We may assume $\lambda<1$, since otherwise $\lambda n\ge1$. Choose a real orthonormal basis of this eigenspace and let $F(v)$ be its evaluations at $v$.

The automorphism group acts orthogonally on these vectors. Edge transitivity gives either one vertex orbit or two orbits forming the sides of a bipartition. In the first case all $\|F(v)\|$ are equal. In the second, the sides have equal size by regularity, and the norms are constant on each side. In block notation for an eigenvector $(u,w)$ of $A$ with eigenvalue $\mu=d(1-\lambda)\ne0$, its equations are $Bw=\mu u$ and $B^{\mathsf T}u=\mu w$. Taking inner products with $u,w$ gives $\|u\|=\|w\|$. Summing this equality of squares over the eigenspace basis shows that the two constant evaluation norms coincide. We may therefore scale so that all $F(v)$ are unit vectors. Edge transitivity and the eigenvector equation give $$\sum_{w\sim v}F(w)=d(1-\lambda)F(v),
  \qquad \|F(w)-F(v)\|=s:=\sqrt{2\lambda}\quad(w\sim v).$$

The stabilizer of any $v$ is transitive on its neighbors. This is immediate in the two-orbit case. In the one-orbit case, if the graph were not arc-transitive, one of the two arc orbits would orient the edges with constant in- and out-degree, equal by counting arcs, contrary to the parity of $d$.

For fixed $v$ and its neighbors $w$, put $$\delta_w=\frac{F(w)-F(v)}s,\qquad
 \tau_w=\delta_w+\frac{s}{2}F(v).$$ The tangent vectors $\tau_w$ are perpendicular to $F(v)$, have squared norm $1-s^2/4$, and sum to zero. Their covariance without the factor $1/d$, $M=\sum_{w\sim v}\tau_w\tau_w^{\mathsf T}$, is invariant under the stabilizer of $v$. If its largest positive eigenvalue were simple, its eigenline would be invariant. For a unit vector $u$ on that line all $|\langle u,\tau_w\rangle|$ would be equal by transitivity, and nonzero by positivity. An odd number of equal-magnitude signs cannot sum to zero. Thus every largest positive eigenvalue has multiplicity at least two, and $\|M\|\le\operatorname{tr}(M)/2\le d/2$. The full covariance of the $\delta_w$ additionally has an orthogonal normal block of eigenvalue $ds^2/4\le d/2$. Consequently $$\sum_{w\sim v}\langle u,\delta_w\rangle^2\le d/2
 \quad\text{for every unit vector }u.
 \tag{1}$$

Fix $o$ and write $r_v=\|F(v)-F(o)\|/s$ and $V(t)=|\{v:r_v\le t\}|$. Adjacent radii differ by at most one. For $r_v>0$, set $u=(F(v)-F(o))/(sr_v)$ and $z=r_w-r_v$. The identity $2r_v(z-\langle u,\delta_w\rangle)=1-z^2$ and $|z|\le1$ imply $$z^2\le \langle u,\delta_w\rangle^2+1/r_v.$$ Together with equation (1) and the eigenvector equation this gives $$\sum_{w\sim v}(r_w-r_v)^2\le d/2+d/r_v,\qquad
 \sum_{w\sim v}(r_w^2-r_v^2)=d(1-s^2r_v^2/2).
 \tag{2}$$

#### Shell estimate.

Take $a\ge16$, let $b=a+2+\sqrt a$, and assume $b\le R:=1/(2s)$. Sum the second identity of equation (2) over $r_v\le t$. Internal edge contributions cancel, leaving the sum of $r_w^2-r_v^2$ over edges crossing $t$ in increasing order. Integrating over $a+1\le t\le b-1$, the lower bound is $$d\sqrt a\,\bigl(1-s^2(b-1)^2/2\bigr)V(a).$$ Only edges with both endpoints in the shell $a<r_v\le b$ contribute on a set of positive measure, since a radius changes by at most one across an edge. An edge contributes at most $2b(r_w-r_v)^2$ to the integral. The first inequality of equation (2), summed over shell vertices, counts every such edge twice. Hence the integral is at most $$b\bigl(d/2+d/a\bigr)\bigl(V(b)-V(a)\bigr).$$ We have proved $$\frac{V(b)}{V(a)}\ge 1+
  \frac{2\sqrt a}{b}\frac{1-s^2(b-1)^2/2}{1+2/a}.
 \tag{3}$$ To iterate with summable errors, put $t=a^{-1/2}$, $\eta=s^2(b-1)^2/2$, and write $b/a=1+\Delta$, where $\Delta=t+2t^2\le3t/2$. The added term $z$ in equation (3) satisfies $z\le2t$ and $z\ge2t(1-\eta-\Delta-2/a)$. Therefore $\log(1+z)\ge z-z^2/2$ and $2\log(1+\Delta)\le2\Delta$ give $$\log(V(b)/V(a))\ge 2\log(b/a)-10/a-2s^2a^{3/2},
 \tag{4}$$ using $b\le(11/8)a$ for the last term.

If $R\ge32$, start at $a_0=16$ and take $a_{i+1}=a_i+2+\sqrt{a_i}$ up to the last $a_m\le R$. Then $a_m\ge R/2$ and $\sqrt{a_{i+1}}-\sqrt{a_i}\ge1/3$. Thus $\sum_{i<m}a_i^{-1}\le\sum_{i\ge0}(4+i/3)^{-2}<1$. Also $$\sum_{i<m}a_i^{3/2}\le\sum_{i<m}a_i(a_{i+1}-a_i)\le a_m^2/2.$$ Summing equation (4) and using $V(16)\ge1$ gives $n\ge V(a_m)\ge e^{-11}(R/32)^2$. If $R<32$, then $\lambda=s^2/2>1/8192$. In all cases there is an absolute $c>0$ such that $\lambda\ge c/n$.

# From the eigenvalue to the diameter

Write $D=\operatorname{diam}(G)$. We may take $D\ge \sqrt n$ and $n$ large, since the other cases are automatic after increasing the absolute constant. In the vertex-transitive case, Tessera–Tointon (Tessera and Tointon 2021, Corollary 2.8) with exponent $1/3$ guarantees that every radius-$D/4$ ball has at least $\rho n$ vertices for some absolute $\rho>0$. Indeed the theorem gives uniform moderate growth once the diameter is at least the cube root of the order, a stronger requirement than its diameter condition with the one-ball correction.

For a non-vertex-transitive $G$, take the graph $H$ on one bipartition side, joining distinct vertices at distance two in $G$. It is vertex-transitive, and its distances are half the original distances on that side. By moving diameter endpoints to that side at cost at most one each, $$(D-2)/2\le\operatorname{diam}(H)\le D/2.$$ For large $n$, $D\ge\sqrt n$ implies $\operatorname{diam}(H)\ge |V(H)|^{1/3}$. Its radius-$\lfloor D/10\rfloor$ balls thus contain a fixed positive fraction of its $n/2$ vertices, by the same moderate-growth statement. Every radius-$D/4$ ball in $G$ contains one of these half-square balls, centered at its own center if it is on the chosen side, and at a neighbor otherwise. This gives the same conclusion with a possibly smaller absolute $\rho$.

Let $x,y$ be diameter endpoints. The function $f(v)=\mathrm{dist}(x,v)/D$ is at most $1/4$ on the first ball and at least $3/4$ on the second. Its variance under the uniform measure is at least $\rho^2/4$, while its normalized Laplacian energy is at most $1/(2D^2)$, since each edge changes $f$ by at most $1/D$. The Rayleigh quotient yields $\lambda\le2/(\rho^2D^2)$. Combined with $\lambda\ge c/n$ this proves the bound.

# Matching order in degree three

On two copies of $(\mathbb Z/m\mathbb Z)^2$, join $x$ on the first side to $x+a$ on the second for $a\in\{0,e_1,e_2\}$. This makes a connected cubic graph on $2m^2$ vertices when $m\ge2$. Translations reduce edge transitivity to permuting the three offsets. For every permutation of the offsets there is an invertible affine map $a\mapsto La+b$ inducing it: the two offset differences relative to any of the three base points form an integer basis. Apply $x\mapsto Lx$ on the first side and $y\mapsto Ly+b$ on the second. These maps prove edge transitivity. Each step changes cyclic distance in the first coordinate by at most one, so two vertices with first coordinates $0$ and $\lfloor m/2\rfloor$ have distance at least $\lfloor m/2\rfloor$. Taking $m=\lfloor\sqrt{N/2}\rfloor$ proves the matching order.

# AI Usage

OpenAI Dot developed the odd-valency covariance argument and the discrete shell proof, identified and checked the moderate-growth input, and wrote the note.

# AI Reviewers

An independent OpenAI reviewer checked the normalized eigenspace embedding, the odd-valency covariance bound, the shell integration and accumulated errors, the moderate-growth theorem and its hypotheses, the half-square reduction for semisymmetric graphs, and the matching honeycomb construction. The original source asks about maximum diameter; the result determines its sharp order of growth, not exact maxima for fixed orders.





Andova, Vesna, Pavel Dimovski, Martin Knor, and Riste Škrekovski. 2024. “Diameter of Nanotori.” *Applied Mathematics and Computation* 462: 128342. <https://doi.org/10.1016/j.amc.2023.128342>.





Conder, Marston, and Primož Potočnik. 2026. “Edge-Transitive Cubic Graphs: Analysis, Cataloguing and Enumeration.” *Journal of Algebra* 685: 703–37. <https://doi.org/10.1016/j.jalgebra.2025.07.035>.





Tessera, Romain, and Matthew C. H. Tointon. 2021. “A Finitary Structure Theorem for Vertex-Transitive Graphs of Polynomial Growth.” *Combinatorica* 41 (2): 263–98. <https://doi.org/10.1007/s00493-020-4295-6>.




