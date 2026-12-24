# Proof

# Statement

Write $C(f)$ for the continuity set of $f:[0,1]\to\mathbb R$. Given $y<x<z$, let $L_{y,z}$ be the chord through $(y,f(y)),(z,f(z))$. Interpolative continuity means that every interior $x$ admits arbitrarily small brackets $y,z\in C(f)$ whose chord at $x$ approximates $f(x)$. Universal polygonal approximability (UPA) means pointwise approximation by polygonal interpolants with nodes in any supplied dense subset and the two endpoints. The constructions below additionally have mesh tending to zero. These are the definitions of [@eho]. The authors ask whether there is a:

> non-negative bounded UPA function whose square is not UPA [@eho p. 735],

and whether outer homeomorphisms preserve the bounded class. After Proposition 3 (p. 738) they ask whether its hypotheses imply UPA itself.

::: theorem
Every interpolatively continuous function with countably many discontinuities is UPA, without a separate boundedness or Baire-class hypothesis.
:::

#### Proof.

Enumerate the interior discontinuities. For the first $n$, choose pairwise disjoint brackets with endpoints in $C(f)$, lengths and chord errors below $1/n$. Fill the complement with continuity nodes to achieve mesh below $1/n$, which is possible because $C(f)$ is dense. At every listed discontinuity, the corresponding chord is eventually accurate. At any continuity point, ordinary continuity and mesh convergence suffice; endpoints are exact. For any specified dense set $D$, perturb each of the finitely many interior nodes slightly into $D$, maintaining their order and the brackets, so that the polygonal function changes uniformly by less than $1/n$: each original node is a continuity point, hence nearby coordinates and function values converge, and a finite piecewise-linear interpolant with distinct nodes depends continuously in uniform norm on those data. This proves UPA, strengthening Proposition 3 (p.738).

::: theorem
There is a bounded nonnegative UPA function with square not UPA. More generally, an outer homeomorphism $\psi:\mathbb R\to\mathbb R$ preserves every bounded UPA function if and only if it is affine.
:::

# An explicit square counterexample

Let $c=1/2$ and $f(c)=1$. On the left at distance $\ell>0$, choose $m=2^k$ with $m\ell\in[1/2,1)$, and set $f(c-\ell)=\sqrt{1-m\ell}$. On the right at distance $r>0$, choose $n=(3/2)2^j$ with $nr\in[1/2,1)$, and put $f(c+r)=\sqrt{1+nr}$. At the band boundaries choose either one-sided limit; the endpoints may be assigned the adjacent limiting value. The function is bounded, nonnegative and continuous except at countably many boundaries and $c$. At each band boundary it is interpolatively continuous: approach from the side with the assigned limiting value much more closely than from the opposite side, making the corresponding chord weight tend to one. At $c$, take $\ell=.75/m$, $r=.375/m$, $n=1.5m$; the two values are $1/2$ and $5/4$ and their chord at $c$ is exactly one. Thus $f$ is UPA by the first theorem.

For any continuity bracket around $c$, the chord of $f^2$ differs from $1$ by the signed amount $\ell r(n-m)/(\ell+r)$. In magnitude, with $a=m\ell$, $b=nr$ both at least $1/2$, this is $$\frac{ab|n-m|}{an+bm}
 \ge \frac{|n-m|}{2(n+m)}\ge\frac1{14},$$ since $n/m\in(3/2)2^\mathbb Z$. The square is not even interpolatively continuous. This answers the bounded-square question on p.735.

# All nonaffine outer homeomorphisms fail

Affine maps preserve polygonal interpolation exactly. For nonaffine increasing $\psi$, choose $y<v<z$ with unequal secant slopes from $v$ to the two endpoints. Let $D=\psi(v)-\psi(y)>0$, $E=\psi(z)-\psi(v)>0$, and $R=(E/(z-v))/(D/(v-y))\ne1$. Choose $q>\max(R,R^{-1})$. At left distance $\ell$ from $c$ choose $m=q^k$ with $m\ell\in[D/\sqrt q,D\sqrt q)$, and at right distance $r$ choose $n=Rq^j$ with $nr\in[E/\sqrt q,E\sqrt q)$. Set $$f(c-\ell)=\psi^{-1}(\psi(v)-m\ell),\quad
 f(c+r)=\psi^{-1}(\psi(v)+nr),\quad f(c)=v.$$ Use one-sided values at band boundaries as above. The ranges are bounded; taking $\ell=D/m$, $r=E/n$, $j=k$, gives a chord through $y,z$ attaining $v$ at $c$ since $\ell/r=(v-y)/(z-v)$. Thus $f$ again is UPA. But the transformed chord has signed discrepancy $\ell r(n-m)/(\ell+r)$ from $\psi(v)$. The ratio $n/m$ lies in the discrete set $Rq^\mathbb Z$ bounded away from one in relative distance, and $m\ell,nr$ have positive lower bounds. The transformed chord discrepancy is bounded away from zero. For decreasing $\psi$ apply the result to $-\psi$. This establishes the full affine-only characterization.

#### Scope.

The unbounded square example and previous uniform-closure result of [@eho] are prior. We settle the bounded square, bounded outer-homeomorphism question, and strengthening of Proposition 3. No claim is made about the distinct delta-fine closure problem.

# Related Work

The authors already constructed an unbounded square counterexample and established Proposition 3 for uniform limits. Their separate closure question for delta-fine functions is not treated here. A targeted search through December 2026 found no exact bounded-square or countable-discontinuity resolution.

#### AI Usage.

OpenAI Dot derived the explicit geometric-band constructions and direct countable-node argument.

#### AI Reviewers.

Independent mathematical and primary-source review checked the exact questions, density of allowed nodes, boundary and center interpolation.
