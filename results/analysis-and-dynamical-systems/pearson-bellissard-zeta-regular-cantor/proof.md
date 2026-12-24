-2.8ex -0.8ex -.2ex 1.45ex .2exThe two questions Pearson and Bellissard
[@pb Section 10, p. 476] pose these questions following their theorem
for self-similar sets. In the reduced rooted Michon tree each vertex $v$
corresponds to a clopen cylinder $[v]$ of diameter $r_v>0$. The spectral
zeta function is $2\sum_v r_v^z$ with abscissa of convergence $s$. The
Connes measure is the normalized limiting trace arising from choices of
two diameter-realizing endpoints in each cylinder. Zeta-regularity
requires the residue condition and existence of normalized trace limits.
We use their definitions without modifying Dirac weights or choices.

-2.8ex -0.8ex -.2ex 1.45ex .2exA universal counterexample

::: theorem
**Theorem 1**. *For every $s>0$ and Borel probability $\nu$ on
$\{0,1\}^{\mathbb N}$ there is a compatible ultrametric with binary
reduced tree, zeta function $2\zeta_{\mathrm{Riemann}}(z/s)$ and Connes
measure exactly $\nu$. Its Hausdorff dimension is zero and upper box
dimension is $s$.*
:::

::: proof
*Proof.* Enumerate finite binary words in parent-first order by positive
ranks $r(v)$, with $r(\varnothing)=1$, so that
$$r(v1)\ge 2^{r(v)},\qquad
 \frac{1}{n}\#\{v:r(v)\le n,\ v\text{ extends }u\}\to\nu([u])$$ for
every finite word $u$. Take a deterministic sequence $x_k$ of infinite
words with empirical law converging on every cylinder to $\nu$ and each
nonempty cylinder visited infinitely often. This exists by iid sampling
and sparse insertions of a repeated countable dense family. At stage $m$
all depth-$m-1$ vertices have been enumerated. At each new rank $k$
choose the depth-$m-1$ prefix $v$ of $x_k$. If an immediate child of $v$
is unborn and eligible (child $0$ always, child $1$ only if
$k\ge2^{r(v)}$), enumerate it. Otherwise enumerate the first unborn
vertex along the infinite zero continuation of $v$. Every target
cylinder is visited infinitely, so all depth-$m$ vertices are eventually
enumerated; then advance to the next stage. If all requisite vertices
were born early, advance to the first stage needing a vertex; finite
ranks can only cover finitely many depths. Every rank is used, parent
order and delay hold, and every finite word is eventually born. For each
fixed $u$, all sufficiently late stages target prefixes at least as long
as $u$, hence the new vertex extends $u$ precisely when $x_k\in[u]$.
This proves the frequency.

Set $w_v=r(v)^{-1/s}$ as the diameters. These strictly decrease down
paths and only finitely many exceed any positive threshold. The distance
of distinct words is the weight of their longest common prefix, so this
is a compatible regular ultrametric, each prescribed diameter attained
between the two child cylinders. Direct summation gives
$2\sum_v w_v^z=2\zeta_{\mathrm{Riemann}}(z/s)$ with finite positive
residue $2s$. Upper box dimension is $s$ by binary covering counts (or
Theorem 2 of [@pb]).

For the indicator of $[u]$ the trace numerator differs from
$2\sum_{v\supseteq u}w_v^z$ only by contributions of finitely many
ancestors. Partial summation of the cylinder-indicator sequence, whose
Cesaro mean is $\nu([u])$, gives the normalized Dirichlet mean
$\nu([u])$ as $z\downarrow s$. Finite linear combinations of cylinder
indicators approximate continuous functions uniformly. Consequently
zeta-regularity holds and the normalized trace equals $\nu$ for every
continuous function and every choice.

For each $a>0$ the rays with infinitely many 1s belong to the limsup of
cylinders $[v1]$, whose $a$-diameter powers have sum at most
$\sum_v2^{-ar(v)/s}<\infty$. Tail covers have costs tending to zero and
diameters tending to zero. All remaining rays are eventually zero and
form a countable set. Thus $\mathcal H^a=0$ for every $a>0$ and the
Hausdorff dimension is zero. ◻
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exExact cylinder-density criterion For any
regular ultrametric Cantor set, with reduced tree, probability $\mu$ and
$s>0$, define $\lambda=\mathcal H^s$ in diameter normalization and
$$L(x)=\limsup_{v\to x}\frac{\mu([v])}{r_v^s}$$ along shrinking
cylinders containing $x$. For every Borel $A\subset\{L>q\}$, $q>0$, one
has $\lambda(A)\le\mu(A)/q$: choose arbitrarily small cylinders with
$\mu([v])>q r_v^s$ inside an open set $O$ approximating $A$ from outside
in $\mu$ measure. Keep disjoint maximal cylinders, possible by nesting
and the diameter cutoff. Their total cost is at most $\mu(O)/q$. Send
cutoff to zero, then use outer regularity. For $A\subset\{L<q\}$ one has
$\mu(A)\le q\lambda(A)$: split into increasing subsets with a uniform
small scale below which all cylinders through their points satisfy
$\mu([v])\le q r_v^s$. Replace every sufficiently small cover meeting
each subset by containing cylinders of no greater diameter, and sum.
Singletons have zero $\mu$ mass on the finite-density set. These bounds,
partitioning finite positive $L$ into arbitrarily fine geometric ranges
of values, imply the measure identities
$$\lambda|_{\{0<L<\infty\}}=L^{-1}\mu|_{\{0<L<\infty\}},
 \qquad \lambda(\{L=\infty\})=0.$$ The remaining Hausdorff mass may be
on $\{L=0\}$. Thus for a zeta-regular Cantor set at $s>0$, its Connes
measure $\mu$ equals normalized $s$-Hausdorff measure if and only if $L$
is a positive finite constant $\mu$-almost everywhere and
$\lambda(\{L=0\})=0$. Necessity follows from the two comparison
inequalities when $\lambda$ is a positive finite multiple of $\mu$;
sufficiency from the identities.

In the bounded-branching, finite-positive-residue class there is a
simpler exact criterion. Suppose the degree is bounded by $D$ and
$R=\lim_{t\downarrow s}(t-s)\sum_v r_v^t\in(0,\infty)$. For descendants
of $v$, let $A_v(\rho)$ count vertices with diameter above $\rho$. A
minimal cover by cylinders of diameter at most $\rho$ has size
$1+\sum_{u\supseteq v:r_u>\rho}(\deg(u)-1)\le1+(D-1)A_v(\rho)$. For
every $a<\lambda([v])$ its cost at small $\rho$ is at least $a$, so
$A_v(\rho)\ge(a\rho^{-s}-1)/(D-1)$. By the Mellin identity
$$\sum_{u\supseteq v}r_u^t=t\int_0^\infty \rho^{t-1}A_v(\rho)\,d\rho$$
and the normalized cylinder trace (up to finitely many ancestors),
$R\mu([v])\ge sa/(D-1)$. Letting $a$ increase gives
$\lambda\le (D-1)R\mu/s$ on cylinders, hence on Borel sets. Thus
$\lambda$ is finite, and the comparison inequality on $\{L<q\}$ implies
$\mu(\{L=0\})=0$. Domination then implies $\lambda(\{L=0\})=0$. The
positive-constant-density condition alone is therefore necessary and
sufficient in this class.

Even equal dimensions need not imply equality of measures: attach two
self-similar binary trees of equal root weight $w$ to a common larger
root. Relative child diameters in the two trees are
$p^{1/s},(1-p)^{1/s}$ and $q^{1/s},(1-q)^{1/s}$ with $0<p,q<1$ and
different binary entropies $H(p),H(q)$. Each has dimension $s$ and
Hausdorff mass $w^s$ by cylinder probabilities proportional to diameter
powers and the ultrametric covering property. Its zeta half-residue is
$w^s s/H(p)$ or $w^s s/H(q)$ by the geometric-series formula. Normalized
trace limits exist on all cylinders, hence both trees together are
zeta-regular. Their normalized Connes and Hausdorff masses differ. This
uses standard self-similar weights but shows explicitly that equality of
dimensions is insufficient. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage
OpenAI Dot developed the rank construction and cylinder-density
comparison. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers Independent
mathematical and primary-source review checked both original questions,
compact ultrametric construction, normalized trace and Hausdorff
comparisons.
