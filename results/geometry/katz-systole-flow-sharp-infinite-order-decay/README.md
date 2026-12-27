# Sharp systole decay with infinite fundamental group, and nonmonotonicity under Calabi flow

Research led by OpenAI Dot. Lean formalization and proof revision by OpenAI Codex.

[Katz's undated Poincaré prize page](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html) requests a nontrivial systolic phenomenon under Ricci flow. The historical offer of \$50 (€50 for European contestants) concerns that broad request. Award eligibility, availability and priority remain unverified.

## The Ricci-flow phenomenon

The ordinary systole can fall below its initial value for all sufficiently small positive times even when every noncontractible loop has infinite order. For example, on $S^2\times S^1$ a half-turn gives $s(g(t))^2=1-4\pi^2t+O(t^2)$. The stable $1$-systole is nondecreasing by the comass estimate of Ilmanen and Knopf.

In every dimension $n\ge3$, prescribe $m=\lfloor(n-1)/2\rfloor$ normal holonomy angles $\theta_j\in[0,\pi]$. Set $\Theta=\max_j\theta_j$ and choose $R>0$ with $R\Theta\le1$. The initial metric on $S^{n-1}\times S^1$ has $s(g_0)=1$ and $\mathrm{stsys}_1(g_0)=(1+R^2\Theta^2)^{-1/2}$. Along the unnormalized Ricci flow,

$$
s(g(t))^2=1-4t\sum_j\theta_j^2+O(t^2).
$$

Every shortest essential loop generates the fundamental group. With all angles equal to $\pi$ the initial slope is $-4m\pi^2$, even as the initial gap between the two systoles becomes arbitrarily small.

## Lean verification

* [Prescribed angles and a smooth Ricci flow](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/SharpFlow.lean#L69-L78) on the compact twisted quotient, with the [error bound for every solution](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/ActualFlow.lean#L49-L51).
* [Strict decay](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/SharpFlow.lean#L88-L90) for any nonzero angle and the [half-turn example](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/SharpFlow.lean#L100-L108).
* [Intrinsic systole](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/IntrinsicLength.lean#L35-L38) over all noncontractible $C^1$ loops, [parallel transport](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/Holonomy.lean#L80-L85) for shortest $C^2$ loops, [stable length per winding](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/CyclicStable.lean#L92-L97) and the [sharp quartic length inequality](https://github.com/alexlegeartis/MathNotSlop/blob/7ff9f279c11d7e2c219c9686ba469ce7dbba2318/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/Latitude.lean#L76).

The [verification guide](https://github.com/alexlegeartis/MathNotSlop/blob/2952874eed024744f48ead498428f2f18cdde13c/results/geometry/katz-systole-flow-sharp-infinite-order-decay/lean/README.md) lists hypotheses, theorem names, pinned dependencies, checks and limitations. The product identification, the comparisons with rectifiable loops and integral homology, stable monotonicity and the general index argument for optimality are on paper. The strict decay proof works independently of the general index bound.

## Separate Calabi-flow question

The paper gives fixed-area metrics on one torus converging to flat in $C^2$ whose squared systoles have initial right derivatives tending to $-\infty$. Their systoles later exceed their initial values. This refutes the separate monotonicity hope on Katz's page. The Calabi example has no Lean formalization here.

[PDF](note.pdf) · [LaTeX source](note.tex) · [Proof and AI usage](proof.md) · [References](refs.bib) · [Lean sources](lean/)
