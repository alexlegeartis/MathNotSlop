# The continuum threshold for finite powers of one-point compactifications (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Statement

Let $D$ be an infinite discrete space, $A=\alpha D=D\cup\{\infty\}$ its one-point compactification, and $\mathfrak c=2^{\aleph_0}$. A Tychonoff space $T$ is strongly zero-dimensional when its Stone–Čech compactification $\beta T$ is zero-dimensional, equivalently when every pair of disjoint zero-sets in $T$ admits a clopen separator. It is hereditarily strongly zero-dimensional if every subspace has this property.

Tsereteli and Zambakhidze, [*Metrizability and dimension*, §5, Question 1, p. 358](https://topology.nipissingu.ca/tp/reprints/v33/tp33024.pdf#page=17), electronically published 27 December 2008 and published in *Topology Proceedings* 33 (2009), 343–359, ask specifically whether every finite power of $\alpha D$ for uncountable discrete $D$ is hereditarily strongly zero-dimensional without extra set-theoretic assumptions. Their Proposition on pp. 354–355 already establishes the positive case $\aleph_0<|D|<\mathfrak c$, using Kuratowski. We prove the converse, and combine the two.

**Theorem.** Every finite positive power of $A$ is hereditarily strongly zero-dimensional if and only if $A^2$ has this property, if and only if $|D|<\mathfrak c$. If $|D|\ge\mathfrak c$, for every nonempty compact metrizable $K$ without isolated points a subspace $S$ of $A^2$ has a closed copy of $K$ in its Stone–Čech remainder. Taking $K=[0,1]^{\mathbb N}$ gives $\dim\beta S=\infty$.

## The known sufficient direction

If $|D|<\mathfrak c$, every subspace $T$ of a finite power of $A$ has cardinality below $\mathfrak c$. For two disjoint nonempty closed sets $E,F$ in $\beta T$, compact Hausdorff normality supplies a continuous $h:\beta T\to[0,1]$ taking values $0$ on $E$ and $1$ on $F$. Choose $t\in(0,1)$ missing $h(T)$. The two inverse images of $[0,t)$ and $(t,1]$ under $h|_T$ are complementary clopen sets. The indicator of the second extends continuously to $\beta T$; by density it takes only the values $0,1$, vanishes on the open band $h<t$, and equals 1 on $h>t$. It separates $E,F$. Empty sets are immediate. Consequently $\beta T$ has a clopen base and covering dimension zero.

This direction is precisely the Proposition of Tsereteli and Zambakhidze (pp. 354–355) for uncountable $D$ and also follows from the general cardinality observation preceding Theorem 6.10 of Fleissner–Kemoto–Terasawa's 2001 preprint.

## Construction for the converse

Fix $K$ as in the statement with metric $d$ and choose a countably infinite dense subset $Q$. Every nonempty open subset meets $Q$ infinitely, since otherwise deleting finitely many points leaves a nonempty open set disjoint from $Q$.

Let $\Sigma$ be all injective sequences $\sigma=(q_j)_{j\ge1}$ in $Q$ converging in $K$. Denote their limits by $L_\sigma$, ranges by $Q_\sigma$. Every point of $K$ is a limit of such a sequence and $|\Sigma|\le\mathfrak c$. Set $R=\Sigma\times\omega_1$, and for $r\in R$ write $\sigma(r)$ for its first coordinate. Because $|R|\le\mathfrak c\le|D|$, inject $R,Q$ into $D$, retaining the labels.

Define
$$
S=\{(r,\infty):r\in R\}\cup\{(\infty,q):q\in Q\}
\cup\{(r,q):r\in R,\ q\in Q_{\sigma(r)}\}.
$$
This is a Tychonoff zero-dimensional subspace of $A^2$, excluding $(\infty,\infty)$. Cells $(r,q)$ are isolated. A row endpoint $(r,\infty)$ has a neighborhood base consisting of itself with all but finitely many occupied cells in its row. A column endpoint $(\infty,q)$ has the analogous base in its column.

### The column-limit property

For bounded continuous $g:S\to\mathbb R$ and $q\in Q,m\ge1$, continuity at $(\infty,q)$ makes
$$
E(q,m)=\{r:q\in Q_{\sigma(r)},\ |g(r,q)-g(\infty,q)|\ge1/m\}
$$
finite. The union $E_g$ over all $q,m$ is countable. For $r\notin E_g$, $g(r,q)=g(\infty,q)$ at every occupied cell. Since each $\sigma=(q_j)$ has $\omega_1$ copies, one lies outside $E_g$. Its row endpoint continuity gives
$$g(\infty,q_j)=g(r,q_j)\longrightarrow g(r,\infty).$$
Thus the values on an injective convergent sequence in $Q$ always converge. For two such sequences approaching the same $x$, their limits agree: otherwise interleave subsequences with no repeated points to form an injective sequence converging to $x$ whose values do not converge. Write the common limit as $\ell_g(x)$.

For each $x\in K$ and $\epsilon>0$, all but finitely many $q$ in some neighborhood of $x$ satisfy $|g(\infty,q)-\ell_g(x)|<\epsilon$; the negation would allow distinct violating points within radius $1/j$ of $x$.

If $x_j\to x$, choose distinct $q_j\in Q$ with $d(q_j,x_j)<1/j$ and $|g(\infty,q_j)-\ell_g(x_j)|<1/j$. This is possible by that finite-exception property and infinitude of $Q$ in each nonempty open set. Since $q_j\to x$, the column values approach $\ell_g(x)$, proving $\ell_g(x_j)\to\ell_g(x)$. Therefore $\ell_g$ is continuous on $K$.

### Embedding into the remainder

Use the evaluation model of $\beta S$ as the closure of $e(S)$ in the compact product
$$P=\prod_{g\in C_b(S,\mathbb R)}[-\|g\|_\infty,\|g\|_\infty],\qquad e(s)_g=g(s).$$
The evaluation map is an embedding by complete regularity, and each bounded continuous real function extends to the closure by a coordinate projection. The same extensions applied to coordinates of a compact Hausdorff target establish the Stone–Čech universal property.

Define $J:K\to P$ by $J(x)_g=\ell_g(x)$. It is continuous coordinatewise. For one injective $Q$-sequence approaching $x$, the same sequence $e(\infty,q_j)$ converges in every coordinate to $J(x)$, so $J(x)\in\beta S$.

For $h:K\to[0,1]$ continuous define
$$
g_h(\infty,q)=g_h(r,q)=h(q),\qquad g_h(r,\infty)=h(L_{\sigma(r)}),
$$
where the cell formula applies only to occupied cells. This function is constant on each column with its endpoint, and continuous at each row endpoint since $h(q_j)\to h(L_{\sigma(r)})$. It is bounded continuous, and $\ell_{g_h}(x)=h(x)$. Because continuous real-valued functions separate points of $K$, $J$ is injective and hence a homeomorphism onto a closed subset of $\beta S$.

The image lies outside $S$: for an occupied cell use its clopen singleton; for a row endpoint use its whole clopen row (other columns meet it in at most one cell); and for a column endpoint use its whole clopen column. Each indicator equals 1 at the given point, whereas it is respectively zero at every column endpoint, zero at every column endpoint, or zero at every other column endpoint. Its $\ell$-value is 0 everywhere in $K$ because all sequences of columns are injective. Thus $J(x)$ differs from every point of $S$.

Taking $K$ to be the Hilbert cube gives a closed copy of $[0,1]^m$ in $\beta S$ for every $m$. By closed-subset monotonicity for compact Hausdorff spaces, $\dim\beta S=\infty$. Therefore $S$ is not strongly zero-dimensional. For $n\ge2$ a copy of $A^2$ lies in $A^n$, which gives the same failure; $A$ alone has the hereditary property since subspaces are discrete or compact cofinite-point compactifications. This completes the criterion.

## Scope and attribution

Under CH no uncountable $D$ satisfies the property for all finite powers, whereas under $\neg$CH an $D$ of size $\aleph_1$ does. The positive implication is already proved by Tsereteli and Zambakhidze, who cite Kuratowski. This addresses only the stated one-point compactification clause; the unrestricted existence question and the separate Double Arrow Question 2 are not addressed.

Fleissner–Kemoto–Terasawa's Theorem 6.1, Corollary 6.2, Lemma 6.4 and Theorems 6.9–6.10 already establish related remainder embeddings and the cardinal threshold in the ordinal product $(\omega+1)\times\mathfrak c$ with its order topology. Their use of repeated rows and a stationary-tail constancy lemma is credited; the construction here uses cofinite columns and all injective convergent sequences in $Q$ to give the required converse for $\alpha D^2$. The countable exceptional-row observation is also used in the formal proof of strong zero-dimensionality of the entire punctured product $\alpha D\times\alpha\mathbb N\setminus\{(\infty,\infty)\}$, which is not a statement about all of its subspaces.

## References

- I. Tsereteli and L. Zambakhidze, [*Metrizability and dimension*](https://topology.nipissingu.ca/tp/reprints/v33/tp33024.pdf), *Topology Proceedings* 33 (2009), 343–359, electronically published 27 December 2008.
- K. Kuratowski, [*Topology*, Vol. I](https://www.sciencedirect.com/book/9780124292017/topology), Academic Press and Polish Scientific Publishers, 1966, §26, V, Theorem 1.
- W. G. Fleissner, N. Kemoto and J. Terasawa, [*Strong zero-dimensionality of products of ordinals*](https://doi.org/10.1016/S0166-8641(02)00368-1), *Topology and its Applications* 132 (2003), 109–127; [author preprint, 10 December 2001](https://kitchom.ed.oita-u.ac.jp/nkemoto/fkt_fin01.pdf).
- Topology by Example, [*The product of two one-point compactifications without its corner*](https://topologybyexample.com/lean/OpenProblems/Resolved/BundleBase.html), Lean module directed by Deklan Webster, accessed 30 December 2026.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent checked the mathematical proof, original formulation and related literature. No human peer review or Lean formalization of this note is claimed.
