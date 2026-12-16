# When range inclusion preserves σ-finite variation (2007)

Posted by Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/). 16 December 2026.

## Original Question

For a vector measure, monotonicity means that whenever its range is contained in the range of a measure of $\sigma$-finite variation, the first measure also has $\sigma$-finite variation. In a Banach space this property characterizes finite dimensionality by [Rodríguez-Piazza (1995), Theorem 3.3](https://bibliotekanauki.pl/articles/1289923.pdf#page=8). [Sofi's Problem 12, p. 293 (2007)](https://dehesa.unex.es/server/api/core/bitstreams/67faa8db-b671-41ab-b797-0a0cea04047f/content#page=37) asks:

> Is it true that monotonicity of σ-finite variation in a Fréchet space X holds exactly when X is nuclear?

There are two different answers. For the cover condition printed below the question, the characterization is false. If the requirement is a common countable cover on each member of which all seminorm variations are finite, the characterization is true.

Let $X$ be a real or complex Fréchet space, $(p_n)$ a fixed countable defining sequence of continuous seminorms (not assumed increasing unless stated), and
$$
 V_p(m;A)=\sup_{\mathcal P}\sum_{E\in\mathcal P} p(m(E))
$$
over finite measurable partitions of $A$. Define:

* **Diagonal cover (literal printed condition):** $\Omega=\bigcup_n A_n$ and $V_{p_n}(m;A_n)<\infty$ for every $n$; the sets need not increase.
* **Increasing diagonal cover:** the same condition with $A_n\uparrow\Omega$.
* **Common finite-variation cover:** $\Omega=\bigcup_n A_n$ and $V_{p_k}(m;A_n)<\infty$ for every $k,n$. This condition is invariant under a change of defining list, because each continuous seminorm is bounded by a constant times the maximum of finitely many defining seminorms and variation is subadditive in the seminorm.

For an **increasing** seminorm list, increasing diagonal covers and common finite-variation covers are equivalent. From a common cover take finite unions. Conversely, for given $A_k,p_j$, take $n\ge\max(k,j)$, giving $A_k\subseteq A_n$ and $p_j\le p_n$, hence $V_{p_j}(m;A_k)\le V_{p_n}(m;A_n)<\infty$. For arbitrary lists the increasing-cover condition is treated in the corollary below.

**Theorem A (literal).** For a fixed defining list $(p_n)$, diagonal-cover monotonicity holds if and only if at least one $p_n$ admits the finite estimate
$$
 \sum_i p_n(x_i)
  \le C\sup_{|\alpha_i|\le1}q\Big(\sum_i\alpha_i x_i\Big)
 \quad\text{for all finite tuples in }X,                    \tag{1}
$$
for some continuous seminorm $q\ge p_n$ and $C<\infty$, where scalars are taken in the field of $X$. This is equivalently that the canonical Banach completion map for $q$ to that for $p_n$ is absolutely 1-summing. If the list is increasing, it suffices to test $p_1$, since goodness in (1) descends to a smaller seminorm. If one seminorm satisfies (1), all measures have a diagonal cover, independently of their ranges.

In particular **the literal assertion is false**. On real or complex $X=\ell_2$ take the defining *norms*
$$
 p_1(x)=\sum_{j\ge1}2^{-j}|x_j|,\qquad
 p_n(x)=\lVert x\rVert_2\quad(n\ge2).
$$
For a finite tuple, each coordinate sum $\sum_i|(x_i)_j|$ is at most the right supremum for $q=\lVert\cdot\rVert_2$ (choose phases aligned in this coordinate). Weights sum to one, so $p_1$ satisfies (1) with $C=1$, while $X$ is an infinite-dimensional Banach space and not nuclear. On the same space with the defining list constantly $\lVert\cdot\rVert_2$, the tuple $e_1,\ldots,e_N$ has left side $N$ and right side $O(\sqrt N)$ for every continuous $q$, so this different defining list fails monotonicity. Thus invariance under the choice of defining list cannot be presumed. Requiring the diagonal monotonicity property **for every defining list** is equivalent to nuclearity: in a nonnuclear space take a seminorm failing (1) and add it to every defining seminorm by taking maxima; now no member of that list satisfies (1). Requiring the property for at least one defining list is uninformative: one can prepend an absolute value of a continuous scalar functional (or the zero seminorm).

**Theorem B (intrinsic).** Under the common finite-variation-cover definition, monotonicity holds if and only if $X$ is nuclear. Thus the answer is affirmative if the intended meaning of the printed diagonal is an increasing cover with an increasing defining list, or the intrinsic notion.

## 1. Finite tuple estimate and nuclearity

Call $p$ good if (1) holds for some $q\ge p,C$, and bad otherwise. Hahn–Banach gives $\sup_{|\alpha_i|\le1}q(\sum_i\alpha_i x_i)=\sup_{|\ell|\le q}\sum_i|\ell(x_i)|$, and the finite-tuple inequality passes to Banach completions by density. For a countably additive vector measure, its image under the canonical map into any Banach completion has bounded range by uniform boundedness applied to its scalar evaluations. Consequently
$$
 \sup_{\mathcal P,\,|\alpha_E|\le1} q\Big(\sum_{E\in\mathcal P}\alpha_E m(E)\Big)
 \le4\sup_{B\in\Sigma}q(m(B))<\infty.
 \tag{2}
$$
The real bound uses the positive and negative variations of each norm-one scalar evaluation (factor two); split real and imaginary parts for the complex bound. Thus every good $p$ has $V_p(m;\Omega)<\infty$ for every countably additive $m$.

If each defining seminorm is good, every $X$-valued vector measure has bounded variation in each seminorm, so $X$ is nuclear by [Duchoň (1988), Theorem 2 and its sequentially complete proof, p. 81](https://dml.cz/bitstream/handle/10338.dmlcz/130929/MathSlov_38-1988-1_9.pdf#page=4). His proof only needs measures on the entire power set of $\mathbb N$: an unconditionally summable series must be absolutely summable in every seminorm, giving the nuclearity criterion for a metrizable space. Conversely, if $X$ is nuclear, by the standard definition each $p$ admits $q\ge p$ such that the associated Banach completion map is nuclear. Its defining absolutely summable rank-one representation gives (1) by the triangle inequality and the dual expression for the right side. 

## 2. A single exact range-inclusion pair for a list of bad seminorms

**Proposition.** Given a nonempty countable collection $\mathcal P_0$ of bad seminorms, there are countably additive $X$-valued measures $\mu,\nu$ such that:
1. $\operatorname{rg}\mu\subseteq\operatorname{rg}\nu$, exactly, before taking any closures.
2. $\nu$ has a common finite-variation cover.
3. On $\mu$'s domain, there is a probability $P$ such that $V_p(\mu;B)=\infty$ for every $p\in\mathcal P_0$ and measurable $B$ with $P(B)>0$.

**Construction.** Choose a target sequence $r_n\in\mathcal P_0$ visiting each member infinitely often. Let $q_n=\max(p_1,\ldots,p_n,r_1,\ldots,r_n)$. At stage $n$, let $D_i$ denote the number of cells of the already chosen simple function $f_i$ on $[0,1)$, put
$$
 \varepsilon_n=\frac{2^{-n}}{1+\sum_{i<n}D_i},
 \qquad
 M_n=n+\sum_{i<n}\sup_t r_n(f_i(t)).
$$
Both are fixed before choosing $f_n$. Since $r_n$ is bad, choose a finite tuple $x_{n,i}$ with each $r_n(x_{n,i})>0$, $\sum_i r_n(x_{n,i})=M_n$, and $\sup_{|\alpha_i|\le1}q_n(\sum_i\alpha_i x_{n,i})\le\varepsilon_n$. This follows by applying failure of (1) at $C=M_n/\varepsilon_n$, deleting any zero-$r_n$ terms (which cannot increase the right side), and rescaling.

Partition $[0,1)$ into paired intervals $I_{n,i}^+,I_{n,i}^-$ for each tuple entry, both of length $\ell_{n,i}=r_n(x_{n,i})/(2M_n)$. Put $f_n=\pm M_n x_{n,i}/r_n(x_{n,i})$ on the two cells. Hence $r_n(f_n)=M_n$ everywhere and the mean of $f_n$ is zero. For any scalar measurable $h$ with $|h|\le1$,
$$
 q_n\Big(\int_0^1 h f_n\Big)\le\varepsilon_n,                \tag{3}
$$
because each coefficient of $x_{n,i}$ is half the difference of the two averages of $h$ on the paired cells. Here and below every integral involving one $f_n$ is a finite sum; there is no claim that $\sum_n f_n(t_n)$ converges pointwise or is an integrable density.

Let $P$ be product Lebesgue measure on $[0,1)^{\mathbb N}$ with its product sigma-algebra. On this domain and on the disjoint union $\bigsqcup_{n\ge1}[0,1)$, respectively, set
$$
 \mu(B)=\sum_{n\ge1}\int_B f_n(t_n)\,dP(t),\qquad
 \nu(A)=\sum_{n\ge1}\int_{A_n}f_n(t)\,dt ,
$$
where $A_n$ denotes the $n$-th slice. For the $n$-th summand of $\mu$, take the coefficient on each cell to be $P(B\cap\{t_n\in I_{n,i}^\pm\})/\ell_{n,i}\in[0,1]$. This represents the summand as $\int h_nf_n$ for a simple $0\le h_n\le1$, so (3) bounds both $n$-th summands by $\varepsilon_n$ in $q_n$. The tails converge uniformly over all measurable sets in every defining seminorm; completeness gives both vector-valued limits. Countable additivity follows from finite additivity and continuity from above at the empty set: first make the tail uniformly small, then use countable additivity of the finitely many simple-function measures. Each slice of $\nu$ has finite variation in every seminorm, giving the common cover.

For exact range inclusion, given $B$ choose within each $I_{n,i}^\pm$ an initial subinterval of length $P(B\cap\{t_n\in I_{n,i}^\pm\})$. The union defines a slice $A_n$. Its vector integral of $f_n$ is exactly the $n$-th summand of $\mu(B)$, so $\nu(A)=\mu(B)$. If proper inclusion is desired, append one atom to $\nu$ with value $v$ outside the bounded range of $\mu$, without affecting the cover. Such a $v$ is obtained by scaling any vector on which a continuous seminorm is nonzero, since $\mu$'s range is bounded in every seminorm by the same uniform-tail argument.

**Nowhere finite variation.** Fix a measurable $B$ of positive $P$-measure, a tested $p\in\mathcal P_0$, and a number $0<\eta<P(B)/6$. Approximate $B$ once by a measurable cylinder $B_0$ depending on coordinates at most $k$, with $P(B\triangle B_0)<\eta$: the union of those finite-coordinate sigma-algebras is an algebra generating the product and is dense for the symmetric-difference metric. This last fact follows, for example, since metric approximability by the algebra is preserved under complementation and finite unions, and under countable unions by approximating first a finite union in the probability space.

Take any $n>k$ with $r_n=p$, denote $C_i^\pm=\{t_n\in I_{n,i}^\pm\}$, and put $W_i^\pm=\mu(B_0\cap C_i^\pm)$. For a summand indexed $j\ne n$, independence of the $n$-th coordinate from all coordinates used by $B_0$ and by $f_j(t_j)$ gives the same contribution to $W_i^+$ and to $W_i^-$, because the two cells have the same length. This also follows by noting that $j>k,\ j\ne n$ terms vanish by their mean zero. For $j=n$, the difference equals $P(B_0)x_{n,i}$. Taking differences of the convergent vector series, not differences of hypothetical pointwise densities, gives
$$
 \sum_i p(W_i^+-W_i^-)=P(B_0)\sum_i p(x_{n,i})=M_nP(B_0).
$$
The partition of $B$ by the $D_n$ cells yields
$$
 \begin{aligned}
 V_p(\mu; B)&\ge
   \sum_i p(\mu(B\cap C_i^+)-\mu(B\cap C_i^-))\\
 &\ge M_nP(B_0)
    -\sum_{C\in\{C_i^\pm\}}p\big(\mu(B\cap C)-\mu(B_0\cap C)\big).
 \end{aligned}
$$
For $j\le n$, its total error summed over all cells is at most $\sup_t p(f_j(t))P(B\triangle B_0)$, by integrating the finite simple density on the disjoint restrictions of this difference. Summed over all $j\le n$ it is $\le2M_n\eta$, since $p=r_n$, the $n$-th height equals $M_n$, and the definition of $M_n$ budgets all earlier heights. For $j>n$, $q_j\ge p$, so each cell's error is at most $2\varepsilon_j$ by (3); consequently the total tail error is
$$
 2D_n\sum_{j>n}\varepsilon_j
   \le \frac{2D_n}{1+D_n}\sum_{j>n}2^{-j}<2^{1-n}.
$$
Combining,
$V_p(\mu;B)\ge M_n(P(B)-3\eta)-2^{1-n}>M_nP(B)/2-2^{1-n}$.
Let $n$ increase along the chosen subsequence; $M_n\ge n$. This proves the proposition, with one approximating cylinder independent of all those $n$.

## 3. Deductions

For Theorem A, one good seminorm trivializes the printed diagonal cover: assign the whole domain to that index and empty sets to the others. If none is good, apply the proposition to the whole list. Then any proposed diagonal cover of $\mu$ consists only of $P$-null sets, impossible. Theorem B follows similarly with one bad defining seminorm in a nonnuclear space; $\mu$ cannot have a common cover or even a $\sigma$-finite variation for that seminorm. Nuclearity gives bounded variation for every measure in all seminorms, either by the estimates above or Duchoň's corollary.

**Corollary.** For an arbitrary fixed defining list, monotonicity for increasing diagonal covers holds exactly when only finitely many entries are bad in (1). Indeed, with finitely many bad entries, take the cover sets empty through the final such index and take the whole domain thereafter. With infinitely many bad entries, the proposition applied to those seminorms forces the cover sets at those indices to be null. If the sets increase, this forces every set in the cover to be null. For an increasing list of defining seminorms, once one entry is bad, all subsequent entries are bad; the corollary therefore reduces to the intrinsic nuclearity characterization.

## Related Work

[Duchoň (1988), Theorem 2](https://dml.cz/bitstream/handle/10338.dmlcz/130929/MathSlov_38-1988-1_9.pdf#page=4) gives the criterion for nuclearity by bounded variation of all vector measures. [Rodríguez-Piazza (1995), Theorem 3.3](https://bibliotekanauki.pl/articles/1289923.pdf#page=8) solves the Banach-space range-inclusion problem using a product measure and a disjoint sum together with bounded projections onto blocks. The proof here retains the product and disjoint sum for exact range inclusion, but uses opposite paired cells to isolate coordinates without projections. A single pair then witnesses failure simultaneously for countably many prescribed seminorms.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument and drafted this note. No Lean formalization is claimed.

## AI Reviewers

A separate OpenAI Dot review checked the definition comparison, exact range inclusion, coordinate cancellation, and variation error bounds.
