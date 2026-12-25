# Nonvanishing cascades of a stationary sigma-finite memory chain (2020)

[Full typeset proof and bibliography](note.pdf) · [Source](note.tex) · [References](refs.bib)
## Original question
Cénac, Chauvin, Noûs, Paccaut and Pouyanne ask whether, for a stable probabilised context tree, an invariant $\sigma$-finite measure forces all cascades to vanish in the limit (ccnpp2020, Conjecture 5.3, p. 39); the published version is Conjecture 4.3, p. 2038 (ccnpp2021). We answer this question in the negative even under the preprint's stronger convention that the positive nonzero invariant measure be finite on every finite-context cylinder and on every infinite context.

> Then, for every $\alpha s\in\mathcal S$, the sequence $(\kappa_{\alpha s}(n))_n$ tends to 0 when $n$ tends to infinity
>
> [Cénac et al. (2020), Conjecture 5.3, p. 39](https://pouyanne.perso.math.cnrs.fr/ccnppArxivAvr20.pdf#page=39)

## Tree and cascades
We use the left comb of left combs from (ccnpp2021, Remark 3.17). The internal finite words over $\{0,1\}$ have at most one $1$. Its finite contexts are
$$
 c_{p,q}=0^p10^q1,\qquad p,q\in\mathbb N_0,
$$
and its infinite contexts are $0^\infty$ and $0^p10^\infty$. The tree is stable under deletion of the first letter. The longest internal suffix of $c_{p,q}$ is $0^q1$, so its $\alpha$-LIS (the longest internal suffix preceded by one letter) is $10^q1$.

Define matrices indexed by $q,j\geq0$ and positive constants by
$$
 A_{qj}=\begin{cases}2^{-(q-j+1)},&q\geq j,\\0,&q<j,\end{cases}
 \quad a_q=2^{-q-1},\qquad
 B_{qj}=(1-a_q)\mathbf1_{q=j}+a_q a_j,\qquad Q=\tfrac12(A+B).
$$
Each column of $A$ sums to one and its row $q$ sums to $1-2^{-q-1}$. The matrix $B$ is strictly positive and doubly stochastic, since $\sum_q a_q=1$. Hence $Q$ is strictly positive, its columns sum to one, and its row $q$ sums to $1-2^{-q-2}$.

Put $C(q,p)=1-\sum_{j=0}^{p-1}Q_{qj}$ (the empty sum is zero), and assign the finite-context probabilities
$$
 q_{c_{p,q}}(0)=\frac{C(q,p+1)}{C(q,p)},\qquad
 q_{c_{p,q}}(1)=\frac{Q_{qp}}{C(q,p)}.
$$
At every infinite context assign the fair Bernoulli probabilities. Since $C(q,p)$ decreases strictly to $2^{-q-2}>0$, both probabilities are strictly positive and sum to one. The cascade of $c_{p,q}$ in the notation of (ccnpp2021) is the telescoping product
$$
 \operatorname{casc}(c_{p,q})
 =\prod_{j=0}^{p-1}q_{c_{j,q}}(0)=C(q,p).
$$
This is the only context with its $\alpha$-LIS and length. Thus, with the original length grading,
$$
 \kappa_{10^q1}(p+1)=C(q,p)\ \longrightarrow\ 2^{-q-2}>0
 \qquad(q\geq0).
$$
The source's cascade matrix is precisely the constructed $Q$, since
$\operatorname{casc}(1c_{p,q})=C(q,p)q_{c_{p,q}}(1)=Q_{qp}$, as in the parametrisation in Remark 3.17. In particular no row of $Q$ sums to one.

## Invariant measure on infinite pasts
Let $E=\mathbb N_0^2$ be the set of finite context states. By prepending a letter, the context chain has transition probabilities
$$
 P((p,q),(p+1,q))=\frac{C(q,p+1)}{C(q,p)},\qquad
 P((p,q),(0,p))=\frac{Q_{qp}}{C(q,p)}.
$$
The mass $\mu(p,q)=C(q,p)$ is invariant: for $p>0$ the unique predecessor is $(p-1,q)$, providing incoming mass $C(q,p)$; for $(0,p)$ the incoming mass is $\sum_qQ_{qp}=1=C(p,0)$. Every state has positive finite mass, and total mass is infinite.

We now lift the context-chain invariant measure to a measure on the actual right-infinite pasts. Define the reversed transition kernel
$$
 R(i,j)=\frac{\mu(j)P(j,i)}{\mu(i)}.
$$
This is stochastic by invariance of $\mu$. It moves from $(p,q)$ to $(p-1,q)$ deterministically if $p>0$; from $(0,p)$ it moves to $(p,q)$ with probability $Q_{qp}$. For each initial state $i_0$ let this kernel generate a backward trajectory $(i_0,i_{-1},i_{-2},\ldots)$; multiply its law by $\mu(i_0)$ and sum over all initial states. This gives a $\sigma$-finite measure $\mathcal M$ on backward trajectories with finite mass $\mu(i_0)$ for each initial-state fiber.

The forward update chooses $i_1$ according to $P(i_0,\cdot)$ and shifts the time origin to 1. It preserves $\mathcal M$: for a finite block $(j_0,j_{-1},\dots,j_{-m})$ with $m\geq1$, its original mass is
$$
 \mu(j_0)\prod_{\ell=1}^{m}R(j_{-\ell+1},j_{-\ell}).
$$
Under one update its mass is
$$
 P(j_{-1},j_0)\mu(j_{-1})
       \prod_{\ell=2}^{m}R(j_{-\ell+1},j_{-\ell}),
$$
which equals the original mass by the definition of $R$. For $m=0$ equality is $\mu P=\mu$. Equality on cylinders extends on each finite initial-state fiber and then on their countable union.

Map a backward trajectory to a right-infinite word by emitting $1$ whenever its current state's first coordinate is zero, and $0$ otherwise. Starting at $(p,q)$, the reversed path first emits $p$ zeros and a $1$, then moves to $(q,r)$ for some finite $r$, and emits $q$ zeros and a $1$; the argument repeats indefinitely. Thus the word has infinitely many ones and its context is exactly $c_{p,q}$. The pushforward $\nu$ of $\mathcal M$ has mass $C(q,p)$ on each finite-context cylinder and mass zero on every infinite context. These countably many cylinders and singleton contexts partition the past space, so $\nu$ is nonzero and $\sigma$-finite in the stronger sense used by the source.

Finally the forward state transition emits $0$ in going to $(p+1,q)$ and $1$ in going to $(0,p)$, with precisely the given context probabilities. The projected forward update is therefore the original VLMC transition (prepending the emitted symbol). Invariance of $\mathcal M$ proves invariance of $\nu$ for that kernel.

**Theorem.**
There is a stable non-null probabilised context tree with an invariant $\sigma$-finite VLMC measure finite and positive on every finite-context cylinder, but every cascade sequence has a strictly positive limit. In particular Conjecture 4.3 of (ccnpp2021) (Conjecture 5.3 of (ccnpp2020)) is false.

## Related Work
The construction uses the original authors' context tree and cascade parametrisation. The essential new feature is the column-stochastic, row-substochastic positive matrix and the invariant infinite-past lift. The adjoining geometric-convergence conjecture and right-eigenvector question are not addressed here.

## AI Usage
OpenAI Dot developed the explicit matrix counterexample, cascade calculation, and reverse-chain construction of the invariant measure.

## AI Reviewers
A separate OpenAI Dot review checked the exact primary question, row and column sums, the cascade indices, the invariant context-chain masses, and the lift from finite context states to infinite pasts.
