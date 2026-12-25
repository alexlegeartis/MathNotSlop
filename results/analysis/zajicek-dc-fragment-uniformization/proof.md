# Countable uniformization of delta-convex fragments (1993)

## The historical question

Zajíček (Zajíček 1993, 184) asks

> *"whether each $\delta$-convex fragment of dimension $n>1$ can be covered by countably many of uniformly Lipschitz $\delta$-convex fragments of dimension $n$."*
>
> [Original question, 1993](https://dml.cz/bitstream/handle/10338.dmlcz/702007/ActaCarolinae_034-1993-2_22.pdf#page=7)

In the notation of his Definitions 1--2, the fragment is a graph $$E=\{w+\phi(w):w\in M\}\subset W\oplus Z=X,$$ where $W$ has dimension $n$, $Z$ is closed, $\phi:M\to Z$ is Lipschitz and there is a Lipschitz convex controller $f:W\to\mathbb R$. For each unit dual vector $\xi\in Z^*$, the scalar trace $f+\xi\phi$ on $M$ has a continuous convex extension to $W$. Uniform Lipschitzness means that one controller can be chosen so that the extensions have a common Lipschitz bound for every unit dual vector.

::: theorem
**Theorem 1**. *Every such fragment restricted to a bounded piece of $M$ is uniformly Lipschitz. Hence every finite-dimensional fragment admits a countable covering of this kind.*
:::

::: proof
*Proof.* Let $B\subset M$ be nonempty and bounded. For positive integer $k$, let $C_k$ be the set of all $\xi$ in the closed unit ball of $Z^*$ such that both scalar traces $f+\xi\phi$, $f-\xi\phi$ on $B$ have global convex $k$-Lipschitz extensions on $W$. For every $\xi$ in that dual ball, the original extensions for unit dual vectors and convex combinations with $f$ give continuous convex extensions for both traces. A continuous convex function on the finite-dimensional $W$ is Lipschitz on each bounded ball. Taking its supporting affine functions at the points of $B$, the slopes are bounded by a Lipschitz constant on a slightly larger ball. Their supremum is finite, convex, globally Lipschitz and agrees with the trace on $B$: every support is a global minorant and at each point one support attains the value. Thus $\bigcup_{k\ge1}C_k$ is the whole dual unit ball. Each $C_k$ is symmetric by interchanging the signs, and convex by taking convex combinations of the extensions. It is norm closed. Indeed if $\xi_j\to\xi$ with $\xi_j\in C_k$, choose corresponding witnesses $p_j^\pm$. They are uniformly bounded at a fixed point of $B$, hence on bounded subsets by their common Lipschitz constant. A diagonal subsequence on a countable dense subset of $W$ converges pointwise everywhere (locally uniformly), to finite convex $k$-Lipschitz functions with the correct traces for $\xi$. The complete metric dual ball is a countable union of closed sets. By Baire one $C_k$ has nonempty relative interior, which contains a full norm ball $B(\xi_0,r)$ for some $r>0$ (move a relative interior point slightly toward zero if necessary). The trivial zero-dimensional dual case is immediate. Symmetry gives $B(-\xi_0,r)\subset C_k$; convexity gives $B(0,r)\subset C_k$. Choose $0<s<\min(r,1)$. For every unit $\xi$, use a witness $p^+_{s\xi}$ for $s\xi\in C_k$. Then $$\widetilde f=f/s,\qquad \widetilde g_\xi=p^+_{s\xi}/s$$ are convex, globally Lipschitz, with $\widetilde g_\xi=\widetilde f+\xi\phi$ on $B$. The Lipschitz constants of the scalar extensions are all at most $k/s$. This is precisely uniformity with the same graph map restricted to $B$. Finally use the bounded pieces $M\cap\{\|w\|\le m\}$, $m=1,2,\ldots$. ◻
:::

## Consequence for singular sets

The main theorem of (Zajíček 1993, 182), with separable $X^*$, characterizes the sets contained in the codimension-$n$ singular locus of a convex function by countable coverings by uniformly Lipschitz DC fragments. The theorem just proved permits replacing uniform fragments by ordinary DC fragments, with the same hypotheses: the reverse implication is immediate and every ordinary fragment is a countable union of uniform ones.

## Related work

The Baire and scalarization mechanism for local Lipschitzness of DC mappings on open convex sets appears in related work (Veselý and Zajíček 2007); extensions on convex sets and subspaces are treated in (Veselý and Zajíček 2010). Here the relevant extra step is uniform global convex trace extensions over bounded arbitrary base subsets. The first p. 184 question about fitting one fragment into a single full DC surface is different and not resolved here. No absolute priority claim is made.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including bounded supporting slopes, closed convex symmetric dual sets, Baire argument and rescaling the common controller. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-vz06 .csl-entry}
Veselý, Libor, and Luděk Zajíček. 2007. "[On connections between delta-convex mappings and convex operators]{.nocase}." *Proceedings of the Edinburgh Mathematical Society*. <https://doi.org/10.1017/S0013091505000040>.
:::

::: {#ref-vz10 .csl-entry}
---------. 2010. "[On extensions of d.c. functions and convex functions]{.nocase}." *Journal of Convex Analysis*. <https://arxiv.org/abs/0810.1433>.
:::

::: {#ref-z .csl-entry}
Zajíček, Luděk. 1993. "[A note on singular points of convex functions in Banach spaces]{.nocase}." *Acta Universitatis Carolinae. Mathematica Et Physica* 34 (2): 179--85. <https://dml.cz/handle/10338.dmlcz/702007>.
:::
:::
