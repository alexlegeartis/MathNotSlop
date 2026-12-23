# Original question

Banakh, Cauty, and Zarichnyi ask in Question 1064 (Banakh, Cauty, and Zarichnyi 2007), on p. 20 of the linked manuscript:

> What is the Borel type of the subspace of the Gromov-Hausdorff hyperspace consisting of all compact metric spaces of dimension $\le n$? *Banakh, Cauty, and Zarichnyi, Question 1064, manuscript p. 20 (Banakh, Cauty, and Zarichnyi 2007).*



**Theorem 1**. *Let $\mathcal M$ denote the Gromov–Hausdorff space of isometry classes of nonempty compact metric spaces. For every integer $n\ge0$, $$D_n=\{K\in\mathcal M:\dim K\le n\}$$ is dense and $\Pi^0_2$-complete under continuous reductions from zero-dimensional Polish spaces. For every nonempty open $V\subset\mathcal M$, $V\cap D_n$ is not $F_\sigma$ in $V$.*





*Proof.* *The upper bound.* By the Lebesgue number lemma, $\dim K\le n$ exactly when for each $\varepsilon>0$ there is a finite relatively open cover of $K$ with mesh strictly less than $\varepsilon$ and multiplicity at most $n+1$. Fix such a cover for one $\varepsilon$ and take a compact shrink $K_i$ still covering $K$, dropping empty sets; this exists by the finite-cover shrinking lemma for compact metric spaces. For each collection $J$ of $n+2$ distinct indices, the function $x\mapsto\max_{i\in J} d_K(x,K_i)$ has strictly positive minimum on $K$, since the $K_i$ for $i\in J$ have empty intersection. Choose $\eta>0$ below half of all these minima (if any), with $\operatorname{diam}K_i+2\eta<\varepsilon$ for each $i$.

If $d_{\mathrm{GH}}(K,Y)<\eta/2$, embed $K$ and $Y$ isometrically in a common metric space at Hausdorff distance less than $\eta/2$. Intersect $Y$ with the open $\eta$-neighborhoods of the $K_i$. These sets cover $Y$ and have mesh less than $\varepsilon$. If some $y$ belonged to $n+2$ of them, a point $x\in K$ within $\eta/2$ of $y$ would be within $3\eta/2$ of each of those $K_i$, contrary to the minimum. Thus the fixed-$\varepsilon$ predicate is open. Intersecting these open predicates for $\varepsilon=1/m$ gives $D_n\in\Pi^0_2$.

*Density and local non-$F_\sigma$.* Finite nets prove density of $D_n$. To show density of its complement, attach a cube of arbitrarily small diameter and dimension $n+1$ to any $K$ at a chosen point, identifying a cube corner with that point. Use the original metrics on the pieces and, across pieces, the sum of the distances to the identified point. The resulting space is close to $K$ and contains the cube as a closed subspace. By monotonicity of covering dimension for closed subspaces it lies outside $D_n$. Hence in each nonempty open $V$, $D_n\cap V$ is comeager but has empty interior. If it were $F_\sigma$ in $V$, each closed piece would be nowhere dense there, contradicting the Baire theorem.

*Completeness.* Let $\mathrm{FIN}$ denote the countable set of binary sequences with finitely many ones, listed without repetitions as $(q_i)_{i\ge1}$. For a binary sequence $x$, let $r_i(x)$ be its common-prefix length with $q_i$, or $\infty$ when $x=q_i$. This is continuous into the one-point compactification of the nonnegative integers. Write $G_r$ for the dyadic grid of step $2^{-r}$ in $[0,1]^{n+1}$ and $G_\infty$ for the full cube. The map $r\mapsto G_r$ is Hausdorff-continuous. With the Euclidean metric set $$K(x)=\{0\}\ \cup\
  \bigcup_{i\ge1}\left(\{2^{-i}\}\times 2^{-i}G_{r_i(x)}\right).$$ Each slice is compact and clopen, and all tails approach the origin uniformly in $x$. This gives compactness and Hausdorff continuity, hence Gromov–Hausdorff continuity. If $x\notin\mathrm{FIN}$, the slices are all finite, and the isolated points and clopen tails give a zero-dimensional basis. If $x\in\mathrm{FIN}$, one slice is a closed $(n+1)$-cube. Therefore $K^{-1}(D_n)=2^{\mathbb N}\setminus\mathrm{FIN}$.

For completeness of the latter set, let $A=\bigcap_{j\ge1}U_j$ be a $G_\delta$ set in a zero-dimensional Polish space. Choose nested countable clopen partitions of shrinking mesh. At stage $k$ put $m_k$ equal to the largest $m\le k$ for which the stage-$k$ cell containing the input lies in $U_1\cap\cdots\cap U_m$; allow $m=0$ and let $m_0=0$. Such partitions exist by refining countable clopen covers, subtracting earlier sets from each set in each cover. The $m_k$ are nondecreasing and diverge exactly on $A$. Output $1$ at the strict increases and $0$ otherwise. Each output coordinate is locally constant, and the output has infinitely many ones exactly on $A$. Compose this map with $K$. ◻



# Related work

Ishiki studies embeddings and paths in dimension strata (Ishiki 2023) and the homeomorphism question for the full hyperspace (Ishiki 2026) (adjacent Q1062), rather than the Borel rank asked in Q1064.

# AI Usage

OpenAI Dot derived the stable-cover and grid-coding arguments.

# AI Reviewers

A separate AI research pass independently checked the original question and proof.





Banakh, Taras, Robert Cauty, and Michael Zarichnyi. 2007. “Open Problems in Infinite-Dimensional Topology.” In *Open Problems in Topology II*, edited by Elliott Pearl, 601–24. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50056-9>.





Ishiki, Yoshito. 2023. “Fractal Dimensions in the Gromov–Hausdorff Space.” *Bulletin of the Polish Academy of Sciences. Mathematics* 71 (2): 147–68. <https://doi.org/10.4064/ba221212-16-11>.





———. 2026. “The Topology of Gromov–Hausdorff Space.” <https://arxiv.org/abs/2609.09639>.




