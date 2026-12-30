# An Exponential Jones Inequality for Finite-Normal Spaces (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For finite $k\geq2$, if $X$ is $k$-normal and $S$ is an infinite dense subset of $X$, then every infinite closed discrete subset $D$ satisfies $2^{|D|}\leq 2^{|S|}$. In particular, a separable $3$-normal $T_1$ space has no closed discrete subset of cardinality continuum, strengthening the 2016 question of Bonanzinga, Stavrova and Staynova. The proof uses a classical family of finite colorings and counts the traces of $k$ separating neighborhoods on $S$. No regularity or additional separation axiom is required.

## Original question

Maddalena Bonanzinga, Dimitrina Stavrova and Petra Staynova, [*Combinatorial separation axioms and cardinal invariants*](https://doi.org/10.1016/j.topol.2015.12.053), *Topology and its Applications* 201 (2016), 441–451, [p. 450, immediately after Example 27 (author-posted typeset manuscript p. 10)](https://www.academia.edu/93718253/Combinatorial_separation_axioms_and_cardinal_invariants), ask:

> Let $X$ be a $T_1$ $3$-normal separable space. Is it true that every closed and discrete subspace of $X$ has cardinality at most $2^\omega$?

Staynova reiterates this question in her 2019 dissertation, [p. 119](https://s3-eu-west-1.amazonaws.com/pstorage-leicester-213265548798/18436700/2019StaynovaPGPhD.pdf#page=120), after Example 7.2.15.

For a finite integer $k\geq2$, a space is $k$-normal if, whenever $F_1,\ldots,F_k$ are pairwise disjoint nonempty closed sets, there exist open sets $U_i\supseteq F_i$ with $\bigcap_{i=1}^k U_i=\varnothing$ (Definition 3 and the convention following Definition 4). The open sets need not be pairwise disjoint. The source gives nonregular $3$-normal $T_1$ spaces (Example 5), so regularity cannot be assumed.

## The exponential inequality

**Theorem.** Let $k\geq2$ be finite, and let $X$ be a $k$-normal space. If $S$ is an infinite dense subset of $X$ and $D$ is an infinite closed discrete subset of $X$, then

$$2^{|D|}\leq 2^{|S|}.$$

We first give the elementary finite-cylinder construction of independent finite-valued functions.

**Lemma.** For every infinite set $D$ of cardinality $\kappa$ and every finite integer $k\geq2$, there is a family of distinct surjections $f_s:D\to\{1,\ldots,k\}$ indexed by $s\in\{0,1\}^{\kappa}$, with the following property: for any pairwise distinct $s_1,\ldots,s_k$, some $d\in D$ satisfies $f_{s_i}(d)=i$ for all $i$.

**Proof.** Index $D$ bijectively by the pairs $(F,h)$ with $F\subseteq\kappa$ finite and $h:\{0,1\}^{F}\to\{1,\ldots,k\}$ arbitrary. There are exactly $\kappa$ pairs, since each finite $F$ allows only finitely many $h$, and there are $\kappa$ singleton subsets. Set

$$f_s(F,h)=h(s|_F).$$

The constant functions $h$ give surjectivity. If $s\ne t$, they differ at some coordinate, so choosing the corresponding singleton $F$ and an $h$ separating their two restrictions shows $f_s\ne f_t$.

For pairwise distinct $s_1,\ldots,s_k$, choose one coordinate distinguishing each pair and let $F$ be the finite set of chosen coordinates. Their restrictions to $F$ are pairwise distinct. Choose $h$ with $h(s_i|_F)=i$ for every $i$, and assign arbitrary values on the remaining strings. The point of $D$ indexed by $(F,h)$ has the required property. $\square$

**Proof of the theorem.** Put $\lambda=|S|$ and $\kappa=|D|$, and let $f_s$ be the family in the lemma. Every subset of $D$ is closed in $X$: it is closed in the discrete subspace $D$, which itself is closed in $X$. For each $s$, the $k$ fibers $F_{s,i}=f_s^{-1}(i)$ are nonempty and pairwise disjoint closed sets. By $k$-normality choose open $U_{s,i}\supseteq F_{s,i}$ with $\bigcap_{i=1}^k U_{s,i}=\varnothing$.

Consider the ordered records

$$T_s=(U_{s,1}\cap S,\ldots,U_{s,k}\cap S).$$

At most $(2^\lambda)^k=2^\lambda$ distinct records occur. Suppose that $k$ distinct $s_1,\ldots,s_k$ shared a record $(A_1,\ldots,A_k)$. The lemma supplies a point $d$ with $f_{s_i}(d)=i$ for each $i$. Thus $\bigcap_{i=1}^k U_{s_i,i}$ is a nonempty open set (it contains $d$). Density of $S$ implies that this intersection meets $S$. But

$$S\cap\bigcap_{i=1}^k U_{s_i,i}
=\bigcap_{i=1}^k A_i=\varnothing,$$

because the $A_i$ are the traces belonging to any one of the chosen records, whose neighborhoods have empty total intersection. This contradiction shows that each record has multiplicity at most $k-1$. Consequently,

$$2^\kappa\leq(k-1)2^\lambda=2^\lambda,$$

as claimed. $\square$

For the original question, if $X$ is infinite and separable, take $S$ countably infinite (enlarge a finite dense subset if necessary). If an infinite closed discrete $D$ had $|D|\geq 2^{\aleph_0}$, then the theorem and Cantor's inequality would give

$$2^{\aleph_0}\geq 2^{|D|}\geq 2^{2^{\aleph_0}}>2^{\aleph_0}.$$

Thus every closed discrete subset has cardinality strictly less than the continuum. Finite $D$ or finite $X$ satisfies this conclusion immediately.

## Related work and scope

For $k=2$ the theorem recovers the classical Jones cardinal inequality; see Ryszard Engelking, *General Topology*, revised and completed edition, Heldermann, 1989, Corollary 2.1.10. The finite-coloring lemma is standard independent-family mathematics, closely related to Engelking–Karłowicz, [*Some theorems of set theory and their topological consequences*](https://doi.org/10.4064/fm-57-3-275-285), *Fundamenta Mathematicae* 57 (1965), 275–285, Theorem 3, and to the Hewitt–Marczewski–Pondiczery product-density theorem (used in Dolecki et al., Theorem 2.5). The additional argument here uses the common trace record of several different colorings rather than pairwise separation of open sets.

The closest cardinal-threshold predecessor is S. Dolecki, T. Nogura, R. Peirone and G. M. Reed, [*Non-normality numbers*](https://topology.nipissingu.ca/tp/reprints/v27/tp27110.pdf#page=10), *Topology Proceedings* 27(1) (2003), 111–123, Theorem 3.5 and Corollary 3.6, also cited by the original authors. They prove that a regular space of density $\lambda$ with a closed discrete subset of cardinality $2^\lambda$ has attained non-normality at least $2^\lambda$. Their proof can be adapted to give the strict threshold even for a $k$-normal space with finite $k$ without regularity. Indeed, if $|D|\geq2^\lambda$, remove $S\cap D$ and choose $D_0\subseteq D\setminus S$ of size $2^\lambda$. For each $d\in D_0$, choose an ultrafilter $p_d$ on the discrete set $S$ containing every neighborhood trace of $d$. Such ultrafilters exist by density. Each fiber of $d\mapsto p_d$ has size at most $k-1$, since $k$ points with the same ultrafilter could not have open neighborhoods with empty total intersection. Choose $2^\lambda$ representatives with distinct ultrafilters. In the refinement where $S$ is discrete and the representatives have their respective ultrafilter neighborhoods, their union with $S$ is a subspace of $\beta S$; the representatives remain closed discrete since this topology refines the original subspace topology. Apply the earlier condensation-point construction to these representatives: there are $2^\lambda$ disjoint subsets each accumulating at a common point of $\beta S$. Any open neighborhood of one of these subsets in $X$ has trace $A$ on $S$ such that the clopen set of ultrafilters containing $A$ contains the corresponding subset and hence the common point. In particular any $k$ such neighborhoods intersect on $S$, contrary to $k$-normality. The cardinal-threshold conclusion is therefore closely connected to their earlier proof; the exponential comparison $2^{|D|}\leq 2^\lambda$ for arbitrary $D$, including $|D|<2^\lambda$, is not obtained by that threshold argument.

Bonanzinga, Stavrova and Staynova, [*Separation and cardinality – some new results and old questions*](https://doi.org/10.1016/j.topol.2017.02.007), *Topology and its Applications* 221 (2017), 556–569, [Section 3](https://www.academia.edu/93723185/Separation_and_cardinality_some_new_results_and_old_questions), asks related questions about products, normality numbers and cardinality under weak Lindelöfness and first countability. Fortunata Aurora Basile, Maddalena Bonanzinga, Nathan Carlson and Jack Porter, [*Absolutes and n-H-closed spaces*](https://doi.org/10.1478/AAPP.992A1), *Atti della Accademia Peloritana dei Pericolanti* 99(2) (2021), A1, [Proposition 36 and Theorem 39](https://riviste.unime.it/index.php/AAPP/en/article/download/AAPP.992A1/AAPP992A1#page=13), also use finite-fiber counting in a cardinality estimate for $n$-Hausdorff spaces, rather than a closed-discrete exponential inequality from finite normality. Staynova's dissertation, [*The Two-Faced God Janus or What Does n-Hausdorfness Have to Do With Dynamics and Topology?*](https://s3-eu-west-1.amazonaws.com/pstorage-leicester-213265548798/18436700/2019StaynovaPGPhD.pdf) (University of Leicester, 2019), p. 119, reiterates the original question.

The result is for finite $k$ only. The $\omega$-normal construction in Example 28 of the original paper admits a closed discrete subset larger than the continuum. No assertion concerning unattained suprema of closed-discrete cardinalities or an infinite normal number is made.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof and original statement and examined the closest prior results within the stated scope.
