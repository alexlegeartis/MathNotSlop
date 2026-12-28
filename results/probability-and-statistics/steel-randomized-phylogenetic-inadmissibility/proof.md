# Finite-sample inadmissibility of randomized maximum parsimony and maximum likelihood (2006)

## Abstract

On four labelled leaves, changing the probabilities of tied trees on just six alignments improves the probability of correct reconstruction. The same construction works for maximum parsimony from two sites onwards and for profile maximum likelihood from four sites onwards. A difference of two pattern probabilities isolates the chance that a specified pair of leaves is connected by copying edges and both other leaves are separate.

## Steel's questions

For a method $M$, write $R_M(T,\lambda)$ for the probability that it returns the true topology $T$ from $k$ independent sites with common branch lengths $\lambda$. In Steel's terminology, $M$ is inadmissible if some method $M'$ satisfies

$$
 R_{M'}(T,\lambda)\ge R_M(T,\lambda)
$$

for every fully resolved tree and every positive finite branch vector, with strict inequality for at least one such pair.

> Prove (or disprove) the following conjectures.
>
> - Maximum Parsimony is inadmissible
> - Maximum Likelihood is inadmissible
>
> Mike Steel, [*Inadmissibility conjectures*, 15 March 2006, p. 1, both conjectures](https://web.archive.org/web/20250801id_/https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjecture2.pdf).

We use Steel's four-state Jukes–Cantor model. The root state is uniform. Independently on each edge of length $\lambda>0$, copy the parent state with probability $e^{-\lambda}$ and otherwise draw a fresh uniform state. This choice of length units allows every copy probability in $(0,1)$.

Maximum parsimony (MP) minimizes the sum over sites of the fewest edge changes in an extension to the internal vertices. Profile maximum likelihood (ML) maximizes over topologies the supremum of the sample likelihood over positive finite fitted lengths, using one vector for all sites. Steel leaves ties unspecified. We allow any rule giving positive probability to every optimizing topology and zero to every other topology. This includes uniform ties and allows dependence on site order.

**Theorem 1.** On four labelled leaves every such MP rule is inadmissible for each $k\ge2$, and every such profile ML rule is inadmissible for each $k\ge4$. The rival has the same full support. For every positive finite branch vector it improves strictly on $A=12|34$ and $B=13|24$, with equality on $C=14|23$.

These are all the fully resolved unrooted quartets. A method defined for other leaf sets and sample sizes may be left unchanged there. We make no assertion for deterministic ties or about the smallest possible sample sizes.

## A contrast on five patterns

Write $p_S$ for the one-site probability of the specified pattern $S$ in leaf order $1,2,3,4$. Use

$$
 D=0123,\quad X=0023,\quad Y=0122,\quad Z=0103,\quad W=0121.
$$

The equal pairs in $X,Y,Z,W$ are respectively $12,34,13,24$. We will show that

$$
 H=(p_X-p_D)(p_Y-p_D)-(p_Z-p_D)(p_W-p_D)\qquad (1)
$$

is strictly positive on $A$ and strictly negative on $B$.

Delete each edge on which a fresh state is drawn. Conditional on the surviving forest, the components receive independent uniform states. Let $d$ be the probability that the four leaves lie in separate components, and $w_{ij}$ the probability that $i,j$ form the only connected pair of leaves. For any of our patterns $S$ with equal pair $ij$, the only possible leaf partitions are the four singletons and the one with just that pair. Hence

$$
 256p_D=d,\qquad 256p_S=d+4w_{ij}.\qquad (2)
$$

Indeed the prescribed states have conditional probability $4^{-4}$ for four components containing leaves and $4^{-3}$ for three.

On $A$ let $a_i$ be the copy probability at leaf $i$ and $e$ that of the central edge. Conditioning on that edge gives

$$
\begin{aligned}
 w_{12}&=a_1a_2\big[(1-e)(1-a_3a_4)+e(1-a_3)(1-a_4)\big],\\
 w_{13}&=e a_1a_3(1-a_2)(1-a_4).
\end{aligned}
$$

For $w_{12}$, a deleted central edge requires only that leaves 3 and 4 be disconnected. If the central edge survives, both their pendant edges must be deleted. For $w_{13}$ the entire path must survive and the two remaining leaves must be cut off. Applying the same argument to the complementary pairs gives

$$
 w_{12}w_{34}>e^2\prod_{i=1}^4 a_i(1-a_i)=w_{13}w_{24}.
$$

The strict inequality follows by dropping the positive terms with factor $1-e$. By (2), $4096H=w_{12}w_{34}-w_{13}w_{24}$. Since only the equal pairs matter in (2), interchanging leaves 2 and 3 proves the opposite sign on $B$.

## Six tied alignments

Let $m=k-2$. Define a statistic $h$ on ordered samples by the table below when the last $m$ sites are all $D$. Set $h=0$ in every other case.

| $h$ | First two sites |
|:---:|:---|
| $+1$ | $(X,Y)$, $(Z,D)$, $(D,W)$ |
| $-1$ | $(Z,W)$, $(X,D)$, $(D,Y)$ |

Every topology has site score three on $D$ and two on each of $X,Y,Z,W$. In fact, $r$ distinct states require at least $r-1$ changes, since cutting the changed edges leaves monochromatic components. Giving both internal vertices the repeated state, or any leaf state for $D$, attains this bound. Thus all three trees tie for MP on the six samples.

For ML, fix an arbitrary topology and any fitted lengths. For $(U,V)=(X,Y)$ or $(Z,W)$, write $u=256p_U$ and $v=256p_V$. The two events specifying a single connected pair and the event of four separate leaves are disjoint. By (2),

$$
 d\le u,\qquad d\le v,\qquad 2d+u+v\le4.
$$

Replacing either pattern by $D$ preserves these inequalities. When $m\ge2$, the arithmetic–geometric mean inequality on $d,d,u,v$ gives

$$
 d^m u v \le d^2 u v \le \left(\frac{2d+u+v}{4}\right)^4\le1.
$$

The left side is the likelihood multiplied by $256^k$. Thus every fitted likelihood on these samples is at most $256^{-k}$. As all five copy probabilities tend to zero through positive values, the leaves tend to independent uniform states. The likelihood tends to $256^{-k}$ on every topology. This proves the exact profile tie without requiring any finite maximizer.

## Changing the tie probabilities

On the six samples add $\varepsilon h$ to the probability of $A$ and subtract it from that of $B$. Choose $\varepsilon>0$ smaller than all twelve original masses of $A,B$ on these samples. This single choice preserves full support and total mass at every sample. By independence, expanding (1) gives

$$
 \mathbb E h=p_D^m H.
$$

The two terms $p_D^2$ cancel, leaving precisely the six signed products in the table. As $p_D>0$, the change in success probability is $\varepsilon p_D^m H>0$ on $A$, $-\varepsilon p_D^m H>0$ on $B$, and zero on $C$. This proves Theorem 1.

## Related Work

Steel restated the questions as [SC3, pp. 5–6](https://web.archive.org/web/20250801id_/https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf#page=5). [Steel and Székely, p. 3, after (4)](https://arxiv.org/pdf/math/0608273v1#page=3) discuss uniform random ties in discrete maximum likelihood with nuisance parameters. [Casanellas and Steel, Proposition 5](https://arxiv.org/pdf/1602.04671v3#page=6) prove the random cluster representation used in (2) for general equal input models. Here the same disjoint events give both a signed contrast and a global likelihood bound. [Alonso and Álvarez, Sections 1–2](https://arxiv.org/pdf/2601.15517v1) study uniqueness of a likelihood maximum for a rooted three-leaf tree under a molecular clock. Our comparison concerns finite-sample success probabilities on unrooted quartets with unrestricted positive lengths.


[Nyam-Osor (October 2026), Theorem 1](https://github.com/gameruchral71-ctrl/parsimony-inadmissibility/blob/4a749eb7bcdcb440591a3dfda6cea5f2a714054d/paper/main.tex) established the two-site uniform-tie maximum-parsimony result by a different tie rule and an exact Bernstein certificate. Scaling that perturbation and appending a fixed all-distinct pattern extends it to arbitrary full-support ties and every $k\ge2$. The maximum-parsimony argument here is an analytic alternative. The likelihood result in the earlier work remains conditional on unproved likelihood ties; our exact profile bound supplies an unconditional likelihood argument. No priority claim is made concerning earlier unpublished solutions.

## AI Usage

OpenAI Dot developed the earlier constructions. OpenAI Codex (Astra 6.3, Max reasoning) found the quartet proof, revised the note and formalized Theorem 1.

## AI Reviewers

An independent OpenAI Dot reviewer checked the quartet proof, its mathematical scope, and its correspondence with the Lean formalization.

## References

1. María Emilia Alonso and Ernesto Álvarez. [A computation of maximum likelihood for 4-states-triplets under Jukes-Cantor and MC](https://arxiv.org/pdf/2601.15517v1). arXiv:2601.15517v1, 2026.
2. Marta Casanellas and Mike Steel. [Phylogenetic mixtures and linear invariants for equal input models](https://arxiv.org/pdf/1602.04671v3). arXiv:1602.04671v3, 2016.
3. Mike Steel. [Inadmissibility conjectures](https://web.archive.org/web/20250801id_/https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjecture2.pdf). Problem sheet, University of Canterbury, 15 March 2006.
4. Mike Steel. [Phylogenetics: challenges and conjectures](https://web.archive.org/web/20250801id_/https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf). Isaac Newton Institute, 2007 programme, July 2018 update.
5. Mike A. Steel and László A. Székely. [Inverting Random Functions III: Discrete MLE Revisited](https://arxiv.org/pdf/math/0608273v1). arXiv:math/0608273v1, 2006.
6. Uchral Nyam-Osor. [Maximum parsimony is inadmissible for small phylogenetic trees: exact computer-assisted examples](https://github.com/gameruchral71-ctrl/parsimony-inadmissibility/blob/4a749eb7bcdcb440591a3dfda6cea5f2a714054d/paper/main.tex). Preprint, October 2026.
