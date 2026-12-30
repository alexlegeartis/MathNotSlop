# Stationary colors obstruct cleavability of ordinal sums (2009)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Statement

A space $X$ is *cleavable over* $Y$ if for every $A\subseteq X$ there is a continuous $f:X\to Y$ satisfying $f(A)\cap f(X\setminus A)=\varnothing$. The map need not be onto or injective. All ordinal intervals have the order topology, and arithmetic on ordinals is ordinal arithmetic.

Stover, [*Continuous Mappings and Some New Classes of Spaces*, Problem 3.5.17, p. 145 (2009)](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=ohiou1239387555&disposition=inline#page=145), asks whether $S(\alpha,n)$ fails to be cleavable over $S(\alpha,n-1)$ when the nonisolated rank $\alpha$ cannot be approached by a sequence. Here $S(\alpha,n)$ is the compact ordinal type whose final nonempty Cantor–Bendixson derivative is the $n$-point set $D^\alpha S(\alpha,n)$. The condition on $\alpha$ is $\operatorname{cf}(\alpha)>\omega$, and the meaningful multiplicities are $n\ge2$.

**Theorem.** If $\operatorname{cf}(\alpha)>\omega$ and $\lambda=\omega^\alpha$, then for positive integers $n,m$,


$$
[0,\lambda n]\text{ is cleavable over }[0,\lambda m]
\quad\Longleftrightarrow\quad n\le m.
$$


Equivalently, $S(\alpha,n)$ is cleavable over $S(\alpha,m)$ precisely when $n\le m$.

We also refute [Levine, Question 4, p. 13 (2012)](https://arxiv.org/pdf/1203.6080v1#page=13), which asks whether $\beta n+1$ is always cleavable over $\beta m+1$ for uncountable $\beta$, $n\ge5$, $m\ge4$, although nonembeddable if $n>m$. The same question is [Question 14, p. 47 of Levine's thesis](https://ora.ox.ac.uk/objects/uuid:feb28947-c21a-4149-b1d4-e21548da8af5/files/ma9fd76d52cc9a8c35d0ad35c72cdb088#page=47).

## Ordinal blocks and the coloring

The derivative $D^\gamma K$ of a scattered space is defined recursively: $D^0K=K$, the next derivative removes isolated points, and a limit derivative is the intersection of earlier derivatives. The rank of a point $x$ is the unique $\rho$ for which $x\in D^\rho K\setminus D^{\rho+1}K$.

In a compact ordinal interval $[0,\eta]$, the rank of a nonzero point $x$ is the least exponent in its Cantor normal form; the rank of 0 is zero. Indeed, for $\gamma>0$, the derivative $D^\gamma[0,\eta]$ consists of the nonzero multiples $\omega^\gamma\xi\le\eta$. The initial step $\gamma=1$ is the set of nonzero limit ordinals. In the successor step, the nonisolated members of the increasing continuous enumeration of the multiples have nonzero limit indices, giving precisely the multiples of $\omega^{\gamma+1}$. At a limit stage, being divisible on the left by every $\omega^\delta$ for $\delta<\gamma$ is equivalent, by Cantor normal form, to having least exponent at least $\gamma$. This proves the formula by induction.

In particular $[0,\lambda]$ has a unique point of rank $\alpha$, namely $\lambda$. For every $\gamma<\alpha$, $\omega^\gamma 2<\lambda$ has rank $\gamma$ and is not a pure power of $\omega$. Such points occur cofinally below $\lambda$.

For each positive integer $a$, the clopen blocks $[0,\lambda]$ and $(\lambda j,\lambda(j+1)]$, $1\le j<a$, form the whole interval $[0,\lambda a]$. Each is homeomorphic to $[0,\lambda]$: on a subsequent block use the increasing bijection $x\mapsto\lambda j+(1+x)$ for $0\le x\le\lambda$, since $1+x$ ranges over all positive ordinals through $\lambda$ in order. Thus this interval realizes the type $S(\alpha,a)$. Conversely, if a compact ordinal $[0,\eta]$ has final derivative of rank $\alpha$ and size $a$, its Cantor normal form gives $\eta=\lambda a+\rho$, $\rho<\lambda$. The residual clopen interval $(\lambda a,\eta]$, if nonempty, has order type less than $\lambda$. Moving it before a full block $[0,\lambda]$ still gives order type $\lambda+1$ because $\lambda$ is additively indecomposable. This also directly verifies the homeomorphism type in Stover's notation.

Let $X$ be the disjoint sum of $n$ source blocks $K_i=[0,\lambda]$, and $Y$ the disjoint sum of $m$ target blocks $L_j=[0,\lambda]$. Suppose $n>m$.

Put $\kappa=\operatorname{cf}(\alpha)$, an uncountable regular cardinal. Choose a strictly increasing continuous cofinal sequence $(\alpha_\xi)_{\xi<\kappa}$ in $\alpha$. Set


$$
c(\xi)=\omega^{\alpha_\xi},\qquad C=\{c(\xi):\xi<\kappa\},\qquad
\overline C=C\cup\{\lambda\}.
$$


Extending $c$ by $c(\kappa)=\lambda$ gives a continuous injection from compact $[0,\kappa]$ to $[0,\lambda]$. Hence $\overline C$ is closed. Let $U=[0,\lambda]\setminus\overline C$; all non-pure-power points $\omega^\gamma 2$ above are in $U$.

Choose pairwise disjoint stationary sets $S_1,\ldots,S_n$ in $\kappa$. A set is stationary if it meets every closed unbounded set (club). The existence of the partition is classical (Solovay and Jech). The elementary special-case proof is as follows. The set $E=\{\xi<\kappa:\operatorname{cf}(\xi)=\omega\}$ is stationary by taking the supremum of an increasing countable sequence in any club. Fix increasing cofinal sequences $a_r(\xi)<\xi$, $r<\omega$, on $E$. For some $r$, for every $\eta<\kappa$ the set $\{\xi\in E:a_r(\xi)>\eta\}$ is stationary. Otherwise choose thresholds $\eta_r$ and clubs avoiding these sets, intersect the countably many clubs, and take $\xi$ in the intersection and in $E$ above $\sup_r\eta_r$. This contradicts the cofinality of the sequence at $\xi$. For that $r$, Fodor's pressing-down lemma gives a stationary fiber of $a_r$ above each threshold. Increasing the threshold after each choice produces $n$ different fibers.

For an ordinal $\gamma=\delta+r$, with $\delta$ zero or a limit ordinal and $r<\omega$, define its parity as the parity of $r$. Color each $K_i$ as follows:

- $\lambda$ has color 0;
- $c(\xi)$ has color 1 precisely when $\xi\in S_i$;
- a point of $U$ has the parity of its rank, with odd rank colored 1.

Let $A\subseteq X$ consist of the color-1 points. Assume for contradiction that a continuous $f:X\to Y$ separates $A$ from $X\setminus A$.

## Rank parity on the open complement

We prove by transfinite induction that every $x\in U$ in a source block has image of rank in $Y$ at least its own source rank.

Since $U$ is open, $D^\gamma U=U\cap D^\gamma K_i$ for all $\gamma$, by induction on $\gamma$ using local neighborhoods at successor stages and intersections at limit stages. The isolated points of any scattered space are dense in it, so for $\beta<\rho$, a rank-$\rho$ point $x\in U$ lies in the closure in $U$ of points of rank $\beta$.

The rank-0 case is automatic. Suppose first $\rho=\beta+1$. The nearby rank-$\beta$ points have the opposite color from $x$, and none can have image $f(x)$. By induction their images lie in $D^\beta Y$. Continuity therefore places $f(x)$ in the nonisolated points of $D^\beta Y$, hence in $D^{\beta+1}Y$.

If $\rho$ is a nonzero limit ordinal, choose for each $\eta<\rho$ an odd ordinal $\beta$ with $\eta\le\beta<\rho$. The rank-$\beta$ points have opposite color to $x$, so the same argument gives $f(x)\in D^{\beta+1}Y\subseteq D^\eta Y$. Intersecting over $\eta<\rho$ gives $f(x)\in D^\rho Y$. This proves the rank claim.

For every $\beta<\alpha$, points $\omega^\gamma 2$ in $U$ of rank $\gamma\ge\beta$ approach the terminal of each $K_i$ cofinally. Their images lie in the closed set $D^\beta Y$; continuity implies that the terminal image also belongs to this set. As $\alpha$ is a limit ordinal, it belongs to $D^\alpha Y$, which consists precisely of the $m$ target terminals. Since $n>m$, two distinct source terminals, say in $K_i,K_{i'}$, have the same image, the terminal of a particular target block $L_j$.

## Club coincidence on the closed spine

Identify that $L_j$ with $[0,\lambda]$. Continuity at the terminal of $K_i$, and the fact that $L_j$ is clopen, imply that sufficiently late spine points of $K_i$ map into that block. The set


$$
E_i=\{\xi<\kappa:f(c(\xi)\text{ in }K_i)=\lambda\text{ in }L_j\}
$$


is closed in $\kappa$. It misses $S_i$, since these points have color 1, while the terminal of $K_i$ has color 0 and maps to that target terminal. Thus $E_i$ is bounded; otherwise it would be a club meeting $S_i$.

Consequently on a sufficiently late tail $[\theta_i,\kappa)$, the continuous map $h_i(\xi)=f(c(\xi)\text{ in }K_i)$ takes values in $[0,\lambda)$ and eventually exceeds every $b<\lambda$, by continuity at the source terminal. These assertions also hold for $i'$.

**Lemma.** If $h:[\theta,\kappa)\to[0,\lambda)$ is continuous and eventually exceeds each $b<\lambda$, then


$$
F=\{\xi\in[\theta,\kappa):h(\xi)=c(\xi)\}
$$


is a club of $\kappa$.

**Proof.** It is closed by the equalizer property for maps to a Hausdorff space and the closedness of the tail. Begin beyond any prescribed index, with $\xi_0\ge\theta$, and choose recursively


$$
\xi_{r+1}>\xi_r,\qquad
c(\xi_{r+1})>h(\xi_r),\qquad h(\xi_{r+1})>c(\xi_r).
$$


The growth assumptions permit this. Put $\delta=\sup_{r<\omega}\xi_r<\kappa$. For $r\ge1$, $h(\xi_r)$ lies between $c(\xi_{r-1})$ and $c(\xi_{r+1})$, both tending to $c(\delta)$. Continuity of $h$ at $\delta$ therefore gives $h(\delta)=c(\delta)$. The arbitrary starting index proves unboundedness. $\square$

Apply the lemma to $h_i,h_{i'}$, giving clubs $F_i,F_{i'}$. Choose $\delta\in S_i\cap F_i\cap F_{i'}$. The point $c(\delta)$ in $K_i$ has color 1, whereas the corresponding point in $K_{i'}$ has color 0 because $S_i\cap S_{i'}=\varnothing$. Their images are both $c(\delta)$ in the same $L_j$. This contradicts separation.

Thus there is no cleaving map for this $A$ when $n>m$. If $n\le m$, embedding each source block into a distinct target block gives an injection and hence cleavability. The theorem follows.

Since $\omega^{\omega_1}=\omega_1$ (the countable powers are countable and cofinal in $\omega_1$), taking $\alpha=\omega_1$, $n=5$, $m=4$ refutes Levine's Question 4. $\square$

## Prior results and scope

Stover's Lemma 3.5.8 and Levine–Lupton's Theorem 4.7 give the classical rank-parity obstruction. Stover's Proposition 3.5.10 deals with a single target terminal and Theorem 3.5.15 with 3 versus 2; Levine's Lemma 5.1 deals with source multiplicity at most four for regular uncountable ordinals. The new construction combines the parity argument on an open complement with pairwise disjoint stationary sets on its closed spine.

Stover's Theorem 3.5.13 establishes positive folding over two blocks for successor or countably approachable ranks. Brian's Theorem 4, and Chapter 3, Theorem 3.4 in his DPhil thesis, treat the countable ordinal $\omega n+1$ and multicolor cleavability. The uncountable-cofinality case here is different. The stationary partition theorem itself is classical. Only Stover's finite-multiplicity question and its linked consequence for Levine's Question 4 are addressed.

## References

- Derrick D. Stover, [*Continuous Mappings and Some New Classes of Spaces*](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=ohiou1239387555&disposition=inline), PhD thesis, Ohio University, 2009.
- Shari S. Levine, [*Cleavability over ordinals*](https://doi.org/10.1016/j.topol.2013.05.020), Topology and its Applications 160 (2013), 1456–1465; [arXiv:1203.6080v1 (2012)](https://arxiv.org/abs/1203.6080v1).
- Shari S. Levine, [*On Cleavability*](https://doi.org/10.5287/ora-j507zkyw0), DPhil thesis, University of Oxford, 2012.
- William Rea Brian, [*A cardinal invariant related to cleavability*](https://doi.org/10.1016/j.topol.2012.11.021), Topology and its Applications 160 (2013), 412–420; [author manuscript](https://wrbrian.wordpress.com/wp-content/uploads/2012/01/cleavage2.pdf).
- William Rea Brian, [*Topics in general and set-theoretic topology: slice sets, rigid subsets of R, cleavability, Toronto spaces, and neight*](https://doi.org/10.5287/ora-pd2jr8p2v), DPhil thesis, University of Oxford, 2013, Chapter 3.
- Robert M. Solovay, [*Real-valued measurable cardinals*](https://doi.org/10.1090/pspum/013.1/0290961), in *Axiomatic Set Theory*, Proceedings of Symposia in Pure Mathematics 13, Part I, AMS, 1971, 397–428.
- Thomas Jech, [*Stationary Sets*](https://doi.org/10.1007/978-1-4020-5764-9_2), in *Handbook of Set Theory*, Springer, 2010, 93–128; [author manuscript, §1.2](https://personal.science.psu.edu/txj1/preprints/stat.pdf#page=6).

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent checked the mathematical proof, original formulations and related literature. No human peer review or Lean formalization is claimed.
