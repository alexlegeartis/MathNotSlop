# Short intervals in Chinese remainder sets (2006)

Fix $d$. If at most $d$ residue classes are prescribed modulo each maximal prime power dividing $b$, a short interval of length $b^{1-\varepsilon}$ can contain only a bounded number of integers satisfying all prescriptions. The bound depends only on $d,\varepsilon$, not on $b$ or on the classes. This answers Cilleruelo–Granville Conjecture 10 (2006). The same argument answers their Conjectures 9 and 11, Croot's Question 6 (2006), and the polynomial-congruence endpoint raised by Konyagin and Steger (1994).

## Statements

**Theorem 1 (arbitrary residue classes).** Let $d\ge1$ be an integer and $\varepsilon>0$. For every $b\ge1$ and each $p^e\parallel b$, choose a set $\Omega(p^e)\subseteq \mathbb Z/p^e\mathbb Z$ with at most $d$ elements. There is a bound $M(d,\varepsilon)$ on the number of matching integers in any interval of length at most $b^{1-\varepsilon}$. The bound is effective for rational $\varepsilon>0$.

**Corollary 2 (quadratic roots).** The number of roots of $x^2\equiv a\pmod b$ in any interval of length at most $\sqrt b$ is bounded by an absolute constant, uniformly in $a,b$ and the interval's position.

**Corollary 3 (monic polynomial roots).** Let $f\in\mathbb Z[X]$ be monic of degree $d$, and assume $p^2\mid b$ implies $p\nmid\operatorname{disc}(f)$. The number of its roots modulo $b$ in any interval of length $b^{1-\varepsilon}$ is bounded in terms of $d,\varepsilon$ alone.

**Theorem 4 (Konyagin–Steger endpoint).** Let $m\ge1$ and let $f\in\mathbb Z[X]$ have degree at most $m$ and coefficients collectively coprime to $b$. In any interval of length $L$, it has $O_m(1+L b^{-1/m})$ roots modulo $b$. In particular, there is a uniform bound in intervals of length $b^{1/m}$.

## The diagonal arrangement

Fix $n\ge3$. Let $Y=\mathbb P^{n-1}_{\mathbb Q}$ with coordinates $[t:h_2:\cdots:h_n]$, and set $h_1=0$. Let $U$ be the complement of all diagonals $h_i=h_j$. A non-discrete partition $\pi$ of $\{1,\ldots,n\}$ defines the linear subspace $L_\pi$ where coordinates in each block are equal. Put $r_\pi=n-\#\pi$, the codimension of $L_\pi$. Write $\tau\preceq\pi$ if $\tau$ is coarser, so $L_\tau\subseteq L_\pi$. The discrete partition is omitted since its subspace is all of $Y$.

Take the maximal wonderful model $\rho:X\to Y$ of this arrangement [2, 3]. It is obtained by blowing up the proper transforms of the $L_\pi$ of codimension at least two in increasing dimension. Equivalently it is the closure of the graph over $U$ of all quotient maps
$$
\lambda_\pi(P)=\bigl[(h_i-h_j)(P)\bigr]_{i<j,\ i\sim_\pi j}.
$$
The intersections are again among the listed subspaces. The model is smooth and projective, and the boundary $D=X\setminus\rho^{-1}(U)$ is a reduced simple normal crossings divisor. Its components $E_\pi$ are indexed by the non-discrete partitions, using the strict transform in codimension one. We do not include the hyperplane $t=0$.

The relative canonical coefficient at $E_\pi$ is $r_\pi-1$: near the generic point of $L_\pi$ there is no earlier center, and the subsequent smooth blowup has codimension $r_\pi$. Later blowups leave the generic point of $E_\pi$ unchanged. Adding the boundary therefore gives
$$
K_X+D\sim\rho^*\mathcal O_Y(-n)+\sum_\pi r_\pi E_\pi. \tag{1}
$$

For each $\pi$, the map to the individual blowup of $L_\pi$ makes its ideal invertible on $X$. The pullback ideal has order one along $E_\tau$ if $L_\tau\subseteq L_\pi$, and zero otherwise, as follows at the generic points from the linear defining equations. Thus its divisor is $F_\pi=\sum_{\tau\preceq\pi}E_\tau$. Dividing the within-block linear forms by the canonical section of $F_\pi$ gives the coordinates of $\lambda_\pi$. In particular,
$$
\mathcal O_X(F_\pi)\simeq\rho^*\mathcal O_Y(1)\otimes\lambda_\pi^*\mathcal O(-1). \tag{2}
$$

## Local contacts and the global bound

Use standard absolute values and projective max norms. A local Weil function for $F_\pi$ is
$$
\mu_{\pi,v}(P)=
\log\frac{\max(|t|_v,|h_2|_v,\ldots,|h_n|_v)}
{\max_{i<j,\ i\sim_\pi j}|h_i-h_j|_v}.
$$
By Möbius inversion define the functions $\nu_{\pi,v}$ of $E_\pi$ by $\mu_{\pi,v}=\sum_{\tau\preceq\pi}\nu_{\tau,v}$. Put $W_v=\sum_\pi r_\pi\nu_{\pi,v}$. By (1) we can choose the log canonical height as
$$
h_{K_X+D}(P)=-n h(\rho(P))+\sum_v W_v(P). \tag{3}
$$
The height in (3) has an allowed effective presentation. Express the inverted sums using the heights of $\rho$ and the $\lambda_\pi$ via (2), and take tensor products of the positive and negative pullback line bundles separately, with all products of their generators. The max norms make their heights add.

**Finite places.** For distinct integers $h_i$ with $t=1$, let $\pi_{p,k}$ be the partition into equal residues modulo $p^k$. Then
$$
\frac{\mu_{\pi,p}}{\log p}
=\min_{i<j,\ i\sim_\pi j}v_p(h_i-h_j)
=\#\{k\ge1:\pi_{p,k}\preceq\pi\}.
$$
Inverting this identity gives
$$
\nu_{\pi,p}=(\log p)\#\{k\ge1:\pi_{p,k}=\pi\},
\qquad
W_p=(\log p)\sum_{k\ge1}(n-\#\pi_{p,k}). \tag{4}
$$
The partitions eventually become discrete. Formula (4) holds at every finite prime.

**The real place.** Put $M=\max(1,\max_i|h_i|)$. Let $u_{ij}$ be the minimum, over chains joining $i$ to $j$, of the maximum of $|h_s-h_{s'}|$ along their steps. This is an ultrametric, and
$$
u_{ij}\le |h_i-h_j|\le(n-1)u_{ij}
$$
by summing over the steps of a minimizing simple chain. Replace $\mu_{\pi,\infty}$ by $\min_{i<j,\ i\sim_\pi j}\log(2M/u_{ij})$, changing it by at most $\log(2(n-1))$. At real depth $z\ge0$, the rule $u_{ij}\le 2M e^{-z}$ defines a partition. The new function is the measure of the depths at which the partition is coarser than $\pi$. Its inverse under Möbius inversion is nonnegative, since it measures the time in the exact partition. Inverting the bounded error on the fixed poset therefore gives an effective lower bound for $W_\infty$ depending only on $n$.

**Vojta's inequality.** Use [4, Theorem A] over $\mathbb Q$ in degree bound one, with the big line bundle $A=\rho^*\mathcal O_Y(1)$ and height $h_A=h\circ\rho$. One model is the schematic closure of the graph over $\mathbb Z$ with the inverse image of $\prod_{i<j}(h_i-h_j)=0$ as the closed set for the count. Its generic support is $D$. At a retained finite prime the truncated count includes one $\log p$ precisely when some of the $h_i$ coincide modulo $p$, irrespective of the number of boundary components. An omitted prime contributes zero to the count but retains its full contact in (3)–(4).

For $\eta=1$, the theorem gives a proper closed $Z\supset D$ and an effective $C$ such that, outside $Z$ on $\mathbb Q$-points,
$$
\sum_v W_v-N^{(1)}_S(D,P)\le(n+1)h(\rho(P))+C.
$$
Here the discriminant term is zero. If $p^e\parallel b$ and the tuple respects the prescribed classes, the first $e$ residue partitions each have at most $d$ blocks. The net contribution at this prime is at least $((n-d)e-1)\log p\ge(n-d-1)e\log p$. At other primes the contribution is nonnegative, by (4). Thus
$$
(n-d-1)\log b\le(n+1)\log M+C'. \tag{5}
$$

**Avoiding the exceptional set.** We may take $0<\varepsilon<1$. Choose $n\ge3$ with $(n+1)\varepsilon>d+2$. The image $\rho(Z)$ is proper closed, by properness and dimension. In $t=1$, choose a nonzero vanishing polynomial of this image and multiply it by $\prod_{i<j}(h_i-h_j)$; let $D_0$ be its degree. If the admissible set $S$ has more than $D_0$ elements, fix $x_1\in S$ and vary the remaining coordinates on the grid $(S-x_1)^{n-1}$. A nonzero polynomial of degree $D_0$ cannot vanish on the full grid. A point of nonvanishing gives a distinct tuple and a lift outside $Z$. Its $M$ is at most $b^{1-\varepsilon}$, so (5) bounds
$$
((n+1)\varepsilon-d-2)\log b\le C'.
$$
Above the resulting threshold for $b$ there are at most $D_0$ hits; below it the length bound alone suffices. The image polynomial is obtained by projective elimination, so the bound is effective. This proves Theorem 1.

## Polynomial congruences

For **Corollary 2**, at $p^e\parallel b$ put $v=\min(v_p(a),e)$. If $v=e$, all roots are divisible by $p^{\lceil e/2\rceil}$. Otherwise solvability forces $v$ even and all roots have valuation $v/2$. Let $g$ be the product of these common powers and write $x=gy$, $b'=b/\gcd(b,g^2)$. The primes left in $b'$ have unit right sides in the congruence for $y$, with at most two root classes at odd prime powers and at most four at powers of two. The scaled interval has length at most $\sqrt b/g\le\sqrt{b'}$. Apply Theorem 1 with $d=4,\varepsilon=1/2$ (handle $b'=1$ directly).

For **Corollary 3**, there are at most $d$ roots modulo each prime by monicity. At every repeated prime in $b$, the hypothesis makes all those roots simple; each has at most one lift by Hensel. Thus Theorem 1 applies. In particular it answers Croot's squarefree-modulus question, by splitting the two-sided interval into two one-sided ones [6].

For **Theorem 4**, partition the interval to assume its length is at most $b^{1/m}$. The cases $b=1$, constant polynomial, $m=1$, or at most one solution are immediate (in degree one solvability and coefficient primitivity force the linear coefficient to be a unit at every prime dividing $b$). For $m\ge2$ let $S$ be a set of at least two solutions. Put
$$
\ell_p=\min_{x\ne x'\in S}v_p(x-x'),\quad
g=\prod_{p\mid b}p^{\ell_p},\quad
x=a+gy,\quad F(Y)=f(a+gY),
$$
with $a\in S$. Translation preserves coefficient primitivity at $p$, so the content valuation $t_p$ of $F$ is at most $m\ell_p$.

For $p^e\parallel b$ with $E=e-t_p>0$, the transformed integers occupy at least two root residues of $G=F/p^{t_p}$ modulo $p$, by the choice of $\ell_p$. Factor $G$ over a finite extension of $\mathbb Q_p$. Divide each factor $Y-\alpha$ for a nonintegral $\alpha$ by $-\alpha$; it is then a unit on integral inputs. These factors and the integral-root factors have Gauss norm one, and the remaining scalar is a unit. At most $m-1$ roots reduce to any one of the attained residues, since another such residue exists. Therefore every transformed solution is within valuation $E/(m-1)$ of some root with that reduction. Integers close to the same root in this sense are congruent modulo $p^{\lceil E/(m-1)\rceil}$, so there are at most $m$ such classes. Their combined modulus is
$$
b'=\prod_{e>t_p}p^{\lceil(e-t_p)/(m-1)\rceil}\ge (b/g^m)^{1/(m-1)}.
$$
The scaled span is at most $b^{1/m}/g\le(b')^{1-1/m}$. Theorem 1 with $d=m$ and $\varepsilon=1/m$ yields the desired constant bound (with $b'=1$ immediate). Partitioning the original interval finishes the estimate.

## Related Work and sources

Cilleruelo–Granville's original determinant argument gives bounds in the scale $b^{1/d-\delta}$ and a logarithmic estimate at the square-root threshold [1]. Konyagin–Steger raise the constant bound on intervals of length $O(q^{1/m})$ in the final paragraph of the Russian original, p. 74 [5]. The short-arc conjecture concerns points on a circle [7], and the December 15 extremal-progression result determines the maximum number of squares in long arithmetic progressions [8]. These are different from a bound for arbitrary local residue classes. The geometric construction in the proof is standard [2, 3]; the arithmetic step is the identification of all prime-power residue partitions with its divisor contacts.

1. J. Cilleruelo and A. Granville, *Lattice points on circles, squares in arithmetic progressions and sumsets of squares*, first posted 3 August 2006, [arXiv:math/0608109v1](https://arxiv.org/abs/math/0608109), Conjectures 9–11; CRM Proc. Lecture Notes 43 (2007), 241–262, [author PDF](https://dms.umontreal.ca/~andrew/PDF/Conjavi.pdf#page=9).
2. C. De Concini and C. Procesi, *Wonderful models of subspace arrangements*, Selecta Math. 1 (1995), 459–494. [DOI](https://doi.org/10.1007/BF01589496).
3. L. Li, *Wonderful compactification of an arrangement of subvarieties*, Michigan Math. J. 58 (2009), 535–571. [Author version](https://arxiv.org/abs/math/0611412v2), Definition 1.1 and Theorems 1.2–1.3.
4. OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, 11 December 2026, Theorem A. [Pinned paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf); [independent verification report](https://math.mit.edu/~drew/vojta/).
5. S. V. Konyagin and T. Steger, *On polynomial congruences*, Mat. Zametki 55 (1994), 73–79; Math. Notes 55 (1994), 596–600. [Original](https://www.mathnet.ru/eng/mzm2210), [DOI](https://doi.org/10.1007/BF02110354).
6. E. Croot, *Research Problems in Arithmetic Combinatorics*, 13 July 2006, [Question 6](https://ecroot.math.gatech.edu/questions.pdf#page=3).
7. J. Cilleruelo and A. Granville, *Close lattice points on circles*, Canad. J. Math. 61 (2009), 1214–1238. [Journal](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/close-lattice-points-on-circles/E14DBCBF07B4B98FECF3282E2BA672B5).
8. *Proof of the Bombieri–Granville–Pintz Conjecture*, [preprint](https://www.alphaxiv.org/abs/2612.bcg), 14 December 2026.

## AI Usage and Review

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the reduction and manuscript. A separate OpenAI Dot (GPT-6.3 Astra, Max reasoning) review verified the local contact calculation and gave the endpoint argument. The reduction itself is not formalized in Lean.
