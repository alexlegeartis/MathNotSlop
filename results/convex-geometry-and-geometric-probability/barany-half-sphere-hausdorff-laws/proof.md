# Sharp Almost-Sure Hausdorff Laws for Random Half-Spherical Polytopes

Primary: [Bárány–Hug–Reitzner–Schneider (2015), §9: sharp lower integral tests and upper limsup constants for both nested and independent rows.](https://arxiv.org/pdf/1505.04672v1#page=20). Full references: [refs.bib](refs.bib).

## Statement

Let $P_n$ be the spherical convex hull of $n$ independent uniform points on the hemisphere $S^d_+$, $d\ge2$, and $\delta_n=\delta_s(P_n,S^d_+)$. In the nested scheme use the first $n$ points of one infinite sequence; in independent rows take independent samples at each $n$. Bárány, Hug, Reitzner and Schneider [Bárány–Hug–Reitzner–Schneider](https://arxiv.org/abs/1505.04672v1) (Theorem 8.5 and Section 9) ask whether their eventual bound $\delta_n\ge n^{-\gamma}$ for every $\gamma>2$ can be improved.

### Theorem.

For positive nonincreasing $r_n$ in the nested scheme, $$\Pr(\delta_n\le r_n\text{ i.o.})=
 \begin{cases}1&\sum_n n^d r_n^{d+1}=\infty,\\0&\text{otherwise.}\end{cases}$$ In independent rows the criterion is $\sum_n(nr_n)^{d+1}=\infty$, with no monotonicity restriction. In particular, almost surely, $$\begin{array}{c|cc}
 &\text{nested}&\text{independent rows}\\\hline
\displaystyle\limsup_{n\to\infty}\frac{\log(1/(n\delta_n))}{\log\log n}
 &1/(d+1)&\text{---}\\[4pt]
\displaystyle\limsup_{n\to\infty}\frac{\log(1/(n\delta_n))}{\log n}
 &\text{---}&1/(d+1)\\[4pt]
\displaystyle\limsup_{n\to\infty}\frac{n\delta_n}{\log\log n}&\pi&\text{---}\\[4pt]
\displaystyle\limsup_{n\to\infty}\frac{n\delta_n}{\log n}&\text{---}&\pi
\end{array}$$

## Gnomonic projection and small balls

Let $e$ be the pole. Almost surely the samples are in the open hemisphere. Define $Y_i=(X_i-\langle X_i,e\rangle e)/\langle X_i,e\rangle$ in $e^\perp$. Write $Y_i=U_i\cot\xi_i$, where $U_i$ is uniform on $S^{d-1}$ and independently the elevation $\xi_i\in(0,\pi/2)$ has density $c_d\cos^{d-1}\xi$, with $c_d=2\omega_d/\omega_{d+1}$ and $\omega_j$ the area of $S^{j-1}$. Then $\Pr(|Y_i|\ge R)\sim c_d/R$.

By [Bárány–Hug–Reitzner–Schneider](https://arxiv.org/abs/1505.04672v1) (Lemma 8.1), $\delta_n\ge r$ for $0<r<\pi/2$ iff an $r$-wedge's interior misses $P_n$. Its normal is $\cos r\, e-\sin r\, w$, $w\in S^{d-1}$. The wedge misses iff $w\cdot Y_i\le\cot r$ for all $i$. With $s=\min_w\max_i w\cdot Y_i$, this says $\delta_n\ge r$ iff $s\le\cot r$. Applying it at $r'>r$ and letting $r'\downarrow r$ gives $\delta_n>r$ iff $s<\cot r$. Therefore $$\delta_n\le r\quad\Longleftrightarrow\quad
 B(0,\cot r)\subseteq\operatorname{conv}(Y_1,\ldots,Y_n).$$

### Small-ball estimate.

For dimension-dependent positive constants, uniformly $n\ge d+1$ and sufficiently small $r>0$, $$c\min\{1,(nr)^{d+1}\}\le
 \Pr(\delta_n\le r)\le C\min\{1,(nr)^{d+1}\}.$$ Put $R=\cot r$. If at most $d$ samples have norm at least $R$, choose a normal orthogonal to their span if it is proper; otherwise solve for a vector having dot product $-1$ with each of the $d$ independent vectors and normalize. Along this normal all high samples have nonpositive dot product and all other samples have dot product less than $R$. Thus ball containment requires at least $d+1$ high samples. A union bound proves the upper estimate.

For sufficiency take fixed disjoint neighborhoods of the $d+1$ regular-simplex directions, of radius at most $1/(2d)$. The maximum dot product with any unit normal among any selection of one direction per neighborhood is at least $1/(2d)$. One point of norm at least $2dR$ in each neighborhood therefore suffices. Each of $d+1$ disjoint groups of at least $n/[2(d+1)]$ samples hits its designated region with probability at least $c'\min(1,nr)$, since the region has mass bounded below by a positive multiple of $r$. Independence proves the lower estimate. Larger $r$ follow by monotonicity.

## Lower integral tests

For nonincreasing $r_n$, bounding each dyadic-block sum by its endpoint radii gives convergence equivalence of $\sum n^d r_n^{d+1}$ and $\sum_k(2^kr_{2^k})^{d+1}$. An event anywhere in $[2^k,2^{k+1})$ implies $\delta_{2^{k+1}}\le r_{2^k}$ by nested hull monotonicity. The upper small-ball estimate and Borel--Cantelli give the convergent case.

For divergence use the disjoint sample blocks $(2^{k-1},2^k]$, each alone meeting threshold $r_{2^k}$. Their probabilities have divergent sum by the lower small-ball estimate, and the block events are independent. They imply the corresponding full-prefix events. This establishes the first test; in independent rows both sides follow directly from Borel--Cantelli. Substitution of $r_n=1/[n(\log n)^p]$ and $r_n=n^{-1-p}$ respectively gives divergence at $p=1/(d+1)$ and convergence for larger $p$, proving the first two limsups.

## Upper limsup constants

For fixed $w$ the angle of the projection on the plane spanned by $e,w$, conditional on the upper hemisphere, is uniform on a half-circle. Thus $\Pr(w\cdot Y>\cot r)=r/\pi$. Taking one fixed wedge gives $\Pr(\delta_n>r)\ge(1-r/\pi)^n$; the fixed projection has no atom at $\cot r$.

For an upper estimate take a finite Euclidean $\varepsilon$-net $w_j$. A missing wedge at $w$ excludes the inner set $$w_j\cdot U>\varepsilon,\qquad
 |Y|(w_j\cdot U-\varepsilon)>\cot r$$ for a net point within $\varepsilon$. Its probability divided by $r$ tends to $c_d\mathbb E[(w_j\cdot U-\varepsilon)_+]$ by the elevation density, using $\arctan((w_j\cdot U-\varepsilon)_+\tan r)/r\to(w_j\cdot U-\varepsilon)_+$. Bounded convergence applies, and as $\varepsilon\downarrow0$ the limit approaches $1/\pi$ by the exact wedge probability. Thus for any $0<\eta<1/\pi$ and small enough $r$, $$(1-r/\pi)^n\le\Pr(\delta_n>r)
 \le C_\eta\exp[-(1/\pi-\eta)nr].$$ In independent rows Borel--Cantelli at $a\log n/n$ gives the upper limsup $\pi$ by choosing $a$ on either side of $\pi$, then $\eta$ small.

For nested samples take $n_k=\lceil q^k\rceil$, $q>1$, thresholds $a\log k/n_k$ with $a>\pi$ and $\eta$ small enough for summability. Monotonicity between successive times yields $\limsup n\delta_n/\log\log n\le qa$; send $q\downarrow1$ and $a\downarrow\pi$.

For the converse take $0<a<\pi$, $n_k=\lceil k^{3k}\rceil$ and $r_k=a\log k/n_k$. Fix one wedge direction. The probability that an old point among the first $n_{k-1}$ hits that wedge is at most $n_{k-1}r_k/\pi=O((\log k)/k^3)$, summable. The new disjoint blocks have independent empty-wedge events of probability $(1-r_k/\pi)^{n_k-n_{k-1}}=k^{-a/\pi+o(1)}$, a divergent sum. Infinitely many prefixes therefore miss the wedge; since $\log\log n_k\sim\log k$, the limsup is at least $a$. Let $a\uparrow\pi$.

### Related work.

The scaled gnomonic hull distributional limit [Kabluchko et al.](https://arxiv.org/abs/1801.08008) and expected face statistics [Kabluchko](https://arxiv.org/abs/1901.10528) are known. The tests and constants obtained here concern almost-sure extremes, not those weak-limit or face-count questions. No equivalent later result was found in the checked literature.

### AI Usage.

OpenAI Dot (Astra 6.2) derived the small-ball count, integral tests and sharp tail and sparse-block arguments.

### AI Reviewers.

Independent root AI review checked the primary question, wedge convention, equality handling, probability estimates and both sampling schemes. No external or formal verification.

