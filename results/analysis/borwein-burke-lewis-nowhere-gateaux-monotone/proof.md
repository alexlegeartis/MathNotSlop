# Arbitrarily near-Lipschitz monotone functions with no Gâteaux derivative (2003)

## The historical question

In (J. M. Borwein, Burke, and Lewis 2004, Examples 12(4), p. 1075), first published online 14 July 2003, the authors ask:

<div class="center">

*“Does there exist a real-valued coordinatewise monotone continuous function on $\ell_2(\mathbb N)$ with no points of Gâteaux differentiability?”*

</div>

Their comparison example has nondifferentiability on a particular order interval, not throughout the space. The same question appears as Conjecture 2 in (J. M. Borwein and Wang 2005, 981), where even an example on $c_0$ would suffice. Below we answer the original $\ell^2$ question.

## The block-median construction

<div class="theorem">

**Theorem 1**. *Let $\omega:[0,\infty)\to[0,\infty)$ be continuous, nondecreasing and concave, with $\omega(0)=0$ and $\omega(r)/r\to\infty$ as $r\downarrow0$. There exists a bounded coordinatewise nondecreasing function $f:c_0\to\mathbb R$ satisfying $$|f(x)-f(y)|\le 5\omega(\|x-y\|_\infty)$$ whose restriction to $\ell^p$ is nowhere Gâteaux differentiable, simultaneously for all $1\le p<\infty$. In particular, $f/5$ has any such prescribed modulus on $\ell^2$. The claim of nowhere differentiability is on the finite $\ell^p$ spaces, not on all of $c_0$.*

</div>

Choose $b_n\uparrow\infty$, for example $b_n=2^n$, and numbers $0<a_n<1$ decreasing to zero with $a_{n+1}<a_n/2$. Set $w_n=b_n a_n$. We may choose $a_n$ inductively so small that $$w_{n+1}\le w_n/2,\qquad
 \frac{\omega(a_n)}{a_n}\ge\sum_{k\le n}b_k.$$ Partition the coordinates into disjoint consecutive blocks $B_n$ of odd cardinalities $N_n\ge a_n^{-n^2}$. Let $m_n(x)$ be the median of the real coordinates in $B_n$, and $\psi(t)=\max(-1,\min(1,t))$. Define $$\boxed{\quad f(x)=\sum_{n\ge1}w_n\psi(m_n(x)/a_n).\quad}$$ Uniform convergence follows from $\sum_n w_n<\infty$; the function is bounded and coordinatewise nondecreasing.

The median is $1$-Lipschitz in the maximum norm, by shifting all coordinates up or down by their maximum perturbation. Therefore $$|f(x)-f(y)|\le\sum_n w_n\min(2,r/a_n),
       \qquad r=\|x-y\|_\infty.$$ For $a_{n+1}\le r\le a_n$, the portion with $k\le n$ is bounded by $$r\sum_{k\le n}b_k\le r\frac{\omega(a_n)}{a_n}\le\omega(r)$$ using concavity. The tail has bound $$2\sum_{k>n}w_k\le4w_{n+1}\le4\omega(a_{n+1})\le4\omega(r).$$ For $r\ge a_1$ the bound $2\sum w_k\le4\omega(a_1)$ suffices. Thus the asserted modulus holds globally.

## No points of Gâteaux differentiability

Fix a finite $p\ge1$ and $x\in\ell^p$. At least half the coordinates in block $B_n$ have absolute value at least $|m_n(x)|$ (the upper half if the median is nonnegative, the lower half otherwise). Consequently $$|m_n(x)|\le (2/N_n)^{1/p}\|x_{B_n}\|_p
          \le (2/N_n)^{1/p}\|x\|_p .$$ Our block sizes ensure $(2/N_n)^{1/p}/a_n\to0$ for each finite $p$. Thus $|m_n(x)|<a_n/2$ for all sufficiently large $n$, and clipping is linear near these medians. Call such blocks active.

Suppose some active median is tied across $q\ge2$ coordinates. On directions $h$ supported in the tied coordinates of this block, the right directional derivative of the median is the corresponding order statistic of the $q$ entries of $h$. This follows because the other finitely many coordinates, if present, remain strictly below or above the tied group for sufficiently small perturbations. The order-statistic map cannot be linear: by permutation symmetry a linear form would be $c\sum_i h_i$, and evaluation on the all-ones direction forces $c=1/q$. But on any unit coordinate direction the order statistic is either zero or one, not $1/q$. All other blocks are unchanged, and the active clipping is linear. Thus $f$ has no Gâteaux derivative at $x$.

Otherwise the medians of all sufficiently large active blocks are unique. Let $i_n$ be the unique median coordinate. For sufficiently small $|t|$, perturbing this coordinate alone keeps it the median and keeps clipping linear. Hence $$\lim_{t\to0}\frac{f(x+te_{i_n})-f(x)}t
       =\frac{w_n}{a_n}=b_n\longrightarrow\infty .$$ A bounded linear Gâteaux derivative cannot have unbounded values on unit vectors. In fact there is an infinite right directional derivative: choose a subsequence $n_j$ with $b_{n_j}\ge2^j$, and set $h_{i_{n_j}}=2^{-j}$, all other coordinates zero. Then $h\in\ell^p$, $h\ge0$, and all block increments for $t>0$ are nonnegative. The lower limit of the complete difference quotient dominates the sum of the limiting quotients for any first $J$ selected blocks, at least $J$. It is therefore $+\infty$. This exhausts the possibilities and proves the theorem.

For a particularly simple explicit $\ell^2$ example one may take $a_n=4^{-n}$, $w_n=2^{-n}$, and $N_n=2\cdot64^n+1$. The active slopes are $2^n$, while the direct estimate $\sum_n2^{-n}\min(2,4^n r)=O(\sqrt r)$ gives a bounded globally $1/2$-Hölder example.

## Related Work

The modulus threshold is sharp in the Lipschitz-versus-non-Lipschitz sense: the classical real-valued Lipschitz differentiability theorem in separable Banach spaces ensures some Gâteaux differentiability points. Thus no locally Lipschitz function on any nonempty open subset could have the proposed nowhere property there. Every concave strictly non-Lipschitz modulus, however, permits the construction above.

Strict monotonicity can also be arranged by adding the bounded Lipschitz strictly coordinatewise increasing function $\sum_{i\ge1}2^{-i}\arctan x_i$ and rescaling. This added function is Gâteaux differentiable everywhere on each $\ell^p$ by dominated convergence and defines a bounded linear derivative. It cannot remove the nowhere differentiability, and its modulus is $O(\omega)$ (using boundedness for large distances).

The earlier examples of Borwein and Goebel (J. Borwein and Goebel 2002) give nondifferentiability on the negative cone or a dense subset of $c_0$, and nowhere examples on the nonseparable space $\ell^\infty$. The original BBL comparison is also restricted to an order interval. In contrast, each point of the requested separable Hilbert space is covered by our block-size estimate. Results requiring a cone with nonempty interior are different; in particular, Conjecture 1 of (J. M. Borwein and Wang 2005) about such cones has prior work (Lindenstrauss, Preiss, and Tišer 2010, 2012) and is not addressed as a new question here. No absolute priority is claimed.

## AI Usage

An OpenAI Dot research agent derived the clipped median construction, the modulus estimate, and the complete tie and unique-median arguments.

## AI Reviewers

A separate OpenAI Dot parent independently reviewed both historical primary clauses and the proof, including block cardinality, modulus split, tie symmetry, unit slopes and infinite right derivative. No human verification or formalization is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-bbl2004" class="csl-entry">

Borwein, Jonathan M., James V. Burke, and Adrian S. Lewis. 2004. “Differentiability of Cone-Monotone Functions on Separable Banach Space.” *Proceedings of the American Mathematical Society* 132 (4): 1067–76. <https://doi.org/10.1090/S0002-9939-03-07149-1>.

</div>

<div id="ref-bw2005" class="csl-entry">

Borwein, Jonathan M., and Xianfu Wang. 2005. “Cone-Monotone Functions: Differentiability and Continuity.” *Canadian Journal of Mathematics* 57 (5): 961–82. <https://doi.org/10.4153/CJM-2005-037-5>.

</div>

<div id="ref-bg2002" class="csl-entry">

Borwein, Jonathan, and Rafal Goebel. 2002. “On the Nondifferentiability of Cone-Monotone Functions in Banach Spaces.” <https://webpages.math.luc.edu/~rgoebel1/publications/journals/BorweinGoebel_ConeMonotone.pdf>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-lpt2010" class="csl-entry">

Lindenstrauss, Joram, David Preiss, and Jaroslav Tišer. 2010. “Fréchet Differentiability of Lipschitz Functions via a Variational Principle.” *Journal of the European Mathematical Society* 12 (2): 385–412. <https://doi.org/10.4171/JEMS/202>.

</div>

<div id="ref-lpt2012" class="csl-entry">

———. 2012. *Fréchet Differentiability of Lipschitz Functions and Porous Sets in Banach Spaces*. Vol. 179. Annals of Mathematics Studies. Princeton University Press. <https://doi.org/10.23943/princeton/9780691153551.003.0012>.

</div>

</div>
