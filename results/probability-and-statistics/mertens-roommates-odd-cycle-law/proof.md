# Original conjecture

Each of $n$ participants independently ranks the other $n-1$ participants in uniform strict order. A stable permutation is one in which every vertex weakly prefers its predecessor to its successor, and no pair not adjacent along a cycle prefers each other to their respective successors. A singleton, if allowed, has its own vertex as least preferred successor. A stable matching is a stable permutation of transpositions. Tan (Tan 1991) proved existence of stable permutations, invariance of their odd cycles, and independent resolution of each even cycle into either of its two alternating matchings.

Mertens uses $n_{\mathrm{odd}}$ for the total length of the invariant odd cycles and makes the following conjecture about random instances.

> $$\mathbb E n_{\mathrm{odd}}=\Theta\!\left(\sqrt{n/\ln n}\right),$$ where “$\mathbb E$ denotes the average conditioned on unsolvable instances.” *S. Mertens (2005), Conjecture 2, Eq. (9), p. 6 (Mertens 2005).*

The numerical fit in Figure 4 is not needed here. This question is distinct from his Conjecture 1 on the probability of solvability.



**Theorem 1**. *Let $U$ have the $\mathrm{Beta}(1/2,1/2)$ law and let $R$ be independent with $\mathbb P(R>y)=e^{-y^2/2}$ for $y\ge0$. Then $N_n/\sqrt n$ converges in distribution to $UR$, with convergence of all positive integer moments. For even $n$, the same holds conditional on unsolvability. In particular, $$\mathbb E[N_n\mid\text{unsolvable}]\sim\sqrt{\pi/8}\sqrt n.$$*



# A pointwise identity

For a stable permutation $\pi$, let $e(\pi)$ count its even cycles of length at least four. For every fixed instance $I$ we claim $$\label{signed}
 x^{N(I)}=\sum_{\pi\text{ stable for }I}(-1)^{e(\pi)}x^{N(\pi)}.$$ By odd-cycle invariance all monomials have the same exponent. To show that the signs sum to one, fix those odd cycles and delete their vertices. At a remaining vertex $y$, whenever a deleted vertex $z$ prefers $y$ to its own fixed successor, remove all partners that $y$ ranks below $z$. Retain only mutually acceptable pairs. The even stable permutations of this incomplete instance are exactly the residual parts of the original stable permutations: retained partners preclude odd-to-residual blocks, and any deleted residual edge is ranked below every retained partner at at least one endpoint. Resolving the even cycles of one original stable permutation provides a perfect stable matching of the incomplete instance.

Append all unacceptable partners at the bottoms of the lists in arbitrary order. A perfect stable matching using only acceptable partners stays stable. Conversely, deleting unacceptable edges from any stable matching of the completed instance gives a stable partial matching for the incomplete instance. It must be perfect: an alternating path in its difference with a perfect stable matching, from an unmatched vertex to another unmatched vertex, forces successive strict preferences until its last edge blocks the partial matching. Thus every stable matching of the completion uses only acceptable edges. By Tan’s invariance the completion has no stable odd cycles. Every cyclic edge of a stable permutation there appears in an alternating resolution and is therefore acceptable. The complete-instance signed identity of Young and Studebaker (Young and Studebaker 2026, Theorem A.1) applies to precisely the residual permutations. It yields the required sign sum (also $1$ for the empty residual instance), proving <a href="#signed" data-reference-type="eqref" data-reference="signed">[signed]</a>.

# Stability kernels

For a permutation without a singleton, denote its long vertices (cycles of length at least three) by $A$, their number by $m$, their simple undirected cycle graph by $H$, and the matching on the remaining vertices by $B$. The stability probability, by conditioning on independent uniform successor scores, is $$\label{kernel}
 p_H=\int_{[0,1]^n}\prod_{i\in A}x_i
                    \prod_{\{i,j\}\notin B\cup H}(1-x_ix_j)\,dx .$$ A predecessor score at a long vertex must be below its successor score; the other factors exclude off-cycle blocks. This is the stability integral in (Mertens 2015, Proposition 3.1). Triangles are included as three undirected edges each.

Write $S=\sum x_i$ and $q=\sum x_i^2$. The reference integral on the positive orthant is $$J_{n,m}=\int e^{-S^2/2}\prod_{i\in A}x_i\,dx
          =\frac{1}{(n+m-1)!!}.$$ Indeed, $S^2$ has $\chi^2_{n+m}$ law under the normalized integral, independently of $(x_i/S)$, which is Dirichlet with parameters $2$ on $A$ and $1$ elsewhere. The cube integrand divided by this reference density is bounded by an absolute constant. To see it, for any excluded edge set $D$ of maximum degree two, the first two terms of $\log(1-z)$ bound the logarithm of the ratio by $$\tfrac12q+\sum_D x_ix_j-\tfrac14 q^2+
 \tfrac14\sum_i x_i^4+\tfrac12\sum_D x_i^2x_j^2
 \ \le\ \tfrac94q-\tfrac14q^2 .$$ Here $\sum_D x_ix_j\le q$, $\sum_D x_i^2x_j^2\le\sum_i x_i^4$, and $0\le x_i\le1$. This is the same Gaussian comparison as in (Young and Studebaker 2026, Lemma 3.1).

Uniformly in $m$, the reference probability of the complement of $$G=\{S\le 2\sqrt n,\ \max_i(x_i/S)\le (\log n)^2/n\}$$ is $O(e^{-c\log^2 n})$, by the chi-squared tail bound and the beta marginal tails (parameters $1$ or $2$ in the first position). For all sufficiently large $n$, $G$ lies in the cube. On $G$ put $a=2(\log n)^2/\sqrt n$, so that $x_i\le a$. If $m\le \sqrt n\log n$, then uniformly on $G$, $$\prod_{\{i,j\}\in H}(1-x_ix_j)^{-1}
 =1+\sum_{\{i,j\}\in H}x_ix_j+O(m^2a^4).$$ The remaining integrand $W=\prod_{i\in A}x_i\prod_{\{i,j\}\notin B}(1-x_ix_j)$ and $G$ are symmetric in $A$. Since $H$ has exactly $m$ edges, the integral of the displayed linear approximation against $W$ is a common number $b_{n,m}$, depending only on $n,m$. For $m=0$ the linear term is absent. Thus $$\begin{aligned}
 p_H&=b_{n,m}+O\!\left(J_{n,m}\big[m^2 n^{-2}\log^8 n
                                  +e^{-c\log^2 n}\big]\right),\label{error}\\
 b_{n,m}/J_{n,m}&=e^{1/2}+o(1)\label{ratio}
\end{aligned}$$ uniformly in this range. For <a href="#ratio" data-reference-type="eqref" data-reference="ratio">[ratio]</a>, the logarithm of $W/(e^{-S^2/2}\prod_{i\in A}x_i)$ is $q/2+\sum_B x_ix_j-q^2/4+o_{\mathbb P}(1)$ on $G$. The quadratic sum is obtained from the second logarithm term; the remainder is bounded by $O(a^2(q+q^2+\sum_B x_ix_j))$. The Dirichlet moment formula gives respective means $(2n+4m)/(n+m+1)$ for $q$ and $(n-m)/(2(n+m+1))$ for $\sum_B x_ix_j$, and variances $O(1/n)$, as in (Young and Studebaker 2026, Lemma 3.3). Thus the logarithm tends to $1/2$; the uniform comparison gives convergence of the normalized integral. The linear term costs at most $ma^2=o(1)$ times the same uniformly bounded ratio. The common-profile argument is that of (Young and Studebaker 2026, Propositions 4.1–4.2), here with triangles and odd cycles retained.

There cannot be two singletons, since they would block. A single fixed singleton adds factors $\prod_i(1-x_i)\le e^{-S}$ to the integral for the other $n-1$ vertices. The same comparison and the chi-squared lower-tail estimate give the extra uniform factor $O(e^{-c\sqrt n})$ times $J_{n-1,m}$. For $N$ vertices partitioned into $m$ long vertices and a matching complement, the number of such permutations times $J_{N,m}$ is bounded by $$\label{A}
 A_{N,m}=\frac{N!}{(N-m)!}\frac{(N-m-1)!!}{(N+m-1)!!}
 \quad(m\equiv N\bmod 2).$$ Indeed, use at most $m!$ permutations on prescribed long labels and $(-1)!!=1$. The value is $1$ at the first allowable $m$, and the ratio at a two-step increment is $(N-m)/(N+m+1)$. Summing over the singleton labels and masses gives $O(n^2e^{-c\sqrt n})$, negligible even after multiplication by any fixed power of $n$. Hence singletons do not affect the limit.

# Signed moments

On prescribed long labels, the exponential generating function with a sign for every even cycle and a mark $x$ on every odd-cycle vertex is $$\Phi(z,x)=\exp\left(-\sum_{j\ge2}\frac{z^{2j}}{2j}
                     +\sum_{j\ge1}\frac{(xz)^{2j+1}}{2j+1}\right)
   =e^{z^2/2-xz}(1-z^2)^{1/2}
                      \left(\frac{1+xz}{1-xz}\right)^{1/2}.$$ A directed cycle of length $d$ contributes $1/d$. Put $c_{m,r}=[z^m]\partial_x^r\Phi(z,1)$ for $r\ge1$. At $x=1$, $\Phi(z,1)=e^{z^2/2-z}(1+z)$. Its $r$-th $x$ derivative at $1$ is this expression times a rational function. At $z=1$ the highest pole comes from differentiating $(1-xz)^{-1/2}$ $r$ times. At $z=-1$ its order is at most $r-1$, owing to the prefactor $1+z$. Removal of both principal parts leaves an entire function, so $$\label{pole}
 c_{m,r}\sim \frac{2 e^{-1/2}(1/2)^{\overline r}}{(r-1)!}\,m^{r-1},
 \qquad |c_{m,r}|\le C_r(m+1)^{r-1}.$$ The notation $u^{\overline r}$ means the rising factorial. For $r=1$ the derivative is $e^{z^2/2-z}z^3/(1-z)$.

Differentiate <a href="#signed" data-reference-type="eqref" data-reference="signed">[signed]</a> and sum over instances. Replacing the grouped stability kernels by the common profile gives $$\label{mom}
 \mathbb E(N_n)_r =
 e^{1/2}\sum_{\substack{0\le m\le n\\m\equiv n\bmod 2}}
               A_{n,m}c_{m,r}+o(n^{r/2}),$$ where $(N_n)_r$ is a falling factorial. For the error, <a href="#A" data-reference-type="eqref" data-reference="A">[A]</a> bounds $A_{n,m}$ by $C e^{-c m^2/n}$. An unsigned factorial mark costs at most $m^r$. The tail past $\sqrt n\log n$ is negligible by this Gaussian bound and the uniform comparison with $J_{n,m}$. In the retained range the error in <a href="#error" data-reference-type="eqref" data-reference="error">[error]</a> contributes at most $$O\left(n^{-2}\log^8 n\sum_m m^{r+2}e^{-c m^2/n}\right)+o(1)
 =o(n^{r/2}).$$ The polynomial bound in <a href="#pole" data-reference-type="eqref" data-reference="pole">[pole]</a> then permits replacement of $b_{n,m}/J_{n,m}$ by $e^{1/2}$ with cost $o(n^{r/2})$, proving <a href="#mom" data-reference-type="eqref" data-reference="mom">[mom]</a>.

The ratio product in <a href="#A" data-reference-type="eqref" data-reference="A">[A]</a> gives $\log A_{n,m}=-m^2/(2n)+o(1)$ uniformly on bounded $m/\sqrt n$ intervals. This follows by expanding the successive logarithms $\log[(n-j)/(n+j+1)]$ in the appropriate parity. The Gaussian majorant extends the parity-two Riemann sum to the half-line. Applying <a href="#pole" data-reference-type="eqref" data-reference="pole">[pole]</a> in <a href="#mom" data-reference-type="eqref" data-reference="mom">[mom]</a> yields $$\lim_{n\to\infty}\frac{\mathbb E(N_n)_r}{n^{r/2}}
   =\frac{(1/2)^{\overline r}}{(r-1)!}
           \int_0^\infty y^{r-1}e^{-y^2/2}\,dy
   =\mathbb E[U^r]\mathbb E[R^r].$$ The lower factorial moments control the difference from ordinary moments, and $UR\le R$ is moment determinate by exponential integrability. This proves the unconditioned convergence. Since $UR$ has no atom at zero, $\mathbb P(N_n=0)\to0$. For even $n$, Tan’s resolutions identify this event with solvability. Conditioning on its complement changes the law by $o(1)$ in total variation and divides each positive moment by $1-o(1)$. The mean constant is $\mathbb E U\,\mathbb E R=\sqrt{\pi/8}$.

# Related Work

Glitzner and Manlove (Glitzner and Manlove 2025, sec. 4) revisited this precise conjecture numerically. Pittel (Pittel 2017) studied expected counts of stable partitions with odd cycles and probability bounds, rather than this limiting invariant-mass law. We use Tan’s theory and the stability integrals above. In particular, Young and Studebaker supplied the signed identity and the Gaussian–Dirichlet common-structure method for their study of solvability. Our proof applies those ingredients to factorial markings of odd mass and does not use or revisit their final solvability asymptotic. The vanishing solvability probability was already proved independently by Chin and Michelen (Chin and Michelen 2026).

# AI Usage

OpenAI Dot developed the residual-instance marking identity, the odd-cycle common-kernel reduction and the factorial-moment extraction that identifies the arcsine–Rayleigh product.

# AI Reviewers

An independent OpenAI Dot pass checked the exact original conditioning, the acceptable-list reduction and the cited signed identity, the triangle and singleton error bounds, and the pole extraction and limit moments.





Chin, Byron, and Marcus Michelen. 2026. “The Random Stable Roommates Problem Typically Has No Solution.” <https://arxiv.org/abs/2601.07612>.





Glitzner, Frederik, and David Manlove. 2025. “Perspectives on Unsolvability in the Roommates Problem.” <https://arxiv.org/html/2505.06717v3>.





Mertens, Stephan. 2005. “Random Stable Matchings.” *Journal of Statistical Mechanics: Theory and Experiment*, P10008. <https://doi.org/10.1088/1742-5468/2005/10/P10008>.





———. 2015. “Small Random Instances of the Stable Roommates Problem.” <https://arxiv.org/abs/1502.06635>.





Pittel, Boris. 2017. “On Random Stable Partitions.” <https://arxiv.org/abs/1705.08340>.





Tan, Jimmy J. M. 1991. “A Necessary and Sufficient Condition for the Existence of a Complete Stable Matching.” *Journal of Algorithms* 12 (1): 154–78. <https://doi.org/10.1016/0196-6774(91)90028-W>.





Young, Caden, and Ian Studebaker. 2026. “Sharp Asymptotics for the Solvability Probability of Random Stable Roommates.” <https://arxiv.org/abs/2610.07741>.




