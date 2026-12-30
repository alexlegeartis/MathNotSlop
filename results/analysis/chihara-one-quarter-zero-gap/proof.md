# A zero-free interval in the one-quarter class (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

An orthogonal polynomial sequence in the one-quarter class can have its extreme zeros diverging to both infinities while every polynomial has no zero in a common interval. We construct such a sequence with a determinate Hamburger moment problem. This gives a negative answer to the unrestricted extension of Blumenthal's zero-density theorem asked by Chihara in 2015.

## Original question

Consider the monic orthogonal polynomials defined by

$$
P_n(x)=(x-c_n)P_{n-1}(x)-\lambda_n P_{n-2}(x),\qquad P_{-1}=0,\quad P_0=1,
$$

where $c_n\in\mathbb R$ and $\lambda_n>0$. The one-quarter class is specified by

$$
c_n\to+\infty,\qquad
\frac{\lambda_{n+1}}{c_nc_{n+1}}\to\frac14.
\tag{1}
$$

Write $x_{n,1}<\dots<x_{n,n}$ for the zeros of $P_n$ and set

$$
\xi_i=\lim_{n\to\infty}x_{n,i},\quad
\eta_j=\lim_{n\to\infty}x_{n,n-j+1},\quad
\sigma=\lim_{i\to\infty}\xi_i,\quad
\tau=\lim_{j\to\infty}\eta_j.
$$

These limits exist in the extended real line by interlacing. In the one-quarter class, $\tau=+\infty$. Chihara had proved that for finite $\sigma$ the set of all polynomial zeros is dense in $[\sigma,\infty)$. For the case $\sigma=-\infty$, he asked:

> Is there an analog of Blumenthal's theorem for this case?

[Ted Chihara, OPSFA13, 4 June 2015; published 2016, Section 2, p. 2](https://sigma-journal.com/2016/071/sigma16-071.pdf#page=2) [1].

We prove that the unrestricted extension of the stated density conclusion to $\mathbb R$ is false, even for a determinate moment problem. This does not rule out analogues with additional hypotheses.

## Result and proof

**Theorem 1.** There exist positive sequences $(c_n)$ and $(\lambda_n)$ defining a determinate Hamburger orthogonal polynomial sequence in the class (1). For every fixed $i,j\ge1$, $\xi_i=-\infty$ and $\eta_j=+\infty$. Nevertheless $P_n(x)\ne0$ for every $n\ge1$ and every $x\in[-1,1]$.

The construction alternates blocks that keep the determinant nonzero with blocks that introduce large negative eigenvalues. The lengths of the first blocks also ensure determinacy.

### Jacobi matrices

Choose $c_n,w_n>0$ and put $a_n=w_n\sqrt{c_nc_{n+1}}$, $\lambda_{n+1}=a_n^2$ (with $\lambda_1>0$ arbitrary). Let $J_N$ be the $N$ by $N$ symmetric tridiagonal matrix with diagonal $c_1,\ldots,c_N$ and adjacent entries $a_1,\ldots,a_{N-1}$. The determinant recurrence gives $P_N(x)=\det(xI-J_N)$, and Favard's theorem guarantees orthogonality with respect to a positive measure having all moments and infinite support.

For $C_N=\operatorname{diag}(c_1,\ldots,c_N)$, the matrix $C_N^{-1/2}(J_N-xI)C_N^{-1/2}$ has diagonal $1-x/c_n$ and adjacent entries $w_n$. Its elimination pivots are

$$
r_1(x)=1-x/c_1,\qquad r_{n+1}(x)=1-x/c_{n+1}-w_n^2/r_n(x).
\tag{2}
$$

If all are defined and nonzero, their product is the determinant of the normalized matrix. The pivots depend only on the corresponding initial segment.

Take $c_1=100$, so for $|x|\le1$ the first pivot belongs to $J_0^*=[0.99,1.01]$. To extend an initial segment ending at vertex $n$ by a block of $H$ new vertices, prescribe $c_{n+1},\ldots,c_{n+H}$ and $w_n,\ldots,w_{n+H-1}$. This includes the entering edge of every block.

### Rotation blocks

For $k\ge1$ put $p_k=1/2+1/(2k+1)$. Choose $\delta_k>0$ small enough that both $I_k=[p_k-\delta_k,p_k+\delta_k]$ and $J_k^*=[p_k-2\delta_k,p_k+2\delta_k]$ lie in $(1/2,1)$, and $1/(2(r-1/2))\in(k+3/8,k+5/8)$ for $r\in I_k$.

For an integer $L\ge3$, put $\theta=\pi/L$, $t=1/(2\cos\theta)$, and consider $T(r)=1-t^2/r$. If $r>1/2$, take

$$
\phi=\arctan\frac{t\sin\theta}{r-1/2}\in(0,\pi/2).
$$

Then $r=t\sin(\phi+\theta)/\sin\phi$. The sine addition recurrence gives

$$
T^m(r)=t\frac{\sin(\phi+(m+1)\theta)}{\sin(\phi+m\theta)}
\tag{3}
$$

whenever the quotients are defined. As $L\to\infty$, $\phi/\theta\to1/(2(r-1/2))$ uniformly on $I_k$. Choose an integer $L_k\ge k+3$ so that $\phi/\theta\in(k+1/4,k+3/4)$ for all $r\in I_k$, with $\theta_k=\pi/L_k$ and $t_k=1/(2\cos\theta_k)$. No argument of either sine in (3) can be an integer multiple of $\pi$ for integral $m$. All iterates through $m=L_k$ are finite and nonzero, and $T^{L_k}(r)=r$.

The finite cycle persists under small constant perturbations. Define

$$
Q_0(r,e)=r,\qquad Q_{m+1}(r,e)=1+e-t_k^2/Q_m(r,e).
$$

On $I_k\times\{0\}$ all these functions through $m=L_k$ are continuous and nonzero. Induction and compactness give $\epsilon_k>0$ such that all remain continuous and nonzero on $I_k\times[-\epsilon_k,\epsilon_k]$. By reducing $\epsilon_k$, uniform continuity gives

$$
|Q_{L_k}(r,e)-r|<\delta_k
\quad(r\in I_k,\ |e|\le\epsilon_k).
$$

Choose $B_k\ge k$ so large that $B_k>1/\epsilon_k$ and

$$
B_k\gamma_k\ge k,\qquad \gamma_k=2t_k\cos\frac{\pi}{L_k+1}-1>0.
\tag{4}
$$

The positivity follows from $\cos(\pi/(L_k+1))>\cos(\pi/L_k)$. The kth rotation block consists of $L_k$ new vertices with $c=B_k$ and entering and internal $w=t_k$. If the entering pivot belongs to $I_k$ for every $|x|\le1$, the new pivots in (2) are $Q_m(r(x),-x/B_k)$ for $1\le m\le L_k$. They are all nonzero and the last lies in $J_k^*$.

### Reset blocks

Before the kth rotation block, insert a reset block that takes the previous endpoint from $J_{k-1}^*$ to $I_k$. Set $s_k=\sqrt{p_k(1-p_k)}$. Choose $A_k\ge k$ sufficiently large that the map $S_x(r)=1-x/A_k-s_k^2/r$ has two fixed points

$$
R_\pm(x)=\frac{1-x/A_k\pm\sqrt{(1-x/A_k)^2-4s_k^2}}{2}
$$

with $0<R_-(x)<1/2<R_+(x)$ and $|R_+(x)-p_k|<\delta_k/2$ for every $|x|\le1$. This follows by continuity because at $1/A_k=0$ the roots are $1-p_k$ and $p_k$.

For $r>1/2$, the map is increasing and

$$
S_x(r)-r=-\frac{(r-R_+(x))(r-R_-(x))}{r}.
$$

Thus iteration remains between the initial $r$ and $R_+(x)$, above $1/2$, and converges monotonically to $R_+(x)$. On $[-1,1]\times J_{k-1}^*$ the errors $|S_x^m(r)-R_+(x)|$ are continuous and nonincreasing in $m$ and converge pointwise to zero. Dini's theorem gives uniform convergence. Choose an integer $H_k\ge A_k+1$ such that this error is less than $\delta_k/2$ after $H_k$ iterations on that set.

The reset block has $H_k$ new vertices with $c=A_k$ and entering and internal $w=s_k$. By (2) all its pivots are positive for $|x|\le1$, and its last pivot belongs to $I_k$. Inductively, every finite initial segment of the alternating construction has nonzero pivots throughout $[-1,1]$. This gives the asserted common zero-free interval.

### Determinacy and the one-quarter limit

Each pair of blocks is finite, all its diagonal entries are at least $k$, and both $s_k,t_k$ tend to $1/2$. The entering-edge convention ensures that every $w_n$ has one of these values. Hence $c_n\to\infty$ and $\lambda_{n+1}/(c_nc_{n+1})=w_n^2\to1/4$.

The $H_k-1$ internal edges of the kth reset block have $a_n=s_k A_k$. Consequently

$$
\sum_{n=1}^\infty\frac1{a_n}
\ge\sum_{k=1}^\infty\frac{H_k-1}{s_k A_k}
\ge\sum_{k=1}^\infty\frac1{s_k}=\infty.
$$

Carleman's criterion makes the Hamburger moment problem determinate [4, p. 130].

### The two extreme limits

Restrict $J_N$ to the $L_k$ new vertices of a complete rotation block. This tridiagonal matrix has diagonal $B_k$ and adjacent entries $B_kt_k$. Its sine eigenvectors give the least eigenvalue

$$
B_k\left(1-2t_k\cos\frac{\pi}{L_k+1}\right)
=-B_k\gamma_k\le-k.
$$

Take a corresponding unit vector and extend it by zero to every $J_N$ containing the block. Its Rayleigh quotient is unchanged. Vectors from distinct rotation blocks have disjoint supports separated by reset vertices, so the mixed quadratic forms vanish. For fixed $i$ and $M>0$, choose $i$ distinct rotation blocks with $k\ge M$. Their span has every Rayleigh quotient at most $-M$ for all sufficiently large $N$. The min-max principle gives $x_{N,i}\le-M$ in every such matrix, so $\xi_i=-\infty$.

Likewise choose $j$ pairwise nonadjacent coordinate vertices in sufficiently late reset blocks with $c_n\ge M$. Their span has every Rayleigh quotient at least $M$. Hence $x_{N,N-j+1}\ge M$ for all sufficiently large $N$, proving $\eta_j=+\infty$. This completes the proof.

## Related Work

Chihara's earlier theorem [2, Theorem 3.1, p. 627] already shows that for any prescribed $c_n\to+\infty$ one can choose positive $\lambda_n$ in the one-quarter class with $\sigma=-\infty$ (or $\sigma=+\infty$). His discussion on p. 628 and Theorem 3.5 on p. 629 also treat explicit examples with rapidly growing diagonal coefficients; their spectral behavior is left open in that discussion. The survey [4, Theorem 5.4] repeats the existence result. The novelty of Theorem 1 is not the extreme limits themselves, but their coexistence with a common interval missed by *every* polynomial zero and a determinate moment problem. Chihara's discrete-spectrum results [3, Theorems 1–2] use sign-changing unbounded diagonals and either an absolute ratio below $1/4$ or a ratio tending to zero.

The finite-$\sigma$ zero-density theorem is [4, Theorem 5.2]; the corresponding spectral question with an additional monotonicity condition was settled by Świderski [5, Section 5.2], as the questioner notes. More recent results for regularly growing Jacobi coefficients [7, Theorem 2.11] distinguish the whole-real-line absolutely continuous case from other spectral regimes. They require regular coefficient asymptotics not imposed in (1); discrete spectra of limit-circle extensions are also different from a common gap in the finite zeros of a determinate system.

The subsequent question in Section 2 of the 2016 report concerns other examples with spectral support equal to $\mathbb R$. It is distinct from the zero-density question. Świderski and Trojan [6, Example 1.3] already give one-quarter Jacobi parameters with self-adjoint operator and absolutely continuous spectrum equal to $\mathbb R$. We make no novelty claim for that second question.

## AI Usage

OpenAI Dot led the research, construction, and preparation of the proof.

## AI Reviewers

A separate OpenAI Dot reviewer checked the mathematical proof, original question, and scope of prior results, including the 1982 and 1984 papers of Chihara.

## References

1. H. S. Cohl, ed., *Report from the Open Problems Session at OPSFA13*. SIGMA 12 (2016), 071, 13 pp. [DOI](https://doi.org/10.3842/SIGMA.2016.071), [arXiv:1607.06196](https://arxiv.org/abs/1607.06196).
2. T. S. Chihara, *Spectral properties of orthogonal polynomials on unbounded sets*. Transactions of the American Mathematical Society 270 (1982), 623–639. [DOI](https://doi.org/10.1090/S0002-9947-1982-0645334-4).
3. T. S. Chihara, *Orthogonal polynomials with discrete spectra on the real line*. Journal of Approximation Theory 42 (1984), 97–105. [DOI](https://doi.org/10.1016/0021-9045(84)90059-5).
4. T. S. Chihara, *The one-quarter class of orthogonal polynomials*. Rocky Mountain Journal of Mathematics 21 (1991), 121–137. [DOI](https://doi.org/10.1216/rmjm/1181072999).
5. G. Świderski, *Spectral properties of unbounded Jacobi matrices with almost monotonic weights*. Constructive Approximation 44 (2016), 141–157. [DOI](https://doi.org/10.1007/s00365-015-9308-0), [arXiv:1501.03420](https://arxiv.org/abs/1501.03420).
6. G. Świderski and B. Trojan, *Orthogonal polynomials with periodically modulated recurrence coefficients in the Jordan block case II*. Constructive Approximation 58 (2023), 615–686. [DOI](https://doi.org/10.1007/s00365-023-09656-y), [arXiv:2107.11154](https://arxiv.org/abs/2107.11154).
7. D. R. Yafaev, *Spectral theory of Jacobi operators with increasing coefficients. The critical case*. Journal of Spectral Theory 13 (2023), 1393–1444. [DOI](https://doi.org/10.4171/JST/481), [arXiv:2305.19680](https://arxiv.org/abs/2305.19680).
