# Real-Rooted Trigonometric Systems without a Lee–Yang Representation

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Alon, Kummer, Kurasov and Vinzant asked whether the common zeros of every real-rooted trigonometric system admit a Lee–Yang representation. We give a counterexample with simple, uniformly separated and relatively dense zeros in every dimension at least two. More generally, we characterize which vertical displacements of the integer lattice defined by rational functions on the unit circle admit such a representation. Any zero or pole off the circle, other than zero or infinity, forces a direction of logarithmic growth forbidden by the Lee–Yang condition.

## 1. The question and the example

Write $e(t)=\exp(2\pi i t)$, also applied coordinatewise, and $\mathbb T=\{z\in\mathbb C:|z|=1\}$. A system of trigonometric polynomials on $\mathbb C^d$ is real-rooted if all its common zeros lie in $\mathbb R^d$ [1, Remark 2.4]. Alon, Kummer, Kurasov and Vinzant ask in [1, §2.4, Question (5)] whether the zero set must have the form

$$
\Lambda(X,L)=\{u\in\mathbb C^d:e(Lu)\in X\},
$$

where $N\ge d$, $L\in\mathbb R^{N\times d}$ has positive maximal minors in increasing row order, and $X\subset(\mathbb P^1)^N$ is a Lee–Yang variety of codimension $d$. The question concerns the set of zeros, with no multiplicity, genericity or Fourier hypothesis. Wei's inverse theorem for Fourier quasicrystals explicitly distinguishes this case [2, §13].

Fix $d\ge2$ and irrational $\alpha>0$. In coordinates $(x,y,x_3,\ldots,x_d)$ consider

$$
\sin\pi x=0,\qquad 2\sin\pi y-\sin(\pi y+2\pi\alpha x)=0,
 \qquad \sin\pi x_j=0\quad(3\le j\le d). \tag{1}
$$

The first and last equations force $x=n$ and $x_j=n_j$ to be integers. Multiplying the middle equation by $2i\exp(\pi i y)$ gives

$$
(2-e(\alpha n))e(y)=2-e(-\alpha n).
$$

$2-e(\pm\alpha n)$ are nonzero conjugates, so $y$ is real and unique modulo $\mathbb Z$. The derivative in $y$ is nonzero, so the triangular Jacobian of (1) is invertible. The zeros form a Delone set: distinct zeros are at least one unit apart, and rounding the integer coordinates first and then choosing the nearest admissible $y$ gives covering radius at most $\sqrt d/2$.

In fact the frequencies in (1) are integer combinations of the rationally independent rows

$$
\tfrac12 u_1,\ldots,\tfrac12 u_d,\qquad
 (-1)^{d-1}\alpha u_1 + \tfrac12\sum_{j=2}^d(-1)^{d-j}u_j
$$

where $u_j$ are the standard basis vectors. All maximal minors are positive: deleting row $j\le d$ gives the sign $(-1)^{d-j}$ times the sign of the last row's $j$th coordinate. Thus the equations are Laurent polynomials in the corresponding exponentials; monomials clear denominators without changing any zeros.

More generally, for a rational function $R$ without poles on $\mathbb T$ and with $|R|=1$ there, put

$$
\Gamma_R=\{(n,y,n_3,\ldots,n_d)\in\mathbb Z\times\mathbb R\times\mathbb Z^{d-2}:
             e(y)=R(e(\alpha n))\}.
$$

**Theorem 1.** There exist $N,X,L$ as above with $\Gamma_R\subseteq\Lambda(X,L)$ if and only if $R(z)=\eta z^k$ for some $\eta\in\mathbb T$, $k\in\mathbb Z$. In this case equality is possible.

The zero set of (1) corresponds to $R(z)=(2-z^{-1})/(2-z)$, with a pole at $2$. The theorem therefore answers Question (5) in the negative.

## 2. Proof of the criterion

For $v\in(\mathbb R\cup\{\pm\infty\})^N$, let $\overline{\operatorname{var}}(v)$ denote the maximum number of sign changes in order, assigning arbitrary signs to zero entries. By [1, Definition 4.1], a Lee–Yang variety of codimension $d$ is a closed equidimensional algebraic subvariety of $(\mathbb P^1)^N$ of dimension $N-d$, invariant under coordinatewise $z\mapsto1/\overline z$, such that

$$
Z\in X,\quad \log|Z|\ne0
 \quad\Longrightarrow\quad
 \overline{\operatorname{var}}(\log|Z|)\ge d .
$$

Here $\log|Z|=(\log|Z_i|)_{i=1}^N$, allowing $\log 0=-\infty$ and $\log\infty=+\infty$. No smoothness condition is needed.

**Lemma 2.** If $b$ is a column of $L$, then $\overline{\operatorname{var}}(v)<d$ throughout a neighborhood of $b$.

*Proof.* Otherwise some sequence tending to $b$ admits alternating signs on the same $d+1$ indices $I=\{i_0<\cdots<i_d\}$, with the same starting sign, after passing to a subsequence. Hence $(-1)^j b_{i_j}$ all have the same weak sign. At least one is nonzero, since any $d$ rows of $L$ are independent. Expanding a determinant with a repeated column gives

$$
0=\sum_{j=0}^d(-1)^j b_{i_j}\det L_{I\setminus\{i_j\}},
$$

contradicting positivity of the minors. ∎

*Proof of Theorem 1.* For $R(z)=\eta z^k$ set $N=d$. The matrix $L(x,y,x')=(x,y-k\alpha x,x')$ has determinant one, and $X=\{(1,\eta,1,\ldots,1)\}$ is a smooth point fixed by the involution, with zero logarithmic vector. Thus it is a strict Lee–Yang variety and $\Lambda(X,L)=\Gamma_R$.

Conversely suppose $\Gamma_R\subseteq\Lambda(X,L)$ and denote the first two columns of $L$ by $a,b$. Extend $1,\alpha$ to a basis $1,\alpha,\gamma_1,\ldots,\gamma_s$ of the rational span of $1,\alpha,a_1,\ldots,a_N$. Write

$$
a_i=q_{i0}+c_i\alpha+\sum_{j=1}^s q_{ij}\gamma_j
$$

with rational coefficients and choose a common positive denominator $D$. For every real $t$, there are integers $n=Dm$ along which

$$
e(n\alpha)\longrightarrow e(t),\qquad e(na_i)\longrightarrow e(c_i t)\quad(1\le i\le N).
$$

To see this, put $\beta=(\alpha,\gamma_1,\ldots,\gamma_s)$. Kronecker's density theorem gives an increasing sequence of positive integers $m$ such that

$$
m\beta\longrightarrow (t/D,0,\ldots,0)\pmod{\mathbb Z^{s+1}} .
$$

Since $Dq_{ij}$ and $Dc_i$ are integers, the claimed limits follow.

Let $H(t)$ be a holomorphic logarithm of $R(e(t))$ near $t=0$. For each sufficiently small real $t$, choose real representatives $t_n$ of $n\alpha$ modulo one tending to $t$ along this sequence. Then $y_n=H(t_n)/(2\pi i)$ is real. Using $(n,y_n,0,\ldots,0)\in\Gamma_R$ and the closedness of $X$ gives

$$
Z(t)=\big(e(c_i t)\exp(b_i H(t))\big)_{i=1}^N\in X .
$$

If $R$ is not a monomial times a constant, factorization gives a zero or pole $z_0\in\mathbb C^*$. Take $t_0$ with $e(t_0)=z_0$. Continue $H$ along a path from $0$ to $t_0$, avoiding all zeros and poles of $R(e(t))$ except the endpoint itself. Such a path exists because the exceptional set is discrete. Every Laurent polynomial defining $X$ on $(\mathbb C^*)^N$ vanishes on $Z(t)$ for real $t$ near zero. By the identity theorem each such polynomial continues to vanish along this path, so $Z(t)$ stays in $X$.

As $t$ approaches $t_0$ along this path, $h(t)=\log|R(e(t))|$ tends to $+\infty$ or $-\infty$. Thus

$$
\frac{\log|Z_i(t)|}{h(t)}
 = b_i-\frac{2\pi c_i\operatorname{Im}t}{h(t)}
 \longrightarrow b_i .
$$

Since $b\ne0$, the logarithmic vector is eventually nonzero. Its upper sign variation is unchanged by a common nonzero scalar, so Lemma 2 gives fewer than $d$ sign changes, contrary to the Lee–Yang condition. ∎

## AI Usage

OpenAI Dot found the example, developed the proof and drafted this note.

## References

1. L. Alon, M. Kummer, P. Kurasov and C. Vinzant. [Higher dimensional Fourier quasicrystals from Lee–Yang varieties](https://doi.org/10.1007/s00222-024-01307-8). Inventiones Mathematicae 239 (2025), 321–376. Question (5), p. 330.

2. D. Wei. [Fourier quasicrystals with positive integer masses are sections of Lee–Yang cycles](https://arxiv.org/abs/2610.10652v3). Preprint, 2026.
