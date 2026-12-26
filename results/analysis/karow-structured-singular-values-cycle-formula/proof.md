# A cycle formula for structured singular values in induced norms

We prove the exact cycle formula from [Karow (2003), p. 60](https://page.math.tu-berlin.de/~karow/papers/diss_karow.pdf#page=66), repeated in [Karow–Hinrichsen–Pritchard (2006), p. 878](https://doi.org/10.1137/050626508). The norm in the question is the global induced complex ℓp norm, not the norm of the matrix of individual block norms.



Let $1\le p\le\infty$, $M=\bigoplus_{j=1}^m M_j$ with $M_j\in\mathbb C^{q_j\times l_j}$, and let $\mathcal D_I$ be the space of block matrices $\Delta=[\Delta_{ij}]$ with $\Delta_{ij}\in\mathbb C^{l_i\times q_j}$ and $\Delta_{ij}=0$ for $(i,j)\notin I$. Write $\|\cdot\|_p$ for the global induced complex $\ell^p$ operator norm. Then
$
 \mu_{\mathcal D_I}^{(p)}(M)=
 \max_{\gamma\in Z(I)}
 \left(\prod_{j\in\gamma}\|M_j\|_p\right)^{1/|\gamma|},
$
where $Z(I)$ consists of the simple directed cycles of $I$, including loops, and the empty maximum is zero.


**Proof.**
Put $w_j=\|M_j\|_p$ and denote the right side by $R$. By complex scaling, the structured singular value, defined as the reciprocal of the smallest norm of an allowed perturbation making $1$ an eigenvalue of $\Delta M$, equals
$
 \mu_{\mathcal D_I}^{(p)}(M)=\max_{\substack{\Delta\in\mathcal D_I\\ \|\Delta\|_p\le1}}\rho(\Delta M).
$
Indeed, if $\xi\ne0$ is an eigenvalue of $\Delta M$, then $\Delta/\xi$ makes $1$ an eigenvalue; conversely normalize any perturbation making $1$ an eigenvalue. The zero case uses the convention $1/\infty=0$.

### Upper bound
Fix $r>R$. Choose positive $v_j=w_j+\eta$, with $\eta>0$ small enough that the geometric mean of the $v_j$ on every cycle is less than $r$; when the graph is acyclic no constraint is needed. Give the edge $(i,j)$ weight $v_j/r$. Each cycle product is at most one. Define $d_j$ as the maximum product of weights over paths ending at $j$, including the empty path with product one and allowing any starting vertex. Removing repeated-vertex closed segments cannot decrease the product, so the maximum is attained among finitely many simple paths. Appending edges gives
$
 d_j\ge d_i v_j/r\qquad((i,j)\in I).
$
Set $D=\bigoplus_j d_j I_{l_j}$, $\widehat M_j=M_j/v_j$, and
$
 \widehat\Delta_{ij}=\frac{d_i v_j}{r d_j}\Delta_{ij}.
$
It follows that
$
 D\Delta M D^{-1}=r\widehat\Delta\,\widehat M,
 \qquad \widehat M=\bigoplus_j\widehat M_j,\quad \|\widehat M\|_p\le1.
$
We need a norm estimate for $\widehat\Delta$; an entrywise comparison alone would not justify it. Put $a_i=\log d_i$ and $b_j=\log(r d_j/v_j)$. On allowed edges $a_i\le b_j$, so
$
 \frac{d_iv_j}{r d_j}=e^{a_i-b_j}=e^{-|a_i-b_j|}.
$
The scalar Fourier identity
$
 e^{-|s|}=\int_{\mathbb R}e^{its}\frac{dt}{\pi(1+t^2)}
$
therefore gives an exact matrix identity
$
 \widehat\Delta=\int_{\mathbb R} U(t)\Delta V(t)^*
 \frac{dt}{\pi(1+t^2)},
$
where $U(t)=\bigoplus_i e^{it a_i}I_{l_i}$ and $V(t)=\bigoplus_j e^{it b_j}I_{q_j}$. It also holds on forbidden edges because both sides vanish there. The diagonal phase matrices act isometrically on complex $\ell^p$ spaces for every $p$, and the Cauchy probability density has integral one. The triangle inequality thus yields
$\|\widehat\Delta\|_p\le\|\Delta\|_p$. It follows that
$
 \rho(\Delta M)\le r\|\widehat\Delta\|_p\|\widehat M\|_p
 \le r\|\Delta\|_p.
$
Let $r\downarrow R$. This includes zero block norms and $R=0$ without division by zero.

### Attainment
If $R>0$, choose a maximizing cycle $(j_1,\ldots,j_s)$, cyclically indexed. For each of its vertices $j$, let $x_j\in\mathbb C^{l_j}$ be a unit vector attaining the norm of $M_j$, and let $f_j$ be a norm-one functional on $\mathbb C^{q_j}$ with $f_j(M_jx_j)=w_j$. Define the permitted block $\Delta_{j_i,j_{i+1}}=x_{j_i}f_{j_{i+1}}$ for each cycle edge, and set all other blocks to zero. There is only one nonzero rank-one block in each participating block row and column, so the direct-sum $\ell^p$ norm gives $\|\Delta\|_p\le1$ (including $p=\infty$). The span of the embedded vectors $x_{j_i}$ is invariant for $\Delta M$, which acts there as a cyclic permutation with weights $w_{j_i}$. Its spectral radius on that span equals $R$. This proves the matching lower bound; when $R=0$ it is automatic.



The earlier cycle bound for mixed block norms and the rank-one cycle construction are credited to the original sources. The Fourier Schur contraction treats the missing arbitrary-graph global induced norm case. No real-only or arbitrary other norm claim.

AI Usage: OpenAI Dot developed and checked the proof. AI Reviewers: a separate OpenAI Dot review checked the source and argument.
