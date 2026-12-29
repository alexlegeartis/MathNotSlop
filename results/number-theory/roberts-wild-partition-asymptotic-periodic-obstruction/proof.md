# A logarithmically periodic obstruction to the wild-partition asymptotic (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

Research led by OpenAI Dot

For every prime $p$ and every real $Q>1$, Roberts's conjectured asymptotic for wild-partition coefficients fails. After multiplication by $t$, the logarithm of the normalized generating function at $e^{-t}$ has distinct limits along different sequences $t\downarrow0$. These limits form a nonconstant periodic function of the logarithmic scale, whereas the proposed coefficient asymptotic would force a single limit. The result uses the original generating function and its proposed Fourier factor; it does not address the separate ratio conjecture.

## The conjecture
Let $p$ be prime and $Q\geq1$. In [Eq. (37), p. 17 of Roberts's paper](https://cs.uwaterloo.ca/journals/JIS/VOL10/Roberts/wildpart2.pdf#page=17), Roberts conjectured that the wild-partition coefficients satisfy
$$
 \lambda_{p,Q,n}\sim c_{p,Q}(n) C_p(Q)n^{B_p(Q)}
       e^{A_p(Q)\sqrt n}Q^{n/(p-1)},
\tag{1}
$$
where $c_{p,Q}(n)$ is a specific Fourier series defined in his Eqs. (34)–(35). The question is whether the displayed equivalent holds, rather than merely the exponential growth already obtained in his Proposition 6.1.

**Theorem.** For every prime $p$ and every real $Q>1$, there are no real constants $A_p(Q),B_p(Q),C_p(Q)$ for which (1) holds. The same conclusion holds for the analytic extension by the product formula below to every integer $p\geq2$.

The proof considers radial limits of the generating function after removing the known exponential growth factor.

## The generating function
Let $\Lambda(z)=\prod_{k\geq1}(1-z^k)^{-1}$ be the ordinary partition generating function. For a prime $p$, the $p$-core partition generating function is
$$
 \Theta_p(z)=\frac{\Lambda(z)}{\Lambda(z^p)^p}
            =\sum_{k\geq0}t_k z^k.
\tag{2}
$$
This is Roberts's Eq. (28). We use that $t_k\geq0$, $t_0=t_1=1$, and $\Theta_p$ is analytic for $|z|<1$. Equation (2) also gives the generating function of $p$-core partitions for arbitrary integer $p\geq2$.

Put $r=Q^{-1/(p-1)}$, so that $0<r<1$, and normalize the coefficients by $a_n=r^n\lambda_{p,Q,n}$. Roberts's Corollary 5.1 and Eq. (32) give
$$
 F(y)=\sum_{n\geq0}a_n y^n
     =\prod_{j\geq0}\Theta_p(ry^{p^j})^{p^j}.
\tag{3}
$$
The product converges for $|y|<1$, since $\Theta_p(z)=1+O(z)$ near zero. We have $a_0=1$ and $a_n>0$: if $n=\sum_j d_jp^j$ in base $p$, then $0\leq d_j<p$, and each coefficient $t_{d_j}$ is positive because every partition of an integer less than $p$ is a $p$-core. The corresponding terms in (3) give a positive contribution.

## The Fourier factor
For each root of unity $\zeta$ whose order is a power of $p$, the factor in (1) is defined by
$$
 \widehat c(\zeta)=\prod_{j\geq0}
 \left(\frac{\Theta_p(r\zeta^{p^j})}{\Theta_p(r)}\right)^{p^j},
 \qquad
 c(n)=c_{p,Q}(n)=\sum_{\zeta}\zeta^{-n}\widehat c(\zeta).
\tag{4}
$$
The sum includes $\zeta=1$. It is uniformly absolutely convergent. Indeed, each modulus ratio in the product is at most $1$, and
$$
 q=\max_{\substack{\xi^p=1\\\xi\ne1}}
   \frac{|\Theta_p(r\xi)|}{\Theta_p(r)}<1
$$
by strict triangle inequality, using the terms of degrees $0$ and $1$. For a root $\zeta$ of exact order dividing $p^k$ but not $p^{k-1}$, all factors $j\geq k$ equal $1$; the factor $j=k-1$ gives
$$
 |\widehat c(\zeta)|\leq q^{p^{k-1}}.
$$
There are at most $p^k$ roots at this level. Thus $c$ is bounded and real, the latter by conjugation symmetry.

The sum through level $K$ is periodic modulo $p^K$ and has mean $1$ on a period, since $\widehat c(1)=1$ and every other root averages to zero. Choose $K$ so the tail has absolute sum less than $1/4$. Some residue $s\bmod p^K$ has truncated value at least $1$, and hence
$$
 c(n)\geq 3/4 \quad(n\equiv s\bmod p^K).
\tag{5}
$$
In particular, no pointwise lower bound on $c(n)$ over all integers is needed.

## The radial limit forced by (1)
Suppose (1) holds for a fixed choice of $p,Q$, and abbreviate its constants by $A,B,C$. Then $a_n\sim c(n) C n^B e^{A\sqrt n}$. Along the residue class in (5), $a_n>0$, so $C>0$.

For every $\epsilon>0$, boundedness of $c$ and the coefficient asymptotic give a constant $M_\epsilon$ with
$$
 0\leq a_n\leq M_\epsilon e^{(A+\epsilon)\sqrt n}
 \quad(n\geq0).
$$
Here the polynomial factor is absorbed by $e^{\epsilon\sqrt n}$, and finitely many small $n$ are included by increasing $M_\epsilon$. For $0<\eta<1$ and $t>0$,
$$
 (A+\epsilon)\sqrt n-tn
 \leq\frac{(A+\epsilon)_+^2}{4(1-\eta)t}-\eta tn,
$$
where $v_+=\max(v,0)$. Summing against $e^{-tn}$ in (3) gives
$$
 F(e^{-t})\leq\frac{M_\epsilon}{1-e^{-\eta t}}
       \exp\left(\frac{(A+\epsilon)_+^2}{4(1-\eta)t}\right).
$$
After taking logarithms, multiplying by $t$, and letting $t\downarrow0$, $\epsilon\downarrow0$, and $\eta\downarrow0$, the upper limit is at most $A_+^2/4$.

For the lower limit, if $A\leq0$, use $F(e^{-t})\geq1$. If $A>0$, choose $n_t\equiv s\bmod p^K$ at bounded distance from $(A/(2t))^2$. The asymptotic and (5) imply $a_{n_t}\geq (3C/8)n_t^B e^{A\sqrt{n_t}}$ for small $t$. Keeping this single term in (3) yields the lower limit $A^2/4$, since $t\log n_t\to0$ and $t(A\sqrt{n_t}-tn_t)\to A^2/4$. Therefore (1) would force
$$
 \lim_{t\downarrow0}t\log F(e^{-t})=\frac{A_+^2}{4}.
\tag{6}
$$

## The actual radial limits
Write $h(x)=\log\Theta_p(re^{-x})$ and $g(x)=xh(x)$ for $x>0$. The logarithm is of a positive real number. The function $h$ is bounded near zero and $O(e^{-x})$ at infinity. Thus $g(x)=O(x)$ at zero and $O(xe^{-x})$ at infinity. By (3),
$$
 t\log F(e^{-t})=\sum_{j\geq0}g(tp^j).
$$
For $a>0$ and $t=ap^{-m}$, it follows that
$$
 t\log F(e^{-t})=\sum_{\ell\geq-m}g(ap^\ell)
 \longrightarrow P(a)=\sum_{\ell\in\mathbb Z}g(ap^\ell).
\tag{7}
$$
The two bounds on $g$ give uniform absolute convergence on $a\in[1,p]$. Hence $P$ is continuous and satisfies $P(pa)=P(a)$.

It remains to show that $P$ is nonconstant. Put $\tau=2\pi/\log p$. For an integer $m$, unfolding the absolutely convergent series under integration yields
$$
 \frac1{\log p}\int_1^p P(a)a^{-im\tau}\frac{da}{a}
 =\frac1{\log p}\int_0^\infty h(x)x^{-im\tau}\,dx.
\tag{8}
$$
Indeed, substitute $x=ap^\ell$ in each term; the factor $p^{im\tau\ell}$ equals $1$ and the integration intervals cover the positive axis.

From (2),
$$
 \log\Theta_p(z)=\sum_{k\geq1}b_k z^k,\qquad
 b_k=d_k-p\,\mathbf 1_{p\mid k}d_{k/p},
 \qquad d_k=\sum_{d\mid k}\frac1d.
\tag{9}
$$
This follows from expanding $-\log(1-z^j)$ in $\log\Lambda(z)$. In particular $\sum_k|b_k|r^k<\infty$, because $d_k\leq k$. Evaluating (9) at $z=re^{-x}$, integrating term by term in (8) (absolute convergence follows by integrating $e^{-kx}$), and using the gamma integral gives
$$
 \int_0^\infty h(x)x^{-im\tau}\,dx
   =\Gamma(1-im\tau)\sum_{k\geq1}\frac{b_k r^k}{k}
                       e^{2\pi im\log_p k}.
\tag{10}
$$

Consider the finite real signed measure on the circle $\mathbb R/\mathbb Z$
$$
 \mu=\sum_{k\geq1}\frac{b_k r^k}{k}\,
                  \delta_{\log_p k\bmod1},
\tag{11}
$$
where $\delta_u$ denotes the unit point mass at $u$. If $P$ were constant, (8)–(10) and the nonvanishing of the gamma function would show that every nonzero Fourier coefficient of $\mu$ vanishes. The density of trigonometric polynomials in the continuous functions on the circle then implies that $\mu$ is its total mass times normalized Lebesgue measure.

However, $\mu$ has a strictly positive atom at $0$. The positive integers whose base-$p$ logarithm is integral are precisely $p^j$ for $j\geq0$. Writing $s_j=d_{p^j}$, we have, by (9) and absolute convergence,
$$\begin{aligned}
 \mu(\{0\})
 &=\sum_{j\geq0}\frac{s_j r^{p^j}}{p^j}
  -\sum_{j\geq1}\frac{s_{j-1}r^{p^j}}{p^{j-1}}\\
 &=\sum_{j\geq0}\frac{s_j}{p^j}
                   \bigl(r^{p^j}-r^{p^{j+1}}\bigr)>0.
\end{aligned}$$
All summands in the last expression are positive, since $s_j>0$ and $0<r<1$. This contradicts the nonatomicity of Lebesgue measure. Consequently $P$ is nonconstant.

Equation (7) now provides distinct subsequential radial limits, contradicting (6). The contradiction works for every $0<r<1$, hence every $Q>1$. $\square$

## Discussion
For $Q=1$, the normalized product reduces to the ordinary partition generating function, and the classical Hardy–Ramanujan asymptotic is consistent with the proposed form. For $Q>1$, the obstruction is at the scale of the leading logarithm of the generating function, not merely a bounded oscillation in the coefficients. In particular, the proposed bounded Fourier factor cannot compensate for it. The ratio conjecture in Roberts's Eq. (36) is a separate question, and we give no full replacement multiplicative equivalent for $\lambda_{p,Q,n}$.

The generating function and Fourier factor used here are those of Roberts ([2007](https://cs.uwaterloo.ca/journals/JIS/VOL10/Roberts/wildpart2.pdf)). Mellin analysis of logarithmically periodic harmonic sums is classical; see Flajolet, Gourdon and Dumas ([1995, Section 4](https://algo.inria.fr/flajolet/Publications/mellin-harm.pdf)). The present conclusion is their application to the specific conjectured wild-partition asymptotic.

## AI Usage
OpenAI Dot developed the radial-limit obstruction and the proof for an explicit family of counterexamples.

## AI Reviewers
A separate OpenAI Dot research agent verified the original question, the generating function, the radial-limit argument and priority, and extended the nonconstancy argument to every $Q>1$. The extension was checked against the original proof and incorporated above.
