# Original question

Elizalde (Elizalde 2006, sec. 7, p. 12 of the preprint) asked to describe the precise asymptotic behavior of the number of avoiders of $1$–$23$–$4$ and, separately, $12$–$34$. We answer the $1$–$23$–$4$ clause. An occurrence is a quadruple $i<j<j+1<k$ with $\pi_i<\pi_j<\pi_{j+1}<\pi_k$. The count $p_n$ is also known as the $n$th powered Catalan number.



**Theorem 1**. *Let $w=W(n/e)$ be the positive solution of $we^w=n/e$, and write $u=n/w$. Then $$p_n\sim
 \frac{\exp\!\big((n-u)\log u+2u-2\big)}
 {\sqrt{2\pi}\,u^{3/2}\sqrt{w+1}}.$$*



# An operator for Callan’s recurrence

Callan (Callan 2010, sec. 1, eq. (1)) proved $p_n=\sum_{k\ge0}u_{n,k}$, where $u_{n,0}=\mathbf1_{n=0}$, $u_{n,k}=0$ for $k>n$, and for $1\le k\le n$, $$u_{n,k}=u_{n-1,k-1}+k\sum_{j\ge k}u_{n-1,j}.$$ Formally let $P_k(z)=\sum_n u_{n,k}z^n$ and $S_k=\sum_{j\ge k}P_j$. Since $P_k=S_k-S_{k+1}$, the recurrence gives $S_{k+1}=(1-(k-1)z)S_k-zS_{k-1}$ for $k\ge1$. Each $S_k=z^k+O(z^{k+1})$; thus $T_k=S_k/(zS_{k-1})$ satisfies $$T_k=\frac{1}{1-(k-1)z-zT_{k+1}}\quad(k\ge1),\qquad
 S_0=\frac1{1-zT_1}.$$ Here the final identity uses $S_0-S_1=1$.

Consider the half-line chain $k=0,1,\ldots$ with nearest-neighbor edge weights one. Let $D_k=\max(k-1,0)$ and attach one leaf of edge weight $\sqrt{D_k}$ whenever $D_k>0$. Let $H$ be its weighted adjacency operator and $e_0$ the coordinate vector at the root. The disjoint weighted leaf-edge operator is a self-adjoint direct sum with compact resolvent, since the nonzero eigenvalues are $\pm\sqrt{k-1}$, $k\ge2$. Adding the bounded self-adjoint chain adjacency preserves these properties. Also, the graph is bipartite, so the root spectral measure is symmetric.

Let $F_k$ count weighted closed walks at main vertex $k$ restricted to main vertices at least $k$ and their leaves; $z$ marks half the length. The first-return decomposition gives $F_k=(1-D_kz-zF_{k+1})^{-1}$: a first-return excursion uses the leaf or traverses the next chain edge twice with an arbitrary allowed closed walk in between. The coefficient recursion uniquely determines $F_k$, so $F_k=T_k$ for $k\ge1$ and $F_0=S_0$. Consequently $$p_n=\langle e_0,H^{2n}e_0\rangle.
\tag{1}$$

# The large spectral atoms

For $s>0$ put $t=s^2$. Eliminating the leaf coordinates from the eigenvalue equation at $s$ gives the recurrence on main vertices, $$y_{k+1}+y_{k-1}=\frac{t+1-k}{\sqrt t}y_k,\qquad k\ge1.$$ Its square-summable tail solution is proportional to $y_k=(-1)^kJ_{k-1-t}(2\sqrt t)$ by the Bessel order recurrence (National Institute of Standards and Technology, n.d., 10.6.1). This solution decays faster than geometrically in $k$ for fixed $t$, also after restoring the leaf coordinates. Uniqueness up to scale follows from the constant discrete Wronskian of two solutions, which tends to zero if both are square summable. At the root the homogeneous relation is $s y_0-y_1=0$. The root-forced relation has right-hand side one, so $$\langle e_0,(sI-H)^{-1}e_0\rangle=
 \frac{J_{-t-1}(2\sqrt t)}{\mathcal D(t)},\qquad
 \mathcal D(t)=J_{-t}(2\sqrt t)+\sqrt t J_{-t-1}(2\sqrt t).
\tag{2}$$ The positive eigenvalues are exactly the roots in this equation, and numerator and denominator cannot vanish together by the second-order recurrence.

For this paragraph abbreviate $J_\nu=J_\nu(2\sqrt t)$ and $Y_\nu=Y_\nu(2\sqrt t)$. Set $A=J_t-\sqrt t J_{t+1}$ and $B=Y_t-\sqrt t Y_{t+1}$. The reflection identity (National Institute of Standards and Technology, n.d., 10.4.7) gives $$\mathcal D(t)=A(t)\cos\pi t-B(t)\sin\pi t.$$ With $j(t)=t^{t/2}/\Gamma(t+1)$, we will use the large-$t$ estimates $$\begin{aligned}
 J_t&\sim e^{-1}j(t),& A&=O(j(t)),& A'&=O(j(t)\log t),\\
 B&\sim \frac{e}{\pi j(t)},&
 Y_t/B&=O(1/t),& B'&=O(j(t)^{-1}\log t).
 \end{aligned}
\tag{3}$$ Primes differentiate in $t$, including the varying argument and order.

To verify (3), for $a=0,1$ divide the defining series for $J_{t+a}$ by $t^{(t+a)/2}/\Gamma(t+a+1)$. Its $r$th term is $(-t)^r/[r!(t+a+1)_r]$, bounded by $1/r!$ in absolute value and tending to $(-1)^r/r!$. The sum therefore tends to $e^{-1}$. The logarithmic derivative of its unsigned factor $t^r/(t+a+1)_r$ lies between zero and $r/t$. Thus termwise differentiation and the $O(\log t)$ logarithmic derivative of the prefactor give the asserted bounds for $A,A'$.

For $Y_{t+a}$, Schläfli’s formula (National Institute of Standards and Technology, n.d., 10.9.7) is $-I_a(t)/\pi$ up to an $O(1)$ term whose derivative is $O(1)$, where $$I_a(t)=\int_0^\infty e^{(t+a)v-2\sqrt t\sinh v}\,dv
 =t^{-(t+a)/2}\int_{\sqrt t}^\infty r^{t+a-1}e^{-r}e^{t/r}\,dr .$$ The second expression follows by substituting $r=\sqrt t e^v$. For a unit-rate Gamma$(t+a)$ variable $R$, $R/t\to1$ in probability. On $R\ge t/2$ the factor $e^{t/R}$ is bounded by $e^2$. The remaining window $\sqrt t\le R<t/2$ contributes at most $e^{\sqrt t-ct}$ after normalizing by $\Gamma(t+a)$, by the Gamma Laplace-transform bound. Hence $I_a\sim e\,t^{-(t+a)/2}\Gamma(t+a)$. Differentiating the first integral multiplies its integrand by $v-\sinh v/\sqrt t$, bounded in absolute value by $O(\log t+r/t)$ under the same substitution. The split just used, and $\mathbb E(R/t)=1+O(1/t)$, give $I_a'=O(\log t)\,t^{-(t+a)/2}\Gamma(t+a)$. The other two terms in Schläfli’s formula (the bounded-interval sine integral and the term with $e^{-(t+a)v}\cos(\pi(t+a))$) and their derivatives are bounded. This proves (3), since $-\sqrt t\,Y_{t+1}$ dominates $B$.

Now $Q=A/B$ has $|Q|=O(j(t)^2)$ and $|Q'|=O(j(t)^2\log t)$, both super-exponentially small by Stirling’s formula. For each sufficiently large integer $m$, $\tan(\pi t)=Q(t)$ has exactly one solution $t_m\in(m-1/4,m+1/4)$: the endpoint signs differ and the derivative of the left side minus $Q$ is positive. There are no other large roots, because outside these intervals the absolute tangent is at least one, or cosine vanishes and $\mathcal D\ne0$. Moreover $$t_m=m+O(e^{-c m\log m})$$ for some $c>0$. Thus the large eigenvalues are $\pm\sqrt{t_m}$.

Let $\omega_m$ be the combined root mass at these two eigenvalues. By symmetry and the residue in (2), $$\omega_m=\frac{J_{-t_m-1}(2\sqrt{t_m})}{\sqrt{t_m}\,\mathcal D'(t_m)}.$$ At a root, $\sqrt t J_{-t-1}=-J_{-t}$ and $J_{-t}=\cos\pi t\,(J_t-QY_t)=\cos\pi t\,J_t(1+o(1))$ by (3). Also $\mathcal D'(t)=-B(t)\cos\pi t\,(\pi\sec^2\pi t-Q'(t))$. It follows that $$\omega_m\sim \frac{J_{t_m}}{\pi t_mB(t_m)}
 \sim e^{-2}\frac{t_m^{\,t_m-1}}{\Gamma(t_m+1)^2}
 \sim e^{-2}\frac{m^{m-1}}{(m!)^2}.
\tag{4}$$ The last step uses the root displacement bound and the $O(\log t)$ logarithmic derivative of the displayed factor.

# The saddle point

From (1), (4) and positivity, $$p_n\sim e^{-2}\sum_{m\ge1}\frac{m^{n+m-1}}{(m!)^2}
 \sim \frac{e^{-2}}{2\pi}\sum_{m\ge1}\frac{e^{\phi_n(m)}}{m^2},
 \qquad
 \phi_n(x)=n\log x-x\log x+2x.
\tag{5}$$ Indeed the spectral terms below $m=\sqrt n$ and the remaining bounded spectrum contribute at most $(C\sqrt n)^n$, and the corresponding benchmark terms obey the same bound since their weights are summable. These are negligible compared to a single term at $m=\lfloor n/\log n\rfloor$. For $m\ge\sqrt n$ the weight approximation and replacing $t_m^n$ by $m^n$ are uniform in relative error. Stirling’s approximation is uniform there too.

The strictly concave $\phi_n$ has its maximum at $u$ since $\log u-1=w=n/u$. Put $\sigma=\sqrt{u/(w+1)}$; then $\phi_n''(u)=-1/\sigma^2$. For $|m-u|\le n^{1/12}\sigma$, the cubic Taylor remainder is $O(n^{1/4}/\sqrt{u(w+1)})=o(1)$, since $\phi_n'''=O((w+1)/u^2)$ in this region. Also $m^{-2}\sim u^{-2}$ uniformly there. The Gaussian Riemann sum gives $\sqrt{2\pi}\sigma(1+o(1))$. The rest of $[u/2,2u]$ is negligible by $\phi_n''\le-c/\sigma^2$, and the outside tails by concavity, an order-$n$ gap at the endpoints, and a slope at most $-cw$ to the right of $2u$. Substituting $\sigma$ and $\phi_n(u)$ in (5) proves the theorem.

# Related work and scope

Elizalde (Elizalde 2006, sec. 6) gave bounds by weighted Bell-type generating functions. Callan (Callan 2010) obtained the exact counting recurrence, and Beaton, Bouvel, Guerrini and Rinaldi (N. R. Beaton et al. 2018) developed its powered Catalan interpretations. Beaton and Britt (N. Beaton and Britt 2026) proved the equinumerosity of the $23$–$1$–$4$ class; the equivalent above therefore also applies to their sequence. We do not give a new enumerative bijection and make no claim here about $12$–$34$.

# AI Usage

OpenAI Dot transformed Callan’s recurrence into weighted-walk moments, derived the Bessel resolvent and its large-atom estimates, and evaluated the resulting saddle point. The proof is analytic; numerical evaluations served only as a check of the indexing and prefactor.

# AI Reviewers

An independent OpenAI research agent checked the original question, the continued fraction and compact-resolvent representation, the isolation of every large eigenvalue, the residue weights, and the saddle approximation.





Beaton, Nicholas R., Mathilde Bouvel, Veronica Guerrini, and Simone Rinaldi. 2018. “Enumerating Five Families of Pattern-Avoiding Inversion Sequences; and Introducing the Powered Catalan Numbers.” <https://arxiv.org/abs/1808.04114>.





Beaton, Nicholas, and Nathan Britt. 2026. “$23$–$1$–$4$ Avoiding Permutations and the Powered Catalan Numbers.” <https://arxiv.org/abs/2612.16039>.





Callan, David. 2010. “A Bijection to Count $1$–$23$–$4$-Avoiding Permutations.” <https://arxiv.org/abs/1008.2375>.





Elizalde, Sergi. 2006. “Asymptotic Enumeration of Permutations Avoiding Generalized Patterns.” *Advances in Applied Mathematics* 36 (2): 138–55. <https://doi.org/10.1016/j.aam.2005.05.006>.





National Institute of Standards and Technology. n.d. “NIST Digital Library of Mathematical Functions, Chapter 10: Bessel Functions.” <https://dlmf.nist.gov/10>.




