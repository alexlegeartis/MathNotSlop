# The conjecture and its counterexample

Let $L_n$ denote the perimeter of the convex hull of a planar random walk through time $n$, with a segment counted twice. McRedmond and Wade (McRedmond and Wade 2018, sec. 1.5, Conjecture 1.13) assume a finite second moment, nonzero drift, zero variance in the drift direction, and positive transverse variance. They conjecture:

> $\displaystyle\lim_{n\to\infty}\frac{\operatorname{Var}L_n}{\log n}$ *exists in $(0,\infty)$.*

Consider the walk $(j,S_j)$, where $S_j=\xi_1+\cdots+\xi_j$ and the iid real increments have zero mean and variance $\sigma^2\in(0,\infty)$. The hull contains the chord of every step, whence $L_n\ge2\max_{i\le n}|\xi_i|$. The convex hull of a closed polygonal path has perimeter at most the length of the path (integrate its projected widths); traverse the walk forward and backward to obtain $\mathbb EL_n\le bn$, where $b=2\mathbb E\sqrt{1+\xi^2}$. For any fixed $M>b$, $$\operatorname{Var}L_n\ge (Mn)^2\{1-(1-\mathbb P(|\xi|>Mn))^n\}.$$ Take $\xi$ to be an independent fair sign times a Pareto variable with tail $t^{-\alpha}$ for $t\ge1$, $2<\alpha<3$. The braced probability is asymptotic to $n(Mn)^{-\alpha}$, so $\operatorname{Var}L_n/\log n\to\infty$. This refutes the conjecture under exactly its stated hypotheses.

#### Related work.

Wade and Xu (Wade and Xu 2015) had suggested a logarithmic upper bound, discussing also a specific bounded walk. Alsmeyer, Kabluchko, Marynych and Vysotsky (Alsmeyer et al. 2020, Theorem 1.5 and Corollary 1.6) established the logarithmic upper bound for the full perimeter with a finite third moment and a polynomial lower bound for *one* boundary chain in heavy-tailed cases. Akopyan and Vysotsky (Akopyan and Vysotsky 2021, 1165) explicitly distinguished the unresolved heavy-tailed full-perimeter question. Our counterexample does not disprove the bounded example or settle the limiting constant under a finite third moment.

# Exact variance asymptotic



**Theorem 1**. *If $p(t)=\mathbb P(|\xi|>t)$ is regularly varying with index $-\alpha$, $2<\alpha<3$, then $$\begin{aligned}\operatorname{Var}L_n&\sim K_\alpha\,n^3p(n),\\
  K_\alpha&=\int_0^1\int_0^\infty \psi(u,y)^2\,\alpha y^{-\alpha-1}\,dy\,du,\\
 \psi(u,y)&=\sqrt{u^2+y^2}+\sqrt{(1-u)^2+y^2}-1 .\end{aligned}$$ The constant is finite and positive; no balance between the two increment tails is needed.*



Write $H_n=L_n-2n\ge0$. If only the $i$th step is nonzero and its size is $ny$, the rescaled hull is within Hausdorff distance $1/n$ of the hull of $[0,u]\times\{0\}$ and $[u,1]\times\{y\}$, $u=i/n$. The latter has perimeter $2+\psi(u,|y|)$. Cauchy’s support formula gives $|L(K)-L(K')|\le2\pi d_H(K,K')$. This explains the integrand; the following estimate controls paths with no large jump.



**Lemma 1**. *For centered increments $\eta$ with $\mathbb E\eta^2\le v$, $\mathbb EH_n\le v\sum_{j\le n}1/j$. If also $\mathbb E|\eta|^3<\infty$, then $\mathbb EH_n^2\le C_v(1+\log^2(n+1)+\mathbb E|\eta|^3)$, uniformly in the law.*





*Proof.* For either hull boundary chain the excess length $A$ over $n$ has the permutation-cycle representation of (Alsmeyer et al. 2020, sec. 2): each cycle of length $j$ contributes an independent mark $h_j(T_j)=\sqrt{j^2+T_j^2}-j$, where $T_j$ is a sum of $j$ increments. This is a marginal representation; no independence of the two chains is assumed. The mean number of $j$-cycles is $1/j$ and $h_j(s)\le s^2/(2j)$, so $\mathbb EA\le(v/2)\sum1/j$. The expected number of ordered distinct cycles of lengths $j,k$ is $1/(jk)$ if $j+k\le n$, and zero otherwise. Expanding the second moment and subtracting the squared mean thus gives $$\operatorname{Var}A\le\sum_{j\le n}j^{-1}\mathbb Eh_j(T_j)^2 .$$ Split $T_j=U+V$ into the sums of the centered small ($|\eta|\le j$) and large parts. Since $h_j$ is $1$-Lipschitz, $\mathbb Eh_j(U+V)^2\le\mathbb EU^4/(2j^2)+2\mathbb EV^2$. Independence across steps yields $$\mathbb EU^4\le C\bigl(j\mathbb E[|\eta|^4;|\eta|\le j]+j^2v^2\bigr),\quad
 \mathbb EV^2\le j\mathbb E[\eta^2;|\eta|>j].$$ Sum after dividing the preceding $h_j$ bound by $j$. For $z=|\eta|$, both $z^4\sum_{j\ge\max(1,z)}j^{-2}$ and $z^2\sum_{1\le j<z}1$ are at most $Cz^3$. Thus $\operatorname{Var}A\le C_v\log(n+1)+C\mathbb E|\eta|^3$. Add the two means and bound the square of the sum by twice the sum of the squares. ◻





*Proof of the theorem.* Let $a_n=n^3p(n)$, which grows faster than $\log^2 n$. Fix $0<\varepsilon<1$, put $B_i=\{|\xi_i|>\varepsilon n\}$, $p_\varepsilon=p(\varepsilon n)$, and $N=\sum_i1_{B_i}$. The lemma for the original walk gives $(\mathbb EH_n)^2=o(a_n)$.

On $N=0$ the increments are iid with their conditional truncated law. Its variance is uniformly bounded and its mean $m$ satisfies $|m|=O_\varepsilon(np(n))$ by centering and Karamata’s theorem. Subtracting $m$ moves every graph point by at most $n|m|$, with squared perimeter error $O_\varepsilon(n^4p(n)^2)=o(a_n)$. Applying the lemma to the centered conditional law, whose third absolute moment is at most $C(1+\mathbb E[|\xi|^3;|\xi|\le\varepsilon n])$, gives $$\limsup_n a_n^{-1}\mathbb E[H_n^2;N=0]\le C\varepsilon^{3-\alpha}.$$ Here $C$ is independent of fixed $\varepsilon$; the truncated third moment at $x$ is asymptotic to $\alpha x^3p(x)/(3-\alpha)$.

Replacing $1_{\{N\ge1\}}$ by $\sum_i1_{B_i}$ costs at most $\sum_{i<j}\mathbb E[H_n^2;B_i\cap B_j]$. The containing rectangle gives $H_n\le4\max_{k\le n}|S_k|$. Remove the $i$th and $j$th increments: the residual walk is independent of $B_i,B_j$ and has expected squared maximum at most $4n\sigma^2$ by Doob’s inequality. Thus the cost is $$O\!\left(n^2\bigl\{\mathbb E[\xi^2;B_1]p_\varepsilon+n p_\varepsilon^2\bigr\}\right)=o(a_n)$$ by Karamata’s theorem and $\alpha>2$.

On $B_i$ retain only the $i$th increment. The squared Hausdorff error is bounded by the squared maximum of the residual walk, independent of $B_i$, with expectation $O(n)$. Summed over the $B_i$, the squared perimeter difference from $n\psi(i/n,|\xi_i|/n)$ is $O(n^2p_\varepsilon)=o(a_n)$; this includes the $O(1)$ discrete endpoint error. As $\psi(u,y)\le2y$, the squared norms of these ideal excesses sum to $O_\varepsilon(a_n)$. Cauchy–Schwarz permits their substitution in the second moment.

Regular variation of $p$ gives vague convergence of $\mathbb P(|\xi|/n\in dy)/p(n)$ to $\alpha y^{-\alpha-1}dy$. The sum over $i$ is a Riemann sum in $u$. On $[\varepsilon,M]$ uniform continuity justifies the limit, and the tail above $M$ is uniformly negligible as $M\to\infty$ by $\psi\le2y$ and the truncated second-moment tail estimate. We obtain the asserted integral restricted to $y>\varepsilon$. For $y\le1$, $\sqrt{u^2+y^2}-u\le\min(y,y^2/(2u))$ implies $\int_0^1\psi(u,y)^2du=O(y^3)$. Therefore the integral is finite at zero as well as infinity, and is strictly positive. Send $\varepsilon\downarrow0$ using the no-large-jump bound. ◻



# AI Usage

OpenAI Dot developed the single-jump counterexample, the sharp asymptotic, and the truncation argument, and checked the original conjecture and the distinction between one-chain and full-perimeter results.

# AI Reviewers

An independent OpenAI Dot mathematical review checked the counterexample, the uniform cycle-moment estimate, the multiple-jump and residual bounds, and the integrability of the single-jump constant. No formal certification is claimed.





Akopyan, Arseniy, and Vladislav Vysotsky. 2021. “Large Deviations of Convex Hulls of Planar Random Walks and Brownian Motions.” *Annales Henri Lebesgue* 4: 1163–1201. <https://doi.org/10.5802/ahl.100>.





Alsmeyer, Gerold, Zakhar Kabluchko, Alexander Marynych, and Vladislav Vysotsky. 2020. “How Long Is the Convex Minorant of a One-Dimensional Random Walk?” *Electronic Journal of Probability* 25. <https://doi.org/10.1214/20-EJP497>.





McRedmond, James, and Andrew R. Wade. 2018. “The Convex Hull of a Planar Random Walk: Perimeter, Diameter, and Shape.” *Electronic Journal of Probability* 23 (131). <https://doi.org/10.1214/18-EJP257>.





Wade, Andrew R., and Chang Xu. 2015. “Convex Hulls of Planar Random Walks with Drift.” *Proceedings of the American Mathematical Society* 143: 433–45. <https://arxiv.org/abs/1301.4059>.




