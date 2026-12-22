# Original question

Let $\mathcal T$ be a critical plane Galton–Watson tree with offspring law $(p_d)_{d\ge0}$ of finite positive variance. Let $\mathcal T_n$ have its law conditional on size $n$. A shape $T$ occurs as a non-fringe subtree at a vertex if its descendant tree can be reduced to $T$ by replacing fringe subtrees with leaves. Thus the internal vertices of $T$ prescribe exact outdegrees, but its leaves prescribe none. Write $\pi(T)$ for the probability of an occurrence at the root of $\mathcal T$ and $N_T$ for the number of occurrences in $\mathcal T_n$.

Cai and Devroye (Cai and Devroye 2016, 2017) proved concentration when $|T_n|=o(n)$ and $n\pi(T_n)\to\infty$. They asked whether, for growing internal-vertex count, the variable $$\frac{N_{T_n}-n\pi(T_n)}{\sqrt{n\pi(T_n)}}$$ has a Gaussian limit. The preprint asks for a normal limit and the published paper specifies a standard normal limit.

> “converges in distribution to a normal distribution.” *[Cai and Devroye, Section 6, p. 38 (2016)](https://arxiv.org/pdf/1602.03850v1#page=38); [published version, Section 6, p. 609 (2017)](https://alea.math.cnrs.fr/articles/v14/14-29.pdf#page=31)*

# Two different limits

Write $r=p_1$ and suppose $r>0$. Let $U_h$ be the path with $h$ unary internal vertices. For a fixed $j\ge2$ with $p_j>0$, let $B_{h,j}$ have $h$ unary vertices leading to one vertex with $j$ leaf children. Their root probabilities are $r^h$ and $p_jr^h$, respectively.



**Theorem 1**. *For every deterministic $h=h_n\to\infty$ such that $nr^h\to\infty$, $$\begin{split}
 \frac{N_{U_h}-nr^h}{\sqrt{nr^h}}
     &\ \xrightarrow{\mathrm d}\ \mathcal N\!\left(0,\frac{1+r}{1-r}\right),\\
 \frac{N_{B_{h,j}}-np_jr^h}{\sqrt{np_jr^h}}
     &\ \xrightarrow{\mathrm d}\ \mathcal N(0,1).
 \end{split}$$*



To refute both versions, take $p_0=p_2=1/4,\ p_1=1/2$ and $k_n=\max(2,\lfloor\tfrac12\log_2 n\rfloor)$. Use $U_{k_n}$ for even $n$ and $B_{k_n-2,2}$ for odd $n$. Both have $k_n+1$ vertices and root probability $2^{-k_n}$. Both internal-vertex counts grow and $n2^{-k_n}\to\infty$. Every tree size is admissible. The even subsequence has limit $\mathcal N(0,3)$, the odd subsequence $\mathcal N(0,1)$; the sequence does not converge in distribution.

# Proof of Theorem 1

#### Runs of unary vertices.

Let $\xi_1,\ldots,\xi_n$ be independent variables of the offspring law conditioned on $\sum_i\xi_i=n-1$. The cycle lemma identifies this word with a uniform cyclic rotation of the preorder outdegree word of $\mathcal T_n$ (Cai and Devroye 2017, sec. 2). The count of $U_h$ is the cyclic count of $1^h$; the count of $B_{h,j}$ is the cyclic count of $1^hj$. Indeed, preorder visits the child immediately after a unary vertex, and the final preorder degree is zero, so neither pattern can wrap around.

Let $C$ count the symbols other than $1$, let $J$ count the symbols equal to $j$, and set $M=n-C$. Conditional on the multiset of non-one symbols, distinguish a uniform such symbol and rotate it to the start. The order of these symbols is independent of the vector of their preceding unary gap lengths, which is a uniform weak composition of $M$ into $C$ parts. To see the uniformity, each rotated word starting with a distinguished symbol has exactly $n$ indexed preimages, one for each possible original index of that symbol. Every composition and every ordering uniquely specify a rotated word. For given counts $c,j_0$, the gaps can therefore be represented by independent geometric variables $$\mathbb P(G_i=g)=(1-b)b^g,\qquad
  b=1-c/n,\qquad g\ge0,$$ conditioned on $\sum_{i=1}^cG_i=n-c$: the product mass is constant on the compositions. If $b=0$ the gaps are all zero. In this representation the two counts are respectively $$\sum_{i=1}^c(G_i-h+1)_+,\qquad
  \sum_{i=1}^{j_0}\mathbf1_{\{G_i\ge h\}}.$$ For the second identity place the $j$-ending gaps first by exchangeability. A long run gives overlapping path occurrences, but at most one broom occurrence.

#### The typical count window.

In the size bridge, $$C=n(1-r)+O_{\mathbb P}(\sqrt n),\qquad
 J=np_j+O_{\mathbb P}(\sqrt n).$$ In the independent word both counts are binomial. Conditional on $C=c$ before the bridge, the $c$ non-one values have independent law $\xi\mid \xi\ne1$. Conditional on $J=j_0$, the $n-j_0$ non-$j$ values instead have law $\xi\mid\xi\ne j$. These restricted laws have nonzero finite variances: the first includes zero and a degree at least two, the second includes zero and one. The lattice local limit theorem bounds the relevant sum atom by $O(n^{-1/2})$ when the restricted sample size is at least a fixed fraction of $n$. The bridge event itself has probability asymptotic to $1/(\sigma\sqrt{2\pi n})$, where $\sigma^2=\operatorname{Var}\xi$; its lattice span is one because $p_0,p_1>0$. Hence bridge conditioning multiplies binomial tail probabilities by a bounded factor on these sample-size windows. The omitted, exponentially unlikely sizes remain negligible after conditioning. Binomial Chebyshev and a union bound give the claim.

#### The centered independent sums.

Fix feasible $c,j_0$ in the window $\lvert c-n(1-r)\rvert+\lvert j_0-np_j\rvert\le K\sqrt n$ for fixed $K$. Work first with independent $G_i$, and write $A_i=w_i(G_i)$ for the corresponding summand in the path or broom count, assigning zero to unmarked positions for brooms. Put $L_n=nr^h$ or $L_n=np_jr^h$, respectively, and $\mu_n=\sum_i\mathbb E A_i$. Here $b=r+O_K(n^{-1/2})$ and $b^h/r^h=1+O_K(h/\sqrt n)$, since $h=O(\log n)$. Consequently $$\mu_n=\begin{cases}nb^h & \text{for paths},\\
                     j_0b^h & \text{for brooms},
       \end{cases}
 \qquad
 |\mu_n-L_n|=O_K\bigl((h+1)\sqrt n\,r^h\bigr)=o(\sqrt{L_n}).$$ Indeed, conditional on $G_i\ge h$, the excess $G_i-h$ is geometric with the same parameter. For paths this gives $$\mathbb E A_i=\frac{b^h}{1-b},\qquad
 \mathbb E A_i^2=\frac{b^h(1+b)}{(1-b)^2},$$ while the active broom summands are Bernoulli with parameter $b^h$. It follows that $\sum_i\operatorname{Var}(A_i)/L_n\to v$, with $v=(1+r)/(1-r)$ or $v=1$, as applicable. In either case $$\mathbb E|A_i-\mathbb EA_i|^3=O(b^h),\qquad
 |\operatorname{Cov}(G_i,A_i)|=O((h+1)b^h).$$ The centered third moments of $G_i$ are bounded uniformly, and $\operatorname{Var}G_i\to s_G^2=r/(1-r)^2$.

Let $m=n-c$. For fixed real $u,t$, the characteristic function of $$\left(\frac{\sum_i G_i-m}{\sqrt c},\frac{\sum_i A_i-\mu_n}{\sqrt{L_n}}\right)$$ converges to $\exp(-(s_G^2u^2+vt^2)/2)$. To check the expansion, observe $c\,\mathbb EG_i=m$; the normalized cross term is $O((h+1)\sqrt{r^h})=o(1)$ and the sum of absolute third-order errors is $O_{u,t}(c^{-1/2}+L_n^{-1/2})=o(1)$. Each factor’s quadratic term is $O_{u,t}(1/n)$, so passing to the logarithm of the product adds $o(1)$.

#### Conditioning on the exact total.

For each $s,t$ write $$\Phi_i(s,t)=
 \mathbb E\exp\!\left(
  is(G_i-m/c)+it(A_i-\mathbb EA_i)/\sqrt{L_n}\right).$$ By Fourier inversion, the conditional characteristic function of the centered normalized count is the ratio of $\int_{-\pi}^{\pi}\prod_i\Phi_i(s,t)\,ds$ to its value at $t=0$. For $h\ge2$, every reward is zero at both $G_i=0$ and $G_i=1$. In the squared-modulus expansion using two independent copies, this pair alone gives $$|\Phi_i(s,t)|^2
 \le 1-2\,\mathbb P(G_i=0)\mathbb P(G_i=1)(1-\cos s).$$ Both masses are uniformly positive on the typical windows. For some fixed $a>0$, the product modulus is at most $\exp(-ac(1-\cos s))$. After putting $s=u/\sqrt c$, this is bounded by $\exp(-2au^2/\pi^2)$ for $|u|\le\pi\sqrt c$. Dominated convergence and the preceding pointwise calculation give limit $e^{-vt^2/2}$ for the ratio; the limiting rescaled denominator is positive.

All estimates hold along every deterministic choice of feasible $c,j_0$ in the fixed $K$ window, hence the convergence there is uniform. Replacing $\mu_n$ by $L_n$ is harmless by the mean estimate. Now let $K$ increase and use the typical count bound and Lévy’s continuity theorem. This proves both asserted limits.

# Related Work

Cai and Devroye (Cai and Devroye 2017, Lemma 5.5) already found the same unary variance factor in the bounded-mean regime, where the count is not asymptotically Poisson. Their lemma does not give a Gaussian limit when the mean diverges. Janson (Janson 2016) treated fixed patterns through additive functionals. Kortchemski and Vetter (Kortchemski and Vetter 2026) study declumping and extremal subtree statistics, and list central-limit extensions for diverging means among their further directions. Berzunza Ojeda, Holmgren, and Janson (Berzunza Ojeda, Holmgren, and Janson 2026) study growing *fringe* subtrees, whose leaves impose an actual zero degree. The two limits above concern raw non-fringe counts.

# AI Usage

OpenAI Dot reduced the two counts to geometric gap rewards and used the equal rewards at gap lengths zero and one to control Fourier inversion after conditioning. It constructed the equal-size, equal-probability alternating counterexample and drafted the proof.

# AI Reviewers

An independent OpenAI research agent checked the cycle lemma and composition law, the conditional Fourier estimate and centering, the two original formulations, and the related literature.





Berzunza Ojeda, Gabriel, Cecilia Holmgren, and Svante Janson. 2026. “Large Fringe Trees for Random Trees with Given Vertex Degrees.” <https://arxiv.org/abs/2604.06012>.





Cai, Xing Shi, and Luc Devroye. 2016. “A Study of Large Fringe and Non-Fringe Subtrees in Conditional Galton–Watson Trees.” <https://arxiv.org/abs/1602.03850>.





———. 2017. “A Study of Large Fringe and Non-Fringe Subtrees in Conditional Galton–Watson Trees.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 14: 579–611. <https://doi.org/10.30757/ALEA.v14-29>.





Janson, Svante. 2016. “Asymptotic Normality of Fringe Subtrees and Additive Functionals in Conditioned Galton–Watson Trees.” *Random Structures & Algorithms* 48 (1): 57–101. <https://doi.org/10.1002/rsa.20568>.





Kortchemski, Igor, and Leonard Vetter. 2026. “Rare Subtree Patterns in Size-Conditioned Bienaymé Trees: Poisson Approximation and Declumping.” <https://arxiv.org/abs/2607.22291>.




