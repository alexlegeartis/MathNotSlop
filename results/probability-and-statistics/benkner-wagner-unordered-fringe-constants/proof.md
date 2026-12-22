# Exact constants for unordered fringe subtrees (2020)

## Original question

A fringe subtree consists of a vertex and all its descendants. Count distinct shapes, not occurrences, and measure size by the number of leaves. Let \(F_n\) count unordered shapes in a uniform ordered full binary tree, \(G_n\) count unordered shapes in a random binary search tree, and \(J_n\) count ordered shapes in that same search-tree model. The search tree is formed by inserting \(n-1\) uniformly permuted keys and filling missing children with external leaves. Seelbach Benkner and Wagner give lower and upper endpoints \(c_i\) for the normalized counts in [Section 5, p. 21 of their 2020 preprint](https://arxiv.org/pdf/2003.03323#page=21):

> Is it possible to determine constants \(\alpha_1,\alpha_2,\alpha_3\) with \(c_1\le\alpha_1\le c_2\), \(c_3\le\alpha_2\le c_4\) and \(c_5\le\alpha_3\le c_6\), such that
>
> \[
> \begin{aligned}
> \mathbb E(F_n)&=\frac{\alpha_1n}{\sqrt{\log n}}(1+o(1)),\\
> \mathbb E(G_n)&=\frac{\alpha_2n}{\log n}(1+o(1)),\quad
> \mathbb E(J_n)=\frac{\alpha_3n}{\log n}(1+o(1)),
> \end{aligned}
> \]
>
> respectively, and
>
> \[
> \frac{F_n}{n/\sqrt{\log n}}\xrightarrow{\mathbb P}\alpha_1,\quad
> \frac{G_n}{n/\log n}\xrightarrow{\mathbb P}\alpha_2,\quad
> \text{and }\frac{J_n}{n/\log n}\xrightarrow{\mathbb P}\alpha_3\text{?}
> \]

## Result

Write \(C_r=\binom{2r}{r}/(r+1)\) for the Catalan numbers. Let \(c_r^{\mathrm U},c_r^{\mathrm B}\) be the probabilities that two independent \(r\)-leaf trees have the same unordered shape in the uniform model and the search-tree model, respectively. Define
\[
\begin{aligned}
\gamma&=\sum_{r\ge1}4^{1-2r}C_{r-1}^2 c_r^{\mathrm U},
& h_{\mathrm U}&=(1+\gamma)\log 2,\\
\mu&=\sum_{j\ge1}\frac{2\log_2 j}{(j+1)(j+2)},
& h_{\mathrm B}&=(\mu+\nu-1)\log 2,\\
\nu&=\sum_{r\ge1}\frac{2c_r^{\mathrm B}}{(2r-1)(2r)(2r+1)}.
\end{aligned}
\]
All unmarked logs are natural.

**Theorem.** In probability and in \(L^1\),
\[
\frac{F_n}{n/\sqrt{\log n}}\longrightarrow
2\sqrt{\frac{h_{\mathrm U}}{\pi}}=1.0591261434\ldots,\qquad
\frac{G_n}{n/\log n}\longrightarrow
2h_{\mathrm B}=1.5470025923\ldots .
\]

These are the two lower constants of the 2020 paper. For the third model, [Wagner (2024), Theorem 1](https://doi.org/10.4230/LIPIcs.AofA.2024.13), proved the constant \(2\mu\log 2=2.4071298335\ldots\). Each \(c_r\) is a finite sum of squared shape probabilities, so the series define exact constants. The tails of the symmetry series after \(R\) terms are \(O(R^{-2})\) by the Catalan estimate and \(c_r\le1\); the \(\mu\) tail is \(O((1+\log R)/R)\). The displayed decimals are those of the cited papers.

## Proof

### Probability of an unordered shape

Let \(p_k(t)\) be the probability of an ordered \(k\)-leaf shape \(t\), and \(w_k([t])\) the probability of its unordered class. All ordered representatives of a class have the same \(p_k\). This is immediate in the uniform model. In the search-tree model the ordered split at a \(k\)-leaf root is uniform over the \(k-1\) possibilities, and the two subtrees are independent given their sizes. Thus \(p_k(t)=\prod_v(k(v)-1)^{-1}\), over internal vertices \(v\), where \(k(v)\) is the leaf count below \(v\). This product is invariant under child swaps. A class has \(2^{k-1}/|\operatorname{Aut}(t)|\) ordered representatives: at each internal root the order contributes a factor two if the child classes differ, and a swap contributes a factor two to the automorphism group precisely when they agree. Induction therefore gives
\[
w_k([t])=p_k(t)\frac{2^{k-1}}{|\operatorname{Aut}(t)|}.
\tag{1}
\]

For a random \(k\)-leaf tree \(T_k\), \(\log_2|\operatorname{Aut}(T_k)|\) counts vertices whose children have the same unordered fringe shape. In the uniform model this count divided by \(k\) tends in probability to \(\gamma\), by [Bóna–Flajolet, Theorem 2](https://doi.org/10.1239/jap/1261670685) (also [Seelbach Benkner–Wagner, Theorem 5](https://arxiv.org/pdf/2003.03323#page=11)). In the search-tree model the limit is \(\nu\), by [Holmgren–Janson, Theorem 1.14](https://arxiv.org/abs/1406.6883), applied to the symmetry count as in [Seelbach Benkner–Wagner, pp. 14–16](https://arxiv.org/pdf/2003.03323#page=14).

The series are the matching mean symmetry counts per leaf. In the uniform model the limiting expected number of \(j\)-leaf occurrences per leaf is \(4^{1-j}C_{j-1}\), by the Catalan subtree-replacement count. The weights sum to \(2\), the limit of the total vertex count divided by leaf count, so truncating sizes has vanishing error. Given \(j=2r\) leaves, the root split \(r,r\) occurs with probability \(C_{r-1}^2/C_{2r-1}\); then the two ordered child trees are independent uniforms. In the search-tree model the size weights are \(2/[j(j+1)]\), by the exact size profile for \(j<n\), and the equal split has probability \(1/(2r-1)\). These weights also sum to \(2\), allowing truncation. Multiplying by the appropriate \(c_r\) gives the symmetry series; odd sizes contribute zero.

In the uniform model the Catalan asymptotic implies \(-k^{-1}\log_2 p_k(T_k)\to 2\). For search trees the same quantity tends in probability to \(\mu\), by [Fill, Theorem 4.1, as stated in Seelbach Benkner–Wagner, Theorem 6](https://arxiv.org/pdf/2003.03323#page=13). Substitution into (1) gives
\[
-\frac1k\log w_k([T_k])\xrightarrow{\mathbb P} h,\qquad
h=h_{\mathrm U}\text{ or }h_{\mathrm B}.
\tag{2}
\]

### Counts above logarithmic size

Let \(X_{n,k}\) count all \(k\)-leaf fringe occurrences. Set \((A,s)=(1/\sqrt\pi,3/2)\) in the uniform model and \((A,s)=(2,2)\) in the search-tree model. For any fixed \(a>0\) and \(0<\eta<1/3\), uniformly for \(a\log n\le k\le n^\eta\), [Seelbach Benkner–Wagner, Lemmas 1–2](https://arxiv.org/pdf/2003.03323#page=5) give
\[
\mathbb E X_{n,k}=(A+o(1))nk^{-s},\qquad
\operatorname{Var}X_{n,k}=O(nk^{-s}).
\]
The mean total count beyond \(n^\eta\) is \(O(n^{1-\eta(s-1)})\). The same lemmas give the mean count whose class belongs to any chosen set of size-\(k\) classes: apply their ordered-shape formula to its preimage, so this mean is \(\mathbb E X_{n,k}\) times the \(w_k\)-probability of the set.

For \(u=a\log n+O(1)\), summing the means and using the variance bounds gives
\[
\frac{(\log n)^{s-1}}n\sum_{k\ge u}X_{n,k}\xrightarrow{L^1}
\frac{A}{s-1}a^{1-s}.
\tag{3}
\]
Up to \(n^\eta\), the mean absolute deviation of the sum is at most the sum of the standard deviations, \(O(\sqrt n\,n^{\eta/4})\) in the uniform model and \(O(\sqrt n\log n)\) in the search-tree model. Both are negligible, as is the upper tail by its mean bound.

### Matching upper bound

Fix \(0<\varepsilon<1\) and \(\delta>0\) with \((1-\varepsilon)(h+\delta)<h\). Put \(u=\lceil(1-\varepsilon)\log n/h\rceil\). There are at most \(\exp((h+\delta)k)\) classes with \(w_k\ge \exp(-(h+\delta)k)\), since their masses sum to at most one. Over \(k<u\), the number of those classes is \(O(n^{(1-\varepsilon)(h+\delta)/h})\), negligible against \(n/(\log n)^{s-1}\). At sizes \(k<b\log n\) with \(0<b<(1-\varepsilon)/h\) and \(b\log 4<1\), even the count of all ordered shapes is \(O(n^{b\log 4})\).

For the other sizes \(b\log n\le k<u\), (2) makes the \(w_k\)-mass of classes with \(w_k<\exp(-(h+\delta)k)\) uniformly \(o(1)\). Their expected number of occurrences, and hence of distinct classes, is bounded by that \(o(1)\) times the expected total count above \(b\log n\). By (3) and Markov's inequality this is negligible in expectation and in probability. All classes at sizes \(k\ge u\) are bounded in number by the total occurrences in (3). Taking \(a=(1-\varepsilon)/h\) provides the upper constant \(\frac{A}{s-1}(h/(1-\varepsilon))^{s-1}\) both in expectation and in probability. Let \(\varepsilon\) decrease to zero.

The lower bounds in [Seelbach Benkner–Wagner, Theorems 1–2](https://arxiv.org/pdf/2003.03323#page=3) hold in expectation and with probability tending to one, with constants arbitrarily close to \(\frac{A}{s-1}h^{s-1}\). They match the upper bounds just proved. Finally, for nonnegative \(Z_n\), convergence to \(c\) in probability and in expectation gives \(L^1\) convergence by \(\mathbb E|Z_n-c|=\mathbb E Z_n-c+2\mathbb E(c-Z_n)_+\) and bounded convergence in probability.

## Related Work

[Seelbach Benkner and Wagner (2020)](https://arxiv.org/abs/2003.03323) proved the lower constants and the size-profile estimates. Their [expanded article (2022), Theorems 3–4](https://doi.org/10.1007/s00453-022-01013-y), retains unequal lower and upper constants. [Wagner (2024)](https://doi.org/10.4230/LIPIcs.AofA.2024.13) proved the ordered search-tree asymptotic in Theorem 1 and the unordered recursive-tree asymptotic in Theorem 4, which concerns another model. His Section 5 identifies the typical-shape strategy as applicable when probabilities of typical shapes are known. The present proof uses it with the probabilities of unordered classes, rather than those of their ordered representatives. The contribution is the two matching upper bounds, not a new general strategy or a new proof of the ordered case. [Holmgren, Ischebeck and Janson (2026), Section 1](https://doi.org/10.4230/LIPIcs.AofA.2026.19), study additive counts of fringe occurrences in split trees, not the number of distinct unordered shapes. A targeted search through December 2026, including arXiv, Hexagon and author bibliographies, found no later statement of the two exact unordered asymptotics.

## AI Usage

OpenAI Dot developed the matching upper bounds by applying the ordered-to-unordered mass formula to the 2024 typical-shape strategy. It checked the size and logarithm normalizations and drafted the proof and literature comparison.

## AI Reviewers

A separate OpenAI research agent checked the class probabilities, entropy constants, uniform size-profile estimates and the proof of the matching upper bounds, as well as the original scope and the distinction from the 2024 results.

