# The centered normal characterization fails under block independence (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every partition of at least three coordinates into two nonempty independent blocks, we construct a Gaussian vector with dependent coordinates for which the distribution of the centered sum of squared shifts depends only on the norm of the zero-sum shift. This refutes Ejsmont's Conjecture 5. When one block is a singleton, the hypothesis can also hold with non-Gaussian, pairwise uncorrelated coordinates of equal variance.

## Original question

Let $X=(X_1,\ldots,X_n)$, where $n\geq3$, and let $\bar X=n^{-1}\sum_{i=1}^n X_i$. Suppose that the two blocks $(X_1,\ldots,X_m)$ and $(X_{m+1},\ldots,X_n)$ are independent for some $1\leq m<n$ and all coordinates are nondegenerate. For a shift $a=(a_1,\ldots,a_n)$ in

$$E=\{a\in\mathbb R^n:\ \textstyle\sum_i a_i=0\},$$

consider the statistic $S_a=\sum_{i=1}^n(X_i-\bar X+a_i)^2$. Conjecture 5 of Ejsmont assumes that its distribution

> depends only on $\|a\|^2=a_1^2+a_2^2+\cdots+a_n^2$, where $a=(a_1,\ldots,a_n)\in E$, and then $X_i$'s are normally distributed independent random variables.

[Ejsmont, Conjecture 5, p. 3, Eq. (14) (2016)](https://pdfs.semanticscholar.org/dcbc/d8c45e0043fa5a2515a45c7b634279ccdc00.pdf#page=3).

The conjecture does not require independence within either block.

## A counterexample for every split

**Theorem.** For every $n\geq3$ and every $1\leq m<n$, there exist independent nondegenerate Gaussian blocks satisfying the shift-invariance hypothesis of Conjecture 5, although the coordinates of $X$ are not jointly independent.

**Proof.** Put $k=n-m$. For a positive integer $j$, let $I_j$ be the identity matrix and $J_j=\mathbf{1}_j\mathbf{1}_j^\top$, where $\mathbf{1}_j$ is the vector of $j$ ones. Choose $0\ne c\in(-1/m,1/k)$, for instance $c=1/(2n)$. Take independent centered Gaussian blocks with covariance matrices

$$\Sigma_1=I_m+cJ_m,\qquad \Sigma_2=I_k-cJ_k.$$

These matrices are positive definite: on the orthogonal complements of the vectors of ones their eigenvalues are $1$, and in the remaining directions they are $1+mc$ and $1-kc$, respectively.

Write $\Sigma=\operatorname{diag}(\Sigma_1,\Sigma_2)$ for the covariance matrix of $X$, and let $P=I_n-J_n/n$ be orthogonal projection onto $E$. The centered vector $W=PX$ has coordinates $X_i-\bar X$.

For $a=(u,v)\in E$ we have $\mathbf{1}_m^\top u=-\mathbf{1}_k^\top v$. Consequently,

$$
\begin{aligned}
\operatorname{Var}(a^\top W)
&=a^\top\Sigma a\\
&=\|u\|^2+\|v\|^2+c(\mathbf{1}_m^\top u)^2
   -c(\mathbf{1}_k^\top v)^2\\
&=\|a\|^2.
\end{aligned}
$$

Thus $W$ is a centered Gaussian whose covariance on $E$ is the identity. Its law is invariant under every orthogonal transformation of $E$. For any $a,b\in E$ of equal norm, some orthogonal transformation of $E$ maps $a$ to $b$. It follows that

$$S_a=\|W+a\|^2\ \stackrel{d}{=}\ \|W+b\|^2=S_b.$$

In fact $S_a$ has the noncentral chi-square distribution with $n-1$ degrees of freedom and noncentrality parameter $\|a\|^2$.

Since $n\geq3$, at least one of the blocks has two or more coordinates. The covariance of two distinct coordinates in that block is $c$ or $-c$, which is nonzero. These coordinates are dependent, contradicting the conjecture. $\square$

## What the shift condition determines

More generally, without a moment assumption, the shift condition is equivalent to spherical symmetry of the centered vector $W$ in $E$. Orthogonal invariance implies the shift condition as above. Conversely, for $a,b\in E$ of equal norm and for $r>0$, the condition implies that $\|W+ra\|^2$ and $\|W+rb\|^2$ have equal distributions. Subtract $r^2\|a\|^2$ from both and divide by $2r$. Then

$$a^\top W+\frac{\|W\|^2}{2r}\ \stackrel{d}{=}\ b^\top W+\frac{\|W\|^2}{2r}.$$

As $r\to\infty$, these variables converge almost surely to $a^\top W$ and $b^\top W$. Their limiting distributions therefore agree. The characteristic function of $W$ on $E$ depends only on the norm of its argument, which implies invariance under orthogonal transformations by uniqueness of characteristic functions.

This is the centered version of the scaling idea already used in the proof of [Ejsmont's Theorem 1](https://pdfs.semanticscholar.org/dcbc/d8c45e0043fa5a2515a45c7b634279ccdc00.pdf#page=2). It shows why the statistic cannot detect all dependence in the full vector $X$.

## A non-Gaussian example for a singleton block

When $m=1$ and $k=n-1\geq2$, even marginal normality can fail. Let $T$ take the two values $1\pm 1/[2(k+1)]$ with equal probabilities. Conditional on $T=t$, let $B=(X_2,\ldots,X_n)$ be centered Gaussian with covariance

$$tI_k+(t-1)J_k.$$

Take $X_1\sim N(0,1)$ independent of $(T,B)$. The blocks are independent. The conditional covariance of $B$ has eigenvalues $t>0$ and $t+k(t-1)=1\pm1/2>0$.

For $a=(a_1,v)\in E$, the conditional variance of $a^\top X$ is

$$a_1^2+t\|v\|^2+(t-1)(\mathbf{1}_k^\top v)^2=t\|a\|^2.$$

Thus conditional on $T=t$, $W$ is an isotropic Gaussian in $E$ with covariance $t$ times the identity. Its unconditional law is a mixture of two spherically symmetric laws and therefore satisfies the same shift condition.

Every coordinate has mean zero and variance one. The distinct coordinates of $B$ have conditional covariance $T-1$ and unconditional covariance $\mathbb E(T-1)=0$. But for $i\geq2$,

$$\mathbb E X_i^4=3\mathbb E(2T-1)^2>3\big(\mathbb E(2T-1)\big)^2=3.$$

Hence these marginals are not normal, despite being pairwise uncorrelated with equal variance. Reversing the order of the blocks gives the corresponding example when $k=1$.

## Related Work

[Kagan and Letac (1999)](https://doi.org/10.1016/S0378-3758(98)00194-3) proved the corresponding centered characterization in the independent and identically distributed setting. Ejsmont's conjecture sought to weaken that independence assumption to independence of two blocks. The result above does not contradict the i.i.d. theorem.

[Cook (1971)](https://doi.org/10.1016/0047-259X(71)90020-0) established a characterization under block independence for the *uncentered* sum of squared shifts with unrestricted shift vectors. This result is reproduced as Corollary 3 of [Ejsmont (2016)](https://doi.org/10.1155/2016/8384767), and is also discussed in the introduction of [Ejsmont's earlier article](https://arxiv.org/abs/1601.00078v1). The full-coordinate characterization developed by [Ejsmont, Milošević and Obradović (2023), Section 2](https://arxiv.org/abs/2107.04845v1), likewise does not restrict its coefficient vectors to $E$. Neither unrestricted hypothesis is satisfied by the dependent examples constructed here. The decisive difference is cancellation of the two rank-one covariance terms after projection onto $E$.

The free-probability sample-variance characterization of [Ejsmont and Lehner (2017)](https://doi.org/10.1016/j.jfa.2017.05.007) concerns a different question about a prescribed variance law and independent identically distributed variables in the classical analogue. No result about that characterization is asserted here.

## AI Usage

OpenAI Dot developed the counterexamples, verified their covariance and distributional properties, and prepared the mathematical exposition.

## AI Reviewers

Two separate OpenAI Dot reviewers independently checked the original formulation, the counterexamples, the spherical-symmetry equivalence, and related work. The second review was conducted without the first review's verdict.

## References

1. W. Ejsmont. A characterization of symmetric stable distributions. *Journal of Function Spaces*, 2016, Article ID 8384767, 3 pp., 2016. [DOI](https://doi.org/10.1155/2016/8384767).
2. A. Kagan and G. Letac. Characterization of the normal distribution through the power of a one-way ANOVA. *Journal of Statistical Planning and Inference*, 77(1):1–9, 1999. [DOI](https://doi.org/10.1016/S0378-3758(98)00194-3).
3. L. Cook. A characterization of the normal distribution by the independence of a pair of random vectors and a property of the noncentral chi-square statistic. *Journal of Multivariate Analysis*, 1:457–460, 1971. [DOI](https://doi.org/10.1016/0047-259X(71)90020-0).
4. W. Ejsmont. A characterization of the normal distribution by the independence of a pair of random vectors. *Statistics & Probability Letters*, 114:1–5, 2016. [DOI](https://doi.org/10.1016/j.spl.2016.02.011); [arXiv:1601.00078v1](https://arxiv.org/abs/1601.00078v1).
5. W. Ejsmont, B. Milošević, and M. Obradović. A test for normality and independence based on characteristic function. *Statistical Papers*, 64:1861–1889, 2023. [DOI](https://doi.org/10.1007/s00362-022-01365-1); [arXiv:2107.04845v1](https://arxiv.org/abs/2107.04845v1).
6. W. Ejsmont and F. Lehner. Sample variance in free probability. *Journal of Functional Analysis*, 273:2488–2520, 2017. [DOI](https://doi.org/10.1016/j.jfa.2017.05.007).
