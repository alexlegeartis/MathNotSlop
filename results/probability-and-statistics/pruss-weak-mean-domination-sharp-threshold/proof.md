# Sharp threshold scaling under weak mean domination (1997)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A comparison theorem of Pruss bounds the tail of a sum of independent symmetric random variables by that of an independent identically distributed sum, under weak mean domination with constant $K$. We prove that the argument of the dominating tail can be taken to be a constant times $K^{-1/2}$ times the original threshold, with a prefactor of order $K$. Both orders are optimal. The proof uses a Bernoulli thinning estimate for Rademacher sums, derived from a comparison of their even moments, and then applies Pruss's original comparison theorems.

## Original question

Let $Y_1,\ldots,Y_n$ be independent symmetric real random variables and let $X$ be a real random variable. Following Pruss, say that the $Y_i$ are $K$-weakly mean dominated by $X$, for $K\ge1$, if
$$
 \frac1n\sum_{i=1}^n\mathbb P(|Y_i|\ge t)
 \le K\mathbb P(|X|\ge t)\qquad(t>0).
\tag{1}
$$
Writing $X_1,\ldots,X_n$ for independent copies of $X$, Pruss's Theorem 1 establishes
$$
 \mathbb P\left(\left|\sum_iY_i\right|\ge t\right)
 \le C(K)\mathbb P\left(\left|\sum_iX_i\right|\ge\alpha(K)t\right).
\tag{2}
$$
No symmetry or moment assumption on $X$ is imposed. Remark 1 gives $C(K)=O(K)$ and $\alpha(K)$ of order $K^{-1}$. In Open Problem 1, Pruss asks for the optimal order of the dependence of $\alpha(K)$ on $K$. The definition is on p. 652; Theorem 1, Remark 1, and Open Problem 1 are on [p. 653 of the original article](https://www.numdam.org/item/AIHPB_1997__33_5_651_0.pdf#page=4). The explicit constants in Remark 1 arise in the symmetric reduction; we work with absolute constants throughout.

**Theorem.** There are absolute constants $A,B>0$ such that, under (1), for every $t>0$,
$$
 \mathbb P\left(\left|\sum_iY_i\right|\ge t\right)
 \le AK\,\mathbb P\left(\left|\sum_iX_i\right|
 \ge \frac{Bt}{\sqrt K}\right).
\tag{3}
$$
Conversely, for each fixed $K\ge1$, if (2) holds uniformly for all $n,t,X,Y_i$ subject to (1), with $C(K)<\infty$ and $\alpha(K)>0$, then
$$
 \alpha(K)\le K^{-1/2},\qquad C(K)\ge K.
\tag{4}
$$
Thus the orders are simultaneously optimal. We do not assert attainability of the exact threshold constant $K^{-1/2}$.

## Bernoulli thinning

Let $a_1,\ldots,a_n\ge0$ be finite deterministic numbers. Let $\varepsilon_i$ be independent Rademacher variables (each sign has probability $1/2$). Independently let $\delta_i$ be iid Bernoulli variables with mean $q$, where $0<q\le1$. Put
$$
 S=\sum_{i=1}^n a_i\varepsilon_i,\qquad
 T=\sum_{i=1}^n a_i\varepsilon_i\delta_i.
$$
We prove the distribution-free inequality
$$
 {\mathbb P}(|S|\ge t)
  \le \frac{256}{9q}\,
        {\mathbb P}(|T|\ge \sqrt q\,t/16)
 \quad(t>0).
\tag{5}
$$
The even-moment expansions have nonnegative terms.

For a nonnegative integer vector $u=(u_1,\ldots,u_n)$, let $|u|=\sum u_i$ and $s(u)=\#\{i:u_i>0\}$. For every positive integer $r$,
$$
 {\mathbb E}T^{2r}
  =(2r)!\sum_{|u|=r}q^{s(u)}
                  \prod_{i=1}^n\frac{a_i^{2u_i}}{(2u_i)!}.
\tag{6}
$$
This follows by the multinomial theorem, independence of signs, and $\delta_i^j=\delta_i$ for $j>0$. A zero coefficient raised to the zeroth power in this formula is interpreted as $1$, as usual. The formula for $S$ is the special case $q=1$. Since $s(u)\le r$, comparison term by term gives
$$
 \|T\|_{2r}\ge \sqrt q\,\|S\|_{2r}.
\tag{7}
$$

We also need moment control in the opposite direction. For each nonnegative integer vector $w$ with $|w|=2r$, split it deterministically as $w=u+v$, where $|u|=|v|=r$. Fill $u$ with the first $r$ units of $w$, taking coordinates in index order, and put the rest in $v$. At most one coordinate can be positive in both $u$ and $v$. Hence $s(u)+s(v)\le s(w)+1$. For $0<q\le1$ this implies
$$
 q^{s(w)}\le q^{-1}q^{s(u)+s(v)}.
$$
Also $(2w_i)!\ge(2u_i)!(2v_i)!$ for each coordinate. The map $w\mapsto (u,v)$ is injective because $w=u+v$. Positivity in (6) therefore gives
$$
\begin{aligned}
 {\mathbb E}T^{4r}
 &=(4r)!\sum_{|w|=2r}q^{s(w)}
                \prod_i\frac{a_i^{2w_i}}{(2w_i)!}\\
 &\le q^{-1}(4r)!
       \sum_{\substack{|u|=r\\|v|=r}}
          q^{s(u)+s(v)}
                 \prod_i\frac{a_i^{2u_i+2v_i}}{(2u_i)!(2v_i)!}\\
 &=q^{-1}{4r\choose 2r}({\mathbb E}T^{2r})^2
 \le q^{-1}4^{2r}({\mathbb E}T^{2r})^2 .
\end{aligned}
\tag{8}
$$
In particular, at $q=1$, $\|S\|_{4r}\le2\|S\|_{2r}$.

If every $a_i=0$, (5) holds trivially. Otherwise the moments of $T$ are positive. Paley–Zygmund applied to $|T|^{2r}$ with parameter $2^{-2r}$, using (8), gives
$$
 {\mathbb P}(|T|\ge \tfrac12\|T\|_{2r})
 \ge\frac{(1-2^{-2r})^2({\mathbb E}T^{2r})^2}
          {{\mathbb E}T^{4r}}
 \ge \frac{9q}{16\cdot4^{2r}}.
\tag{9}
$$
For $t>\sum_i a_i$, the left side in (5) is zero. Assume $0<t\le\sum_i a_i$, and write $m_r=\|S\|_{2r}$. Then $m_r$ is nondecreasing and tends to $\sum_i a_i$, since the event of all positive signs has positive probability.

If $m_1>t/4$, (7) gives $\tfrac12\|T\|_2>\sqrt q\,t/8$. Taking $r=1$ in (9) yields
$$
 {\mathbb P}(|T|\ge\sqrt q\, t/16)\ge 9q/256.
$$
Since any probability is at most one, (5) follows in this case.

If $m_1\le t/4$, let $r$ be the largest positive integer satisfying $m_r\le t/4$. Such an $r$ exists and is finite because the limit of $m_r$ is at least $t>t/4$. By monotonicity of norms, $m_{r+1}\le\|S\|_{4r}\le2m_r$ for $r\ge1$. Consequently $m_r>t/8$. By (7), half the $2r$-norm of $T$ is greater than $\sqrt q\,t/16$. Markov's inequality and (9) now give
$$
 {\mathbb P}(|S|\ge t)\le4^{-2r},\qquad
 {\mathbb P}(|T|\ge\sqrt q\,t/16)
      \ge(9q/16)4^{-2r}.
$$
This is even stronger than (5). All threshold comparisons are valid with non-strict tail events, including atoms. The proof of (5) is complete.

## The comparison under weak mean domination

Given the independent symmetric $Y_i$, we may realize their joint law as that of $A_i\varepsilon_i$, where the $A_i\ge0$ are independent with the respective laws of $|Y_i|$, and the independent signs are independent of all $A_i$. Take $q=1/K$ and independent Bernoulli selectors $\delta_i$ of mean $q$. Conditioning on the realizations of all $A_i$ and integrating (5) shows
$$
 {\mathbb P}\left(\left|\sum_iY_i\right|\ge t\right)
 \le \frac{256K}{9}\,
  {\mathbb P}\left(\left|\sum_i\delta_iY_i\right|
                          \ge t/(16\sqrt K)\right).
\tag{10}
$$
No moments of the original random variables are assumed: all moment calculations were performed on deterministic finite coefficients.

Set $V_i=\delta_iY_i$. These variables are independent and symmetric. Let $Z$ have the average of their distributions, i.e.
$$
 \mathcal L(Z)=(1-q)\delta_0+\frac{q}{n}\sum_i\mathcal L(Y_i).
$$
Here $\delta_0$ denotes the Dirac probability measure at zero, not a selector. The $V_i$ therefore regularly cover $Z$ in Pruss's precise §2 sense (p. 657); this means the average of expectations of every bounded Borel function equals its expectation under $Z$.

We now apply three comparisons proved or stated in Pruss's article.

* Proposition 1 (p. 660, §4.2) applies to independent symmetric variables regularly covering a symmetric $Z$. For iid copies $Z_i$ it gives
$$
 {\mathbb P}(|\sum_i V_i|\ge u)
       \le 8{\mathbb P}(|\sum_i Z_i|\ge u/2).
$$
* Theorem 2 (pp. 656–657, §1.3) applies to two collections of independent symmetric variables, each dominated in absolute value coordinate by coordinate. It bounds the sum tail of the dominated collection by twice the sum tail of the dominating collection, without scaling the threshold.
* Lemma 2 (p. 660, §4.1) states that there is an absolute $c>0$ such that for every iid real $X_i$, without a symmetry or moment assumption, and independent iid Rademacher signs $\eta_i$,
$$
 {\mathbb P}(|\sum_i\eta_i X_i|\ge u)
       \le c{\mathbb P}(|\sum_i X_i|\ge u/c).
$$
It is credited by Pruss to Montgomery-Smith's 1993 comparison of iid sums, Corollary 5.

By (1),
$$
 {\mathbb P}(|Z|\ge u)
    =\frac{q}{n}\sum_i{\mathbb P}(|Y_i|\ge u)
    \le{\mathbb P}(|X|\ge u),\qquad u>0.
$$
Thus $|Z|$ is stochastically dominated by $|X|$, and the variables $\eta_i X_i$ are independent symmetric and have magnitudes distributed as $|X|$. We can apply the three original comparisons in succession to the right side of (10). The conclusion is (3), for example with $A=(4096/9)c$, $B=1/(32c)$, taking $c\ge1$ if necessary. This establishes the upper bound in the full original generality of real $K\ge1$, independent symmetric summands, arbitrary dominating $X$, all positive $t$, and all $n$.

The improved dependence comes from (5): we thin each summand independently, rather than passing to a regular covering of $Kn$ variables and cutting the threshold by $K$. The subsequent regular-cover and symmetry comparisons are precisely the original proof tools.

## Sharpness

Fix any real $K\ge1$. Let $Y_i$ be independent Rademacher variables, and let $X$ have distribution
$$
 {\mathbb P}(X=1)={\mathbb P}(X=-1)=1/(2K),
 \qquad {\mathbb P}(X=0)=1-1/K.
$$
Condition (1) holds with equality for $0<t\le1$; outside that range both sides vanish. In this example the variances of $Y_i$ and $X_i$ are $1$ and $1/K$.

If (2) holds with finite $C(K)$ and positive $\alpha(K)$ uniformly for all $n$, apply it at $t=s\sqrt n$ for fixed $s>0$ and let $n\to\infty$. The central limit theorem yields
$$
 {\mathbb P}(|G|\ge s)\le
 C(K){\mathbb P}(|G|\ge \alpha(K)\sqrt K\, s),
$$
where $G$ is standard normal; these events have continuity boundaries. If $\alpha(K)\sqrt K>1$, the ratio of these Gaussian tails tends to infinity as $s\to\infty$, since $\log{\mathbb P}(|G|\ge s)=-s^2/2+O(\log s)$. This contradicts finite $C(K)$. The Gaussian tail asymptotic follows, for instance, by integrating the normal density over $[s,s+1/s]$ for a lower bound and using $\int_s^\infty \exp(-x^2/2)\,dx\le s^{-1}\exp(-s^2/2)$ for an upper bound. Hence $\alpha(K)\le1/\sqrt K\le1$.

Finally take $n=1,t=1$ in (2) for the same example. Since $0<\alpha(K)\le1$, the right-hand probability before multiplication is exactly $1/K$, while the left side is one. Thus $C(K)\ge K$, proving (4). This lower bound does not require the exact sharp constant in (3).

## Related work

The notion of weak mean domination in (1) is attributed by Pruss to Gut. Pruss's own proof uses an integer padding to $Kn$ summands and an elementary threshold of order $t/K$. The regular-cover comparison (Proposition 1), coordinatewise stochastic comparison (Theorem 2), and symmetry reduction (Lemma 2) used here are all from his article. The last employs Montgomery-Smith's 1993 comparison of iid sums, Corollary 5.

Montgomery-Smith and Pruss (2001) subsequently obtained the regular-cover comparison with absolute constants for arbitrary independent Banach-valued variables, thereby answering Pruss's separate Open Problem 4. This fixed comparison does not provide the varying-$K$ reverse thinning estimate in (5). Pruss (2003), Corollaries 2 and 3, uses weak mean domination in complete-convergence problems. Mattner (2006/2009), Theorem 3.1, gives related fixed-sequence tail comparisons, including a direct application of Pruss's coordinatewise comparison.

General connections between tails and moments of independent sums were developed by Hitczenko and Montgomery-Smith (2001), notably Theorems 5.1, 6.1 and 6.2. Their moment-growth estimates with a maximal-summand correction also give a route to the moment-doubling control in (8). The elementary splitting argument above gives this estimate directly, and (7) provides the required comparison of the thinned and unthinned sums. More recently, Kontorovich (2026), Theorem 2.3 and Section 11, obtained an upper bound on the convex expectation of a Bernoulli-thinned sum of independent centered variables, in terms of the corresponding expectation of the unthinned sum. This is a different direction from the reverse, rescaled tail comparison used here. Our result concerns Pruss's real-valued Open Problem 1 and not the Banach-valued Open Problem 2 or his other questions.

## References

- Pruss, Alexander R.. *Comparisons between tail probabilities of sums of independent symmetric random variables*. Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 33 (1997), 651–671. [DOI](https://doi.org/10.1016/S0246-0203(97)80108-2); [Full text](https://www.numdam.org/item/AIHPB_1997__33_5_651_0.pdf).
- Montgomery-Smith, Stephen J.. *Comparison of sums of independent identically distributed random vectors*. Probability and Mathematical Statistics 14 (1993), 281–285. [Full text](https://arxiv.org/abs/math/9310214).
- Montgomery-Smith, Stephen J. and Pruss, Alexander R.. *A comparison inequality for sums of independent random variables*. Journal of Mathematical Analysis and Applications 254 (2001), 35–42. [DOI](https://doi.org/10.1006/jmaa.2000.7200); [Full text](https://arxiv.org/abs/math/9811124).
- Pruss, Alexander R.. *A general Hsu-Robbins-Erdős type estimate of tail probabilities of sums of independent identically distributed random variables*. Periodica Mathematica Hungarica 46 (2003), 181–201. [DOI](https://doi.org/10.1023/A:1025992211128); [Full text](https://arxiv.org/abs/math/0204022).
- Mattner, Lutz. *Lower bounds for tails of sums of independent symmetric random variables*. Theory of Probability and its Applications 53 (2009), 334–339. [DOI](https://doi.org/10.1137/S0040585X97983651); [Full text](https://arxiv.org/abs/math/0609200).
- Hitczenko, Paweł and Montgomery-Smith, Stephen. *Measuring the magnitude of sums of independent random variables*. The Annals of Probability 29 (2001), 447–466. [DOI](https://doi.org/10.1214/aop/1008956339); [Full text](https://arxiv.org/abs/math/9909054).
- Kontorovich, Aryeh. *A local-to-global principle for $f$-divergence homogenization*. 2026. [Full text](https://arxiv.org/abs/2610.31164v1).

## AI Usage

OpenAI Dot developed the Bernoulli thinning argument, derived the sharpness examples, and checked the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher checked the original question, the complete argument, and the relevant prior work.
