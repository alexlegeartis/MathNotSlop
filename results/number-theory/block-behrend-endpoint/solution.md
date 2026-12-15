# The critical exponent for block Behrend sequences

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

A sequence is Behrend if its multiples have natural density one. We prove the endpoint conjectured by Tenenbaum in 1996 for his sufficient condition on a union of intervals. The exponent $1-\log 2$ is admissible under his three regularity assumptions. We also settle the equality cases of his power-law examples for arbitrary fixed logarithmic factors, even when the endpoint series converges. The proof counts squarefree divisors formed from primes in disjoint ranges. To control the overlap of two divisor events, we condition on the size ranges of the primes and average over a prime that occurs in only one of the two divisors.

## 1. The endpoint

All logarithms are natural. Let $1<T_1<T_2<\cdots$ tend to infinity and let $1<H_j\le T_{j+1}/T_j$. Write
$$
 \mathcal{A}=\bigcup_{j\ge1}(T_j,T_jH_j]\cap\mathbb{N},\qquad
 \mathcal{M}(\mathcal{A})=\bigcup_{a\in\mathcal{A}}a\mathbb{N} .
$$
Here $\mathbb{N}$ denotes the positive integers. The sequence $\mathcal{A}$ is called Behrend if $\mathcal{M}(\mathcal{A})$ has natural density one. Set
$$
 a_j=\log T_j,\qquad w_j=\log H_j,\qquad
 g_j=a_{j+1}-a_j,\qquad b=\log 2,\qquad \beta_0=1-b.
$$
Thus $0<w_j\le g_j$. We write $f\asymp g$ when both ratios are bounded.

**Theorem 1.** Suppose that, for all sufficiently large indices,
$$
 \begin{array}{ll}
 \mathrm{(i)} & a_{j+1}<2a_j,\\
 \mathrm{(ii)} & w_i\asymp w_j \quad(a_i\le a_j\le 2a_i),\\
 \mathrm{(iii)} & g_i\asymp g_j \quad(a_i\le a_j\le 2a_i),
 \end{array}
$$
with uniform constants. If
$$
\sum_{j\ge1}\frac{w_j}{1+w_j}
           \left(\frac{1+w_j}{a_j}\right)^{\beta_0}
 =\infty ,\tag{1}
$$
then $\mathcal{A}$ is Behrend. In fact its squarefree members already have this property.

This proves the conjecture stated immediately after Tenenbaum's Theorem 1 [4]. That theorem assumes (i)–(iii), divergence in (1) with an exponent $\beta>\beta_0$, and the width condition
$$
 \mathrm{(iv)}\qquad
 H_j>1+\exp(-a_j^\rho),\qquad
 0<\rho<\min\{3/5,\tfrac32(\beta-\beta_0)\}.
$$
The interval of allowed $\rho$ is empty at the endpoint. We impose no separate condition (iv). The original block convention also requires $1+T_j^{\eta-1}\le H_j\le T_j$ for some fixed $\eta>0$. These inequalities hold eventually under the hypotheses above, as follows from Lemma 3.

Theorem 1 is a sufficient condition, not a converse. Hall and Tenenbaum [2, Theorem 2] had already proved the endpoint for $T_j=\exp(j^{1/\beta_0})$ and $H_j=2$. The strict inequalities in the following more general example are due to [2] and [4]; see also [6, Theorem 3]. The assertion here concerns equality.

**Corollary 2.** Suppose for real $\sigma>-1$, $\tau$, $\gamma$ that
$$
 g_j\asymp j^\sigma(\log(2j))^\tau,\qquad
 w_j\asymp j^{-\alpha_0}(\log(2j))^\gamma ,
 \qquad
 \alpha_0=
 \begin{cases}
 \beta_0(\sigma_0-\sigma),&\sigma\le\sigma_0,\\
 \sigma_0-\sigma,&\sigma>\sigma_0,
 \end{cases}
 \qquad \sigma_0=b/\beta_0 .
$$
Then $\mathcal{A}$ is Behrend. In particular this holds when $T_{j+1}/T_j$ is bounded above and bounded away from one, and $H_j=1+j^{-\log 2}$.

The initial example of Erdős [1, pp. 77–78] motivated the latter case; the two-sided restriction on the ratios matters [4, Corollary 2 and discussion]. Corollary 2 does not follow just by substituting into (1): for instance $\sigma=\tau=0$, $\gamma=-2$ gives a convergent series at $\alpha_0=b$.

## 2. Regularity and divisibility

**Lemma 3.** Under (i)–(iii), $w_j\gg a_j^{-C}$ for some fixed $C>0$. For $t=2^k$ large choose the first index $j_0$ with $a_{j_0}\ge t$ and put
$$
 w=w_{j_0},\quad g=g_{j_0},\quad d=w/g,\quad U=\max(1,w),\quad
 \ell=\log(t/U),\quad x=\max(0,-\log d-b\ell).
$$
The part of (1) with $t\le a_j<2t$ is $\ll d e^{b\ell}$. Also, for a fixed $\kappa>0$ independent of $t$, the disjoint intervals
$$
\mathcal{W}=\bigcup_{3t\le a_j<6t}(a_j,a_j+\kappa w]\tag{2}
$$
lie in $[3t,7t]$ and in the union of the logarithms of the original real intervals. There are $\asymp t/g$ of them, with left endpoints separated by $\gg g$.

*Proof.* To compare two indices, advance from the smaller one $i$ to the last $h$ not beyond the target with $a_h\le2a_i$. If the target is not reached, move next to $h+1$. The first move uses (ii)–(iii) and the second uses them again since $a_{h+1}<2a_h$. These two steps increase $a_i$ by a factor greater than two unless the target has been reached. Thus $O(1+\log(a_j/a_i))$ comparisons suffice. Fixing $i$ gives the polynomial lower bound on $w_j$; within $[t/2,6t]$ all widths are comparable to $w$ and all gaps to $g$, since $t\le a_{j_0}<2t$.

In particular $g<2t$, and there are $O(t/g)$ points in $[t,2t)$. The sum in question is therefore
$$
 \ll (t/g)(w/U)(U/t)^{\beta_0}=d e^{b\ell}.
$$
The first point at least $3t$ is less than $6t$ by (i). Its predecessor is greater than $3t/2$; the gaps from that predecessor through the last point below $6t$ are $O(g)$. Covering a length $3t$ thus requires $\gg t/g$ points, using also that there is at least one. The upper bound and the separation follow from the lower bound on the gaps. Choose $\kappa$ small enough that $\kappa w\le t$ and $\kappa w\le w_j$ throughout the range.

$\square$

Select each prime $p$ independently with probability $1/p$. Every event depending on finitely many selections has probability equal to the natural density of the integers whose divisibility by these primes gives that event, by the Chinese remainder theorem. At scale $k$ we will seek a product of distinct selected primes whose logarithm belongs to $\mathcal{W}$. If the success probabilities have divergent sum over scales using pairwise disjoint sets of primes, $\mathcal{A}$ is Behrend: the density of integers giving no success among any finite selection of those scales equals the product of the failure probabilities. The product can be made arbitrarily small.

## 3. A lower bound on one scale

**Lemma 4.** Use the notation of Lemma 3. If $\ell$ is bounded above by a fixed constant, a single selected prime with logarithm in $\mathcal{W}$ exists with probability bounded below by a positive constant. Otherwise, for all sufficiently large $\ell$ with
$$
0\le x\le\beta_0\ell+\log 2 ,\tag{3}
$$
let $B=U\ell^4$. With probability $\gg e^{-x/2}$, a product of distinct selected primes with $\log p\in[B,8t]$ has logarithm in $\mathcal{W}$. For any fixed $C_1>0$, this probability is $\gg_{C_1}1$ if $x\le C_1\sqrt\ell$.

*Proof.* We give explicit details of the conditioning, since the products in the proof share most of their available prime factors.

### 3.1. Distribution of one prime

Write $\lambda_p=1/(p-1)$. For $\ell$ sufficiently large, $B\gg (\log t)^4$: if $U\le\sqrt t$ then $\ell\ge(\log t)/2$, and otherwise $B\ge\sqrt t$. For a logarithmic band $[L,2L)$ with $L\ge B$ and $2L\le8t$, or the band $[t,8t]$ with $L=t$, assign probabilities to the primes in the band in proportion to $\lambda_p$. For any interval of length $\kappa w$ wholly within the band and with $\kappa w\le L$, its probability is $\asymp w/L$. For an interval meeting the band only in part, the corresponding upper bound still holds.

Indeed the classical prime number theorem with error $O(X\exp(-c\sqrt{\log X}))$, by partial summation, gives
$$
\sum_{r<\log p\le s}\lambda_p
   =\log(s/r)+O(\exp(-c'\sqrt r))
   \qquad(r\le s\le 16r,\ r\to\infty).\tag{4}
$$
The change from $1/p$ to $\lambda_p$ and any endpoint conventions cost $O(e^{-r})$. The mass of a band is comparable to one. On the stated intervals the error is smaller than any fixed inverse power of $t$, whereas $w\gg t^{-C}$ by Lemma 3. A truncated interval is contained in one of full length in the band.

Let $\mathcal{Q}$ be the primes with $\log q\in[t,8t]$. The event of exactly one selected $q$ in $\mathcal{Q}$ has probability
$$
 \prod_{q\in\mathcal{Q}}(1-1/q)\sum_{q\in\mathcal{Q}}\lambda_q\asymp1 .
$$
Given this event, $q$ has precisely the weighted law above. Uniformly for $0\le z\le t$,
$$
\mathbb{P}(\log q+z\in\mathcal{W})\asymp (t/g)(w/t)=d ,\tag{5}
$$
because all the translated intervals lie within $[t,8t]$. This estimate for $\mathcal{Q}$ also holds when $\ell$ is bounded above, as it only requires the prime number theorem at $r\ge t$. In that case $w\gg t$, $g<2t$, so $z=0$ proves the first assertion.

### 3.2. Number of smaller primes

Take $\ell$ large and assume (3). Fix $\eta=2^{-10}$ and let $T=2^R B$ be the largest such endpoint at most $\eta t$, so $R\ge1$. Let $\mathcal{P}$ be the primes with logarithms in $[B,T)$, disjoint from $\mathcal{Q}$. By (4) on the $R$ bands,
$$
 \Lambda=\sum_{p\in\mathcal{P}}\lambda_p=\ell-4\log\ell+O(1).
$$
Let $N$ be the number of selected primes in $\mathcal{P}$. Conditional on $N=m$, order them uniformly at random. Their ordered law is that of $m$ independent draws with probabilities $\lambda_p/\Lambda$, conditioned on distinctness: both laws assign weights proportional to the product of the $\lambda_p$. In the independent model the probability of a collision is $O(m^2 e^{-B})$ by a union bound. In particular, uniformly for $m\le2\ell$,
$$
 \mathbb{P}(N=m)=
 \left(\prod_{p\in\mathcal{P}}(1-1/p)\right)
 \frac{\Lambda^m}{m!}\mathbb{P}(\text{distinct draws})
 =(1+o(1))e^{-\Lambda}\frac{\Lambda^m}{m!},
$$
since the logarithm of the product is $-\Lambda+O(e^{-B})$.

Consider all integers in the interval
$$
\ell+x/b\le m\le\ell+x/b+\sqrt\ell .\tag{6}
$$
For large $\ell$ these satisfy $\Lambda\le m\le 2\ell$. The probability that $N$ lies in this interval is $\gg e^{-0.4x}$, and is $\gg_{C_1}1$ when $x\le C_1\sqrt\ell$. In fact Stirling's formula and $v\log v-v+1\le(v-1)^2/2$ for $v\ge1$ give a lower bound
$$
 \gg \ell^{-1/2}\exp\left(-\frac{(m-\Lambda)^2}{2\Lambda}\right)
$$
for each of $\asymp\sqrt\ell$ integers. By (3) and (6) the exponent in absolute value is at most
$$
 \frac{(x/b+\sqrt\ell+O(\log\ell))^2}{2\Lambda}
 \le \left(\frac{\beta_0}{2b^2}+o(1)\right)x+O(1)
 \le 0.4x+O(1).
$$
For $x\le C_1\sqrt\ell$ the first fraction is $O_{C_1}(1)$.

### 3.3. Conditioning on the bands

Fix $m$ as in (6). Work for now with the independent draws $p_1,\ldots,p_m$ before imposing distinctness. Label each draw by the lower edge $L_i$ of its band $[L_i,2L_i)$, where the possible labels are $L=2^rB$ with $0\le r<R$. Put
$$
 n_L=\#\{i:L_i\le L\},\qquad y_L=\log(2L/U).
$$
With probability at least $1/2$ the labels satisfy $\sum_i 2L_i\le t$ and simultaneously
$$
n_L\le
 \begin{cases}
 1.32\, y_L,& x\le0.15\ell,\\
 y_L/b+0.04x,& x>0.15\ell
 \end{cases}
 \qquad\text{for every }L.\tag{7}
$$
Indeed each band has mass at most one in (4), and $m/\Lambda\le4$ for large $\ell$. Thus $\mathbb{E}\sum_i2L_i\le8\eta t$ and Markov's inequality treats the sum. Each $n_L$ is binomial with mean
$$
 \frac m\Lambda\sum_{\substack{p\in\mathcal{P}\\\log p<2L}}\lambda_p
 \le \left(1+\frac{x}{b\ell}+o(1)\right)y_L,
$$
uniformly since $4\log\ell\le y_L\le\ell$. In the first case this is at most $1.24y_L$. The binomial upper tail beyond $1.32y_L$ is at most $e^{-c y_L}$, whose sum over $L$ tends to zero as the $y_L$ increase by $b$. In the second case the mean is at most $y_L/b+o(\ell)$ by (3). The excess in (7) over the mean is then at least $0.003\ell$ for large $\ell$; the corresponding tail is $\le e^{-c'\ell}$, summable over the $O(\ell)$ labels. Here one can use the binomial bound $\mathbb{P}(X\ge\mu+h)\le\exp(-h^2/(2\mu+2h))$ for mean $\mu$ and $h>0$.

### 3.4. The overlap of two divisor events

Condition on any fixed list of labels satisfying the preceding bounds, and on exactly one selected $q\in\mathcal{Q}$. In the independent model, the draws remain independent within their respective prescribed bands and independent of $q$. For $I\subseteq\{1,\ldots,m\}$ put
$$
 z_I=\sum_{i\in I}\log p_i,\qquad
 E_I=\{\log q+z_I\in\mathcal{W}\},\qquad
 X=\sum_I \mathbf{1}_{E_I}.
$$
The bound $\sum_i2L_i\le t$ guarantees $z_I\le t$ for every realization. By (5), $\mathbb{E} X\asymp 2^m d$.

For $I\ne J$ choose an index $i$ from the symmetric difference whose label $L$ is largest, breaking ties by index. Interchange $I,J$ if necessary so that $i\in I\setminus J$. Hold fixed all the smaller-prime draws except $p_i$. Averaging first over the possible $q$, the probability of $E_J$ is $O(d)$, since it does not use $p_i$. For each such $q$, the draw $\log p_i$ must fall in a translate of $\mathcal{W}$ for $E_I$ to hold. At most $O(1+L/g)$ of its intervals meet $[L,2L)$, by separation and $\kappa w\le g$. Each costs $O(w/L)$ in probability. Hence
$$
 \mathbb{P}(E_I\cap E_J)\ll d^2(1+g/L).
$$
For each $I$ at most $2^{n_L}$ choices of $J$ have largest differing band $L$, since the membership bits on all larger bands are fixed. Summing the constant part of the last estimate over all pairs, the remaining part by largest differing band, and the diagonal separately gives
$$
\frac{\mathbb{E} X^2}{(\mathbb{E} X)^2}
 \ll 1+\frac1{2^md}+\frac{g}{U2^m}\sum_L\frac U L\,2^{n_L}.\tag{8}
$$
By (6), $2^md\ge1$ and $g/(U2^m)\le w/U\le1$. For $x\le0.15\ell$ the sum is at most
$$
 2\sum_L\exp\big(-(1-1.32 b)y_L\big)\ll1
$$
since $1.32 b<1$. Otherwise it is $O(\ell\exp(0.04b x))\ll\exp(0.1x)$. Cauchy–Schwarz gives $\mathbb{P}(X>0)\gg e^{-0.1x}$ uniformly, and $\gg1$ in the first case.

We now average over the labels, using their probability at least $1/2$, before conditioning the draws to be distinct. At this point deleting all realizations with a repeated prime costs $O(m^2e^{-B})=o(e^{-0.1x})$ by (3). The resulting lower bounds therefore hold also under the conditional law of the actual selected primes given $N=m$. Multiplying by the probability for (6) and that of exactly one selected $q$ proves the lemma. The success event itself is existence of a product of distinct selected primes; the auxiliary order of the draws plays no role in its definition.

$\square$

## 4. Independent scales

*Proof of Theorem 1.* Write $x_k,\ell_k,d_k,B_k$ for the corresponding quantities at scale $k$. Divergence of (1) implies
$$
\sum_k e^{-x_k}=\infty ,\tag{9}
$$
since truncating the nonnegative terms $d_k e^{b\ell_k}$ at one preserves divergence. If $\ell_k$ stays bounded above on an infinite subsequence, use only the large primes from Lemma 4 on a further subsequence with pairwise disjoint logarithmic ranges $[t,8t]$. The success probabilities are bounded below, so this suffices. Hence assume $\ell_k\to\infty$.

When $w_{j_0}\ge1$, $g<2t$ gives $d\ge e^{-\ell}/2$, hence (3). When $w_{j_0}<1$, we have $\ell=k b$. Scales violating (3) in this case contribute at most $\sum_k 2^{-\beta_0 k}$ to (9), so discard them. If $x_k\le\sqrt{\ell_k}$ infinitely often, again choose disjoint ranges $[B_k,8t]$ from this subsequence, possible since $B_k\to\infty$. The constant probability bound in Lemma 4 suffices.

We are left with $x_k>\sqrt{\ell_k}$, so $x_k\to\infty$. In the coordinate $\log(\log p)/b$ every prime used at scale $k$ lies in the deterministic interval
$$
 J_k=[k-\ell_k/b,\ k+3].
$$
Process the retained scales in order of increasing $\lfloor x_k\rfloor$, breaking ties by increasing $k$. This defines an enumeration since each class is finite. Keep an interval if it is disjoint from all previously kept intervals. Charge each rejected $k$ to an earlier kept $i$ whose interval it meets, and each kept $i$ to itself. For every integer $r\ge\lfloor x_i\rfloor$, all $k$ charged to $i$ with $\lfloor x_k\rfloor=r$ satisfy
$$
 |k-i|\le3+(r+1)^2/b,
$$
because $\ell_k<x_k^2$ and $\ell_i<x_i^2$. The total mass charged to $i$ is therefore
$$
 \ll\sum_{r\ge\lfloor x_i\rfloor}(1+r)^2e^{-r}
 \ll(1+x_i)^2e^{-x_i}\ll e^{-x_i/2}.
$$
By (9), the lower bounds $e^{-x_i/2}$ on the kept scales have divergent sum. The choice of scales uses no random selections and the prime ranges are disjoint. The finite Chinese remainder argument now proves the theorem.

$\square$

*Proof of Corollary 2.* Summation gives $a_j\asymp j^{1+\sigma}(\log(2j))^\tau$ since $\sigma>-1$. In particular $g_j/a_j\to0$ and indices with $a_i\le a_j\le2a_i$ have bounded ratio $j/i$, proving (i)–(iii). At the representative $j=j_0$ of a scale we have $a_j\asymp t$. Consequently,
$$
 \ell=(1+\sigma-\max(0,-\alpha_0))\log j+O(\log\log j),
 \qquad -\log d=(\sigma+\alpha_0)\log j+O(\log\log j).
$$
For $\sigma\le\sigma_0$ the coefficients are $1+\sigma$ and $b(1+\sigma)$, respectively. For $\sigma>\sigma_0$ they are $1+\sigma_0$ and $\sigma_0=b(1+\sigma_0)$. In either case $\ell\asymp\log j$ and $x=O(\log\log j)=o(\sqrt\ell)$. Apply the constant probability case of Lemma 4 on a disjoint subsequence of prime ranges. This does not use (1).

$\square$

**Corollary 5.** For every $a>0$ let $v=b\min(1,a/\beta_0)$. The integers $n>1$ with
$$
 0<\{(\log n)^a\}\le(\log n)^{-v}
$$
form a Behrend sequence, where braces denote fractional part.

*Proof.* Take $a_j=j^{1/a}$ and $w_j=c a_j^{1-a-v}$ for a sufficiently small positive constant $c$. For $a_j<y\le a_j+w_j$, the mean value theorem gives $0<y^a-j\le y^{-v}$ for all large $j$. Hence these blocks are contained in the specified set. Their gaps have order $j^{1/a-1}$, and $(a+v-1)/a$ is exactly $\alpha_0$ for $\sigma=1/a-1$ in Corollary 2.

$\square$

This includes the equality in [5, (2.17)–(2.18)]; the conclusion concerns existence of a divisor, not a discrepancy estimate. A recent criterion of Howe, Huffman, Kohlmeyer and Kruer [3] for general sequences tests nested divisor-closed families. Here the sufficient condition involves only the original block widths and their locations.

## AI Usage

OpenAI Dot developed and checked the argument and drafted the note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. P. Erdős, [Some unconventional problems in number theory](https://www.numdam.org/item/AST_1979__61__73_0/), Astérisque **61** (1979), 73–82.
2. R. R. Hall and G. Tenenbaum, [On Behrend sequences](https://tenenb.perso.math.cnrs.fr/PPP/Behrend.pdf), Math. Proc. Cambridge Philos. Soc. **112** (1992), 467–482.
3. W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, [A divisor-closed criterion for Behrend sequences](https://hexagonmath.org/pdf/2611.00747v1), Hexagon 2611.00747v1 (November 2026), Theorem 1.1.
4. G. Tenenbaum, [On block Behrend sequences](https://tenenb.perso.math.cnrs.fr/PPP/BlockBehrend.pdf), Math. Proc. Cambridge Philos. Soc. **120** (1996), 355–367. See Theorem 1, the conjecture that follows, and Corollaries 1–2.
5. G. Tenenbaum, [Uniform distribution on divisors and Behrend sequences](https://tenenb.perso.math.cnrs.fr/PPP/Udd+Behrend.pdf), Enseign. Math. **42** (1996), 153–197.
6. G. Tenenbaum, [Some of Erdős' unconventional problems in number theory, thirty-four years later](https://arxiv.org/abs/1908.00488), arXiv:1908.00488 (2019), pp. 15–17.
