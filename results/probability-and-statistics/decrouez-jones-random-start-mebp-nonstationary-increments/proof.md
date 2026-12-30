# Random-start multifractal branching processes need not have stationary increments (2012)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Abstract

The randomized-start multifractal embedded branching process of Decrouez and Jones need not have stationary increments. We construct a four-child crossing tree with deterministic orientations and palindromic time weights. At the randomized origin, a fixed small time lag has an almost-sure displacement bound; with positive probability the same lag contains a higher-level crossing elsewhere, contradicting stationarity. In this explicit family stationary increments hold precisely when the four time weights are equal.

## The question

Decrouez and Jones [Decrouez–Jones](https://doi.org/10.1214/11-AAP834) construct multifractal embedded branching processes (MEBPs) by time-changing a continuous path whose successive crossings of dyadic spatial intervals form a two-type branching tree. Section 5.1 randomizes the time origin by first constructing a level-zero crossing containing the origin, selecting a distinguished line of descent (the spine), then embedding the crossing successively into larger ones. The section ends with the question:

> It remains an open problem to show that the process $\widetilde Y$ has stationary increments.

Decrouez and Jones (2012), §5.1, printed p. 2384; [electronic reprint, p. 29](https://arxiv.org/pdf/1211.6599v1#page=29).

We refute this assertion for their particular random-start law under Assumptions 2.1, 3.1 and 5.1. In particular, we keep the source's normalization of the distinguished unit crossing: as larger ancestors are constructed, that crossing is not subjected to a further overall random rescaling.

**Theorem.**
Give every upward crossing the ordered child orientations $(+,-,+,+)$, and every downward crossing the termwise negated signs. Give all crossings the same four positive relative time weights

$$
  (r_1,r_2,r_3,r_4)=(a,b,b,a),\qquad a+b=\tfrac12.
$$

Then the randomized-start process of [Decrouez–Jones, §5.1](https://doi.org/10.1214/11-AAP834) has stationary increments if and only if $a=b=\tfrac14$.
In particular, $a=\tfrac13$, $b=\tfrac16$ is a counterexample to the general assertion.

## The construction and its normalization

A crossing at level $n$ joins an ordinate to the first different point of the scale-$2^n$ spatial lattice. Its height (the magnitude of its endpoint displacement) is $2^n$. An upward crossing of height $H$, starting at $x$, has in our construction the successive child endpoints

$$
  x,\quad x+H/2,\quad x,\quad x+H/2,\quad x+H;
$$

for a downward crossing use their reflection about $x$. This is an allowed orientation word in [Decrouez–Jones, §2](https://doi.org/10.1214/11-AAP834): one excursion followed by the two direct half-height crossings. Every node has four children, so both mean offspring numbers are $4>2$, the logarithmic offspring moments are finite, and Assumption 2.1 holds. Choices conditional on the parent sign are deterministic, hence satisfy the required conditional independence.

The weighted two-type mean matrix of [Decrouez–Jones, §3](https://doi.org/10.1214/11-AAP834) for exponent $\theta$ becomes

$$
 M(\theta)=
 \begin{pmatrix}
 2a^\theta+b^\theta&b^\theta\\
 b^\theta&2a^\theta+b^\theta
 \end{pmatrix}.
$$

Its Perron eigenvalue is $\mu(\theta)=\sum_{j=1}^4r_j^\theta$.
Consequently $\mu(1)=1$ and

$$
 \mu'(1)=\sum_{j=1}^4r_j\log r_j<0.
$$

All weight moments are finite, and the sum of child weights is identically one, so the logarithmic moment conditions of Assumption 3.1 also hold. The normalized left and right eigenvectors at $\theta=1$ are $u=(1/2,1/2)$ and $v=(1,1)^{\mathsf T}$, respectively. The sum of descendant weight products at any finite depth below a vertex is identically one. Hence each limiting total weight $W_i$ of [Decrouez–Jones, Lemma 3.1](https://doi.org/10.1214/11-AAP834) equals one, including under the tilted law along the spine.

In the size-biased construction of [Decrouez–Jones, §5](https://doi.org/10.1214/11-AAP834), a parent of fixed sign is weighted by the sum $\sum_j v_{\alpha(j)}r_j=1$, where $\alpha(j)$ denotes its $j$-th child's sign. Thus its orientation word and weights remain unchanged, and the probability of choosing child $j$ on the spine is $r_j$. The type-transition matrix is $M(1)$, which is symmetric with uniform stationary distribution. All selected weights lie strictly between zero and one; their average logarithm is strictly negative, as required by Assumption 5.1.

Write $J_k$ for the chronological child index selected in the embedding from level $k-1$ into level $k$, for $k\ge1$. These indices are independent with $\mathbb P(J_k=j)=r_j$. Indeed, a finite forward chain with initial sign uniform and prescribed child indices has probability $\tfrac12\prod_k r_{j_k}$ for either initial sign. Each index determines whether the sign is preserved or reversed, so the final sign and all indices uniquely determine the initial sign. Sampling the final sign from the stationary distribution and reversing the transition law, including the conditional choice of child index, therefore gives precisely the same joint probabilities. This verifies independence for the upward construction, rather than merely the reversibility of the type chain. Child choices along the continuation below level zero have the same probabilities, independently of previous labels given the current type.

A crossing of duration $D$ is recursively divided into the four intervals of lengths $r_jD$; its child endpoints are as above. The polygonal interpolants converge uniformly: all refinements within a depth-$m$ child stay in the interval between its endpoints, of vertical length $2^{-m}H$. The time lengths tend to zero uniformly with depth. For an upward crossing the terminal ordinate is attained only at its terminal time, because any earlier time lies outside some member of the nested chain of fourth children and hence has ordinate strictly below the terminal ordinate. The reflected statement holds for a downward crossing. The result is a continuous path of genuine first passages.

The source begins with root scale one and the level-zero crossing containing time zero has duration $W_0=1$. The child selection probabilities below level zero are the relative time lengths, so the intersection of the nested selected intervals is uniform in this unit crossing: each finite cylinder is selected with mass equal to its length, and the cylinder lengths tend to zero. Recenter time and ordinate at that point. It is an interior point almost surely.

Let $I_N$ denote the level-$N$ crossing containing this unit crossing. In [Decrouez–Jones, §5.1](https://doi.org/10.1214/11-AAP834) each newly constructed sibling subcrossing is rescaled by its weight divided by the selected child's weight, while the distinguished child is the already constructed path. Therefore

$$
 D_N=|I_N|=\prod_{k=1}^N r_{J_k}^{-1}.
 \tag{1}
$$

A descendant specified by the chronological child word $w_1\cdots w_m$ has duration $D_N\prod_{\ell=1}^m r_{w_\ell}$ and height $2^{N-m}$. The distinguished unit descendant is the word $J_N\cdots J_1$.

The intervals $I_N$ exhaust the real line almost surely. Infinitely many $J_N$ differ from $1$, and infinitely many differ from $4$, by independence and positivity. At any embedding with $J_N\ne1$, the added length on the left is at least

$$
 (\min_j r_j)D_N\ge(\min_j r_j)(\max_j r_j)^{-N},
$$

which grows without bound along such embeddings. The right-hand extension has the same property when $J_N\ne4$. The paths agree on overlaps and their limit is continuous on the whole line. We follow the chronological left and right crossings described in [Decrouez–Jones, §5.1](https://doi.org/10.1214/11-AAP834); the displayed sums to the left of the origin must be read as backward traversals. The counterexample below uses only nonnegative times.

## A fixed-lag contradiction

Put $r_{\min}=\min(a,b)$, $r_{\max}=\max(a,b)$ and $c=r_{\min}/r_{\max}>0$. Adjacent level-zero crossings have duration ratio in $[c,c^{-1}]$. To see this, contain any adjacent pair in one sufficiently large $I_N$. They correspond to successive lexicographic words of length $N$ in the alphabet $\{1,2,3,4\}$. Such a pair has the form

$$
 w\,j\,4^\ell,\qquad w\,(j+1)\,1^\ell,
 \qquad 1\le j<4,\quad \ell\ge0,
$$

where $4^\ell$ and $1^\ell$ here denote repetitions of the respective symbols. By (1) their duration ratio is $r_{j+1}/r_j$: the common prefix cancels, and so do the trailing factors because $r_1=r_4=a$.

The immediate successor of the distinguished crossing thus has duration at least $c$. For any fixed $h\in(0,c)$, the interval $[0,h]$ meets at most the distinguished unit crossing and this successor. Each stays between its endpoint ordinates of distance one, and their ordinate intervals touch. Hence

$$
 |\widetilde Y(h)-\widetilde Y(0)|\le2
 \qquad\text{almost surely}.
 \tag{2}
$$

Take first $a=1/3$, $b=1/6$. On the event

$$
 J_1=J_2=\cdots=J_7=1,
$$

of probability $3^{-7}>0$, the level-seven crossing has duration $3^7$. The word consisting of five copies of child index $2$ determines a level-two crossing to the right of the distinguished unit crossing. It has height four and duration

$$
 h=3^7/6^5=9/32<1/2=c.
$$

Its starting time $S$ is finite and strictly positive, and

$$
 |\widetilde Y(S+h)-\widetilde Y(S)|=4.
$$

If increments were stationary,  (2) would hold for this same deterministic $h$ with $0$ replaced by each nonnegative rational time. Taking a countable intersection and using path continuity, the bound would then hold simultaneously at every real $s\ge0$, almost surely. This contradicts the displayed crossing on an event of positive probability. In particular the argument does not assume stationarity at a random time.

For any other nonuniform choice, choose $j<k$ with $r_j=r_{\max}$ and $r_k=r_{\min}$: take $(j,k)=(1,2)$ if $a>b$, and $(2,4)$ if $a<b$. Fix $N\ge3$ sufficiently large that

$$
 h_N=r_{\min}^{-2}(r_{\min}/r_{\max})^N<c.
$$

On $J_1=\cdots=J_N=j$, an event of probability $r_{\max}^N>0$, the word of $N-2$ copies of $k$ gives a level-two crossing strictly after the distinguished crossing. Its duration is $h_N$ and its displacement has magnitude four. The same countable-time argument contradicts (2). This proves nonstationarity whenever $a\ne b$.

## The uniform case

If $a=b=1/4$, the ancestor duration is the deterministic $D_N=4^N$. Conditional on its sign $\sigma$, all finite sequences of downward child indices, including the continuation below level zero, are uniform. The original centering time $U_N$ within this ancestor is thus uniform on $[0,D_N]$ conditional on $\sigma$.

Let $f_{\sigma,N}$ be the deterministic path on this interval starting at ordinate zero, and extend it constantly to the left and right. Its restriction recentered at $U_N$ coincides with $\widetilde Y$ on $I_N$. For arbitrary real $t_1,\ldots,t_m,s$ and bounded continuous $G:\mathbb R^m\to\mathbb R$, define

$$
 H_{\sigma,N}(u)=G\!\left(
  (f_{\sigma,N}(u+t_\ell)-f_{\sigma,N}(u))_{\ell=1}^m
 \right).
$$

Conditioning on $\sigma$, the expectations of $H_{\sigma,N}(U_N+s)$ and $H_{\sigma,N}(U_N)$ differ by at most

$$
 2\|G\|_\infty |s|/D_N,
$$

since their defining integrals differ only over the symmetric difference of two intervals of length $D_N$ shifted by $s$. The same bound holds after averaging over $\sigma$, and tends to zero as $N\to\infty$.

Every fixed finite collection of times lies eventually in $I_N$ almost surely. By bounded convergence the comparison passes to the limit and establishes equality of the shifted and unshifted finite-dimensional increment laws of $\widetilde Y$. This gives stationary increments in the uniform case and completes the theorem.

## Related Work

Decrouez, Jones and Amblard [Decrouez–Jones–Amblard](https://www.gretsi.fr/data/colloque/pdf/2009_001-0427_29016.pdf) introduced the earlier crossing-tree multifractal family, continuity conditions and simulation. The size-biased spine law is already part of Decrouez and Jones's construction [Decrouez–Jones, §5](https://doi.org/10.1214/11-AAP834), drawing on Lyons, Pemantle and Peres [Lyons–Pemantle–Peres](https://arxiv.org/abs/math/0404083) and Kyprianou and Rahimzadeh Sani [Kyprianou–Rahimzadeh Sani, §2](https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/Sani.pdf). Our argument neither introduces size-biased spines nor claims novelty of uniform time averaging. It uses the cancellation between adjacent crossing durations and the unchanged time scale at the distinguished crossing to contrast its bounded displacement with that of a faster higher-level crossing.

The later paper by Decrouez, Hambly and Jones [Decrouez–Hambly–Jones](https://doi.org/10.1016/j.spa.2014.11.007), especially §3 and Theorem 5.3, studies the multifractal time change and Hausdorff spectrum rather than stationarity of the randomized-start process. Decrouez and Amblard [Decrouez–Amblard](https://doi.org/10.1109/EUSIPCO.2015.7362535) consider crossing-tree partition functions for processes already assumed to possess self-similarity and stationary increments. Decrouez's 2009 thesis [Thesis](https://theses.hal.science/tel-00353827v1) also concerns the earlier branching construction; its full text was not available for comparison. In the later literature and public problem indexes examined through December 2026, we found no previous answer to the exact normalized random-start question. This is a bounded comparison, not an unrestricted priority claim. The theorem concerns the stated model family, not the existence of other stationary multifractal processes or the classification of general random weights.

## AI Usage
OpenAI Dot developed the argument and prepared the research note.

## AI Reviewers
A separate OpenAI Dot agent independently reviewed the original statement, the mathematical proof, and the related literature.

## References

1. G. Decrouez and O. D. Jones. A class of multifractal processes constructed using an embedded branching process. *Annals of Applied Probability*, 22(6):2357–2387, 2012. [doi:10.1214/11-AAP834](https://doi.org/10.1214/11-AAP834); [arXiv:1211.6599v1](https://arxiv.org/abs/1211.6599v1).
2. G. Decrouez, O. D. Jones and P.-O. Amblard. [Une nouvelle classe de signaux multifractals possédant une structure de branchement sous-jacente](https://www.gretsi.fr/data/colloque/pdf/2009_001-0427_29016.pdf). *Colloque GRETSI*, paper 141, 1–4, 2009.
3. R. Lyons, R. Pemantle and Y. Peres. Conceptual proofs of $L\log L$ criteria for mean behavior of branching processes. *Annals of Probability*, 23(3):1125–1138, 1995. [arXiv:math/0404083](https://arxiv.org/abs/math/0404083).
4. A. E. Kyprianou and A. Rahimzadeh Sani. [Martingale convergence and the functional equation in the multi-type branching random walk](https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kyprianou/Sani.pdf). *Bernoulli*, 7(4):593–604, 2001.
5. G. Decrouez, B. Hambly and O. D. Jones. The Hausdorff spectrum of a class of multifractal processes. *Stochastic Processes and their Applications*, 125(4):1541–1568, 2015. [doi:10.1016/j.spa.2014.11.007](https://doi.org/10.1016/j.spa.2014.11.007).
6. G. Decrouez and P.-O. Amblard. Crossing-tree partition functions. *23rd European Signal Processing Conference (EUSIPCO)*, 2015. [doi:10.1109/EUSIPCO.2015.7362535](https://doi.org/10.1109/EUSIPCO.2015.7362535).
7. G. Decrouez. [Generation of multifractal signals with underlying branching structure](https://theses.hal.science/tel-00353827v1). PhD thesis, University of Melbourne and Institut Polytechnique de Grenoble, 2009.
