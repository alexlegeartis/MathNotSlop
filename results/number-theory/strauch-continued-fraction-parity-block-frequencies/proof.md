# The spectrum of continued-fraction denominator parity block frequencies (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

For continued fractions with partial quotients bounded by any integer at least two, we characterize all attainable limiting block frequencies of denominator parities by a finite circulation polytope. Every compatible family of such frequency vectors is realized using only partial quotients 1 and 2. We give an explicit sharp interval for each block frequency and exhibit bounded partial quotients for which the frequencies fail to converge.

## Original question
Write $\theta=[0;a_1,a_2,\ldots]$ for an irrational in $(0,1)$, and let $q_n$ denote the denominator of its $n$th convergent, with $q_{-1}=0$, $q_0=1$. Strauch [Strauch 2013, p. 150, §1.16](https://doi.org/10.2478/tmmp-2013-0029) asks about $x_n=q_n\bmod 2$, specifically

> the frequency of each possible block [...] for a special class of $\theta$ (e.g., with bounded $a_i$).
>
> [Strauch, §1.16, p. 150 (2013)](https://www.sav.sk/journals/uploads/0123133210Strauc.pdf#page=42)

The question is repeated in the 2018 electronic revision of Strauch and Porubský's sampler [Strauch and Porubský 2018, p. 2–324](https://www.mat.savba.sk/musav/O_Strauch-S_Porubsky_Distribution_of_Sequences_A_Sampler-20180118.pdf#page=448). No probability law is prescribed for the suggested bounded class. We determine its attainable frequencies rather than a value common to all its members.

## Denominator parity sequences
The recurrence is $q_{n+1}=a_{n+1}q_n+q_{n-1}$. Modulo two the pair $(x_{n-1},x_n)$ evolves by the invertible map $(u,v)\mapsto(v,u+a_{n+1}v)$ on $\mathbb F_2^2$. Starting with $(0,1)$, it never becomes $(0,0)$. Thus the parity word starts at $x_0=1$ and has no adjacent zeros.

Conversely, any infinite binary word with these properties is realized using digits in $\{1,2\}$. If $x_n=0$, both its neighbors equal $1$; choose $a_{n+1}=2$. If $x_n=1$, choose $a_{n+1}=1$ when $x_{n+1}\ne x_{n-1}$, and $2$ otherwise. Induction verifies the recurrence, including the initial value $x_{-1}=0$. The chosen infinite sequence of positive digits defines an irrational by ordinary continued-fraction convergence. Any word avoiding $00$ can be given an initial $1$ if necessary, without changing its limiting frequencies. This proves the claimed coding for every integer bound $B\ge2$.

For $B=1$ there is exactly one digit sequence. Its parity word is the repetition of $110$; each length-$s$ frequency equals the number of occurrences among the three cyclic starting positions, divided by three.

## Simultaneous block frequencies
For an integer $s\ge2$, let $W_s$ be the set of binary words of length $s$ avoiding $00$. For any binary word $w$ of length $s$, its frequency is
$$
\lambda_w=\lim_{N\to\infty}\frac1N
       \#\{0\le i<N:x_i x_{i+1}\cdots x_{i+s-1}=w\},
$$
when the limit exists.

**Theorem.**
For every $B\ge2$ and $s\ge2$, the attainable simultaneous frequency vectors for continued fractions with all $a_i\le B$ are exactly those satisfying
$$
\begin{gathered}
\lambda_w\ge0,\quad \lambda_w=0\text{ if }w\notin W_s,\quad
\sum_{w\in W_s}\lambda_w=1,\\
\sum_{b:\,vb\in W_s}\lambda_{vb}
=\sum_{b:\,bv\in W_s}\lambda_{bv}\qquad(v\in W_{s-1}),
\end{gathered}
$$
where the sums range over $b\in\{0,1\}$. Every compatible family of such vectors at all lengths is realized by a single continued fraction with digits in $\{1,2\}$.


**Proof.**
Necessity follows because the counts of outgoing and incoming length-$s$ blocks at an $(s-1)$-block $v$ differ by at most one: they count starts of $v$ at $0,\ldots,N-1$ and $1,\ldots,N$, respectively.

For sufficiency, form the finite directed graph whose vertices are $W_{s-1}$ and whose edges are the words $w\in W_s$, directed from their length-$(s-1)$ prefix to their suffix. The graph is strongly connected: from any vertex append a $1$ and then the desired vertex word. The displayed conditions say that $\lambda$ is a normalized nonnegative circulation.

There is a strictly positive rational normalized circulation, obtained by adding a directed cycle through each edge and normalizing. Mix $\lambda$ with this circulation with weights decreasing to zero, then approximate by strictly positive rational circulations. Rational approximations exist because the balance and normalization equations form a rational affine space with a rational point; Gaussian elimination gives a rational basis of its direction space. For each approximant, clear denominators. The resulting connected directed multigraph is balanced and therefore has an Euler circuit (follow unused edges until closure and splice further circuits until all edges are used). Reading the appended bits around that circuit gives a cyclic binary word with no $00$ and exactly the approximant's cyclic length-$s$ frequencies. This produces cyclic words $U_j$ with lengths $L_j$ whose frequencies tend to $\lambda$.

We now pass from cyclic approximations to one infinite word. Concatenate a leading $1$, then $r_1$ copies of $U_1$, a connector $1$, $r_2$ copies of $U_2$, a connector $1$, and so on. Let $T_j$ be the length through stage $j$, including its connector. Choose the positive integers $r_j$ so large that
$$
T_j\ge(j+1)^2,\qquad T_j\ge(j+1)(L_{j+1}+1).
$$
All concatenations avoid $00$. For a fixed block $w$ of length $s$, the discrepancy between the count in each complete stage and its length multiplied by its cyclic frequency is at most $2s$ from boundaries and the connector. A final incomplete period costs at most an additional $L_j$ for a prefix ending in stage $j$. Consequently the normalized error from the target is bounded by the length-weighted mean of the cyclic frequency errors, plus
$$
\frac{2sj+L_j+O(s)}{N}.
$$
The mean tends to zero because any fixed number of initial stages has finite length and the later cyclic frequency errors tend to zero. The second term tends to zero since $N\ge T_{j-1}\ge j^2$ and $N\ge j(L_j+1)$. Counting starts crossing the endpoint makes a further difference of at most $s/N$. This gives the prescribed simultaneous limits, even when the target circulation has disconnected support.

For a compatible family at all lengths, the shorter vectors are obtained by both prefix and suffix marginalization from the longer ones. At stage $j$ choose a positive rational circulation within $1/j$ in total variation of the target length-$\max(2,j)$ vector. The shorter cyclic frequencies are its marginals and converge to the corresponding targets. The same concatenation argument applies to each fixed block. Finally the parity coding gives the required continued fraction.
∎

For $s=1$, the attainable vectors are $\lambda_0\in[0,1/2]$, $\lambda_1=1-\lambda_0$. Necessity follows from the absence of adjacent zeros. Sufficiency follows from the length-two circulation with $\lambda_{01}=\lambda_{10}=\lambda_0$ and $\lambda_{11}=1-2\lambda_0$.

## Sharp frequency intervals
Let $w=w_1\cdots w_s$ be any word avoiding $00$. Define $d(w)$ as the minimum of the following positive integers:

- each $d<s$ for which $w_i=w_{i+d}$ for $1\le i\le s-d$;
- $s$, provided $w_s$ and $w_1$ are not both zero;
- $s+1$, which is always included.


**Theorem.**
For every bound $B\ge2$, the largest attainable frequency of $w$ is $1/d(w)$. Its minimum is zero, except for the one-symbol word $1$, whose minimum is $1/2$. Every intermediate frequency is attainable. Words containing $00$ have frequency identically zero.


**Proof.**
Two consecutive occurrences separated by $d<s$ must satisfy the overlap equalities above. A separation $s$ requires the boundary bits not both zero. Thus every gap is at least $d(w)$, and the number of occurrences among $N$ starts is at most $1+(N-1)/d(w)$.

If $d(w)<s$, repeat the length-$d(w)$ prefix of $w$. The overlap equalities imply that $w$ is a prefix of this periodic word, and the periodic seam is admissible because the adjacent pair at positions $d(w),d(w)+1$ belongs to $w$. If $d(w)=s$, repeat $w$. If $d(w)=s+1$, repeat $w1$. Each construction has an occurrence at every period start, so the upper bound is attained. The parity coding realizes all of them.

For a word containing zero, the all-ones sequence avoids it. For an all-ones word of length at least two, the alternating sequence avoids it. The frequency of the symbol $1$ is at least $1/2$, with equality on the alternating sequence. The intervening frequencies follow from convexity of the circulation polytope and the preceding theorem, or from the length-one interval.
∎

For example, the maximum frequencies of $01$, $010$, $0110$ and $11$ are respectively $1/2$, $1/2$, $1/3$ and $1$. These follow from their least admissible return distances $2,2,3,1$.

Frequencies need not exist under a bound on the partial quotients. Alternate finite runs of the all-ones cyclic word and the alternating $10$ cyclic word, with connectors $1$ if needed. At stage $j$, take the new run longer than $j$ times the preceding total length. The proportions of zeros at successive endpoints tend along subsequences to $0$ and $1/2$. This gives, by the parity coding, an irrational with digits in $\{1,2\}$ for which the frequency of the symbol zero has no limit.

## Related work
Moeckel [Moeckel 1982](https://doi.org/10.1017/S0143385700009585) gives the almost-everywhere residue-class equidistribution of convergents; Strauch's notes identify the resulting equal frequencies of the three admissible length-two blocks and credit Nolte [Nolte 1990](https://doi.org/10.1016/0019-3577(90)90025-I) for the metric investigation of lengths three and four. The latter paper's full text was not available for comparison; its stated scope is recorded in Strauch's survey and the 2018 sampler revision. Fisher and Schmidt [Fisher and Schmidt 2014](https://doi.org/10.1017/etds.2013.23) establish related almost-everywhere equidistribution through geodesic flows. Borda [Borda 2025, p. 3 of arXiv:2303.08504v2](https://arxiv.org/pdf/2303.08504v2#page=3) treats random irrationals with a distribution absolutely continuous with respect to Lebesgue measure, including matrix congruence statistics and stronger limit laws. These results concern metric frequencies, unlike the deterministic attainable set in the suggested bounded class.

The generic-point theory of systems with specification, developed by Sigmund [Sigmund 1974](https://doi.org/10.1090/S0002-9947-1974-0352411-X), provides a classical abstract counterpart to the circulation realization on a mixing shift of finite type. We use a direct finite-graph proof rather than claiming a new abstract ergodic realization theorem. The arithmetic contribution here is the exact lift of every admissible binary word using partial quotients only $1,2$, together with the sharp block-frequency intervals and the nonconvergence example. Other special classes of continued fractions, and the possible cluster sets when frequencies do not converge, are not classified here.

## References

- O. Strauch, *Unsolved problems*, Tatra Mt. Math. Publ. 56 (2013), 109–229. [10.2478/tmmp-2013-0029](https://doi.org/10.2478/tmmp-2013-0029).
- O. Strauch and Š. Porubský, *Distribution of Sequences: A Sampler*, Peter Lang, 2005; revised electronic edition, 18 January 2018, p. 2–324. [2018 revised electronic edition](https://www.mat.savba.sk/musav/O_Strauch-S_Porubsky_Distribution_of_Sequences_A_Sampler-20180118.pdf#page=448).
- R. Moeckel, *Geodesics on modular surfaces and continued fractions*, Ergodic Theory Dynam. Systems 2 (1982), 69–83. [10.1017/S0143385700009585](https://doi.org/10.1017/S0143385700009585).
- V. N. Nolte, *Some probabilistic results on the convergents of continued fractions*, Indag. Math. (N.S.) 1 (1990), 381–389. [10.1016/0019-3577(90)90025-I](https://doi.org/10.1016/0019-3577(90)90025-I).
- A. M. Fisher and T. A. Schmidt, *Distribution of approximants and geodesic flows*, Ergodic Theory Dynam. Systems 34 (2014), 1832–1848. [10.1017/etds.2013.23](https://doi.org/10.1017/etds.2013.23). [arXiv:1208.0131](https://arxiv.org/abs/1208.0131).
- B. Borda, *Equidistribution of continued fraction convergents in $\mathrm{SL}(2,\mathbb Z_m)$ with an application to local discrepancy*, J. Modern Dynamics 21 (2025), 327–359. [10.3934/jmd.2025005](https://doi.org/10.3934/jmd.2025005). [arXiv:2303.08504v2](https://arxiv.org/abs/2303.08504v2).
- K. Sigmund, *On dynamical systems with the specification property*, Trans. Amer. Math. Soc. 190 (1974), 285–299. [10.1090/S0002-9947-1974-0352411-X](https://doi.org/10.1090/S0002-9947-1974-0352411-X).

## AI Usage

OpenAI Dot developed the argument and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the mathematical argument, the exact 2013 question and its related literature.
