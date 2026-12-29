An abelian square is a nonempty word whose two halves have the same letter counts. For a Sturmian word of irrational slope $\alpha$, let $\mathcal F_N$ be its set of distinct length-$N$ factors. If $\operatorname{AS}(w)$ counts the distinct abelian-square factors of $w$ of all lengths, define the factor average $$M_N(\alpha)=\frac{1}{N+1}\sum_{w\in\mathcal F_N}\operatorname{AS}(w).$$ Each distinct factor is weighted equally; this is not an average weighted by occurrence frequency.



**Theorem 1**. *For every irrational $\alpha\in(0,1)$, the factor average is quadratic in the length (for lengths $N\ge2$). More precisely, $$\frac1{24}\ \le\ \liminf_{N\to\infty}\frac{M_N(\alpha)}{N^2}
 \ \le\ \limsup_{N\to\infty}\frac{M_N(\alpha)}{N^2}
 \ \le\ \frac18.$$ For every slope with unbounded partial quotients, the liminf equals $1/24$.*



The averaged part of Fici and Mignosi’s 2015 question (Fici and Mignosi 2015, 11) was left open again by Fici, Mignosi and Shallit (2017, p. 17 of arXiv v3), who classified the distinct minimum-over-factors condition. He (2026, Theorem 1) answered the averaged question for all irrational slopes and proved the two inequalities above. We reproduce those inequalities for completeness and give the sharp liminf refinement. Fici’s 2014 question (Fici 2014) concerned the minimum, not the average.

#### Counting extensions by endpoints.

Use the lower mechanical word with intercept $x\in[0,1)$, whose $j$-th symbol is $\lfloor x+(j+1)\alpha\rfloor-\lfloor x+j\alpha\rfloor$ for $j\ge0$. For any length $L$, the $L+1$ circle intervals cut by $-i\alpha\bmod1$, $0\le i\le L$, give the factors bijectively: the counts of ones in successive prefixes are $\lfloor x+i\alpha\rfloor$, and at every interior cut at least one of these counts increases. Density of the irrational rotation gives the same language at every intercept. Upper mechanical words use the opposite endpoint convention and give the same language; see (Fici, Mignosi, and Shallit 2017, sec. 5).

Take $\beta\in\mathcal F_L$ and $N\ge L$, and let $I_\beta$ be its circle interval, beginning at the cut $-i\alpha$. For every $0\le j\le N-L$, the condition that $\beta$ occur at offset $j$ is $x\in I_\beta-j\alpha$. The interval begins at the length-$N$ cut $-(i+j)\alpha$ and contains the elementary length-$N$ interval immediately to the right of that cut. The terminal endpoint is also a length-$N$ cut. This produces $N-L+1$ distinct intervals and hence as many distinct length-$N$ factors containing $\beta$. Overlap of translated occurrence intervals does not affect the argument. This is also the endpoint construction in He (2026, Proposition 2).

#### Summation.

Write $A_{2m}=\#\{\beta\in\mathcal F_{2m}:\beta\text{ is an abelian square}\}$ and put $\delta=\{m\alpha\}$. The two halves have equal numbers of ones exactly when $\lfloor x+2\delta\rfloor=2\lfloor x+\delta\rfloor$. The resulting phase interval is $[0,1-2\delta)$ if $\delta<1/2$, and $[2-2\delta,1)$ if $\delta>1/2$; see also (Fici, Mignosi, and Shallit 2017, Corollary 17). Its length is $f(\delta)=|1-2\delta|$. Qualitative equidistribution of the cut points gives discrepancy tending to zero uniformly over intervals, by approximation on a finite mesh. Therefore $$A_{2m}=(2m+1)\bigl(f(\{m\alpha\})+o(1)\bigr).$$ The Cesàro mean of $f(\{m\alpha\})$ is $1/2$. For either continuous weight used below, the weighted Riemann sum has the same limit as replacing those observations by $1/2$: this first follows for interval indicators by subtracting initial-segment sums, then by uniform step-function approximation. Hence $$\begin{aligned}\sum_{m\le N/2} A_{2m}&\sim N^2\int_0^{1/2} x\,dx=\frac{N^2}{8},\\
 \sum_{m\le N/2}\frac{N-2m+1}{N+1}A_{2m}
 &\sim N^2\int_0^{1/2} x(1-2x)\,dx=\frac{N^2}{24}.\end{aligned}$$ The unweighted sum bounds $M_N$ above. The weighted sum bounds it below by counting incidences with the extension result, recovering He’s bounds (2026, Theorem 1 and Proposition 3). The positive lower liminf gives a quadratic lower bound for sufficiently large $N$. For the remaining $N\ge2$, the slope admits a length-two square ($00$ or $11$), which occurs in a length-$N$ factor, so a positive slope-dependent lower coefficient works for every $N\ge2$. Necessarily $M_1=0$.

#### Sharpness for unbounded partial quotients.

Choose consecutive convergent denominators $q,q'$ with $q'/q\to\infty$, and set $N=\lfloor\sqrt{qq'}\rfloor$. For the convergent $p/q$ we have $N|\alpha-p/q|=o(1/q)$ and $q=o(N)$. Hence the cuts with indices at most $N$ occur in $q$ disjoint small arcs around the rational residues. Within each cluster the indices share a residue modulo $q$, and the cuts are monotone in the local oriented arc. For each $L\le N$, all but at most $q$ of the length-$L$ intervals are within a cluster, with endpoints having indices differing by $q$. Translation by $-j\alpha$, $0\le j\le N-L$, preserves these adjacent index differences and makes each such interval exactly one elementary length-$N$ interval. A factor from a within-cluster interval therefore occurs in exactly $N-L+1$ different length-$N$ factors. The at most $q$ exceptions per length add at most $Nq$ to the factor average above the weighted lower sum. Since $Nq=o(N^2)$, along this subsequence $M_N(\alpha)/N^2\to1/24$, proving the sharp liminf.

# Related Work

He’s preprint, publicly registered on 10 December 2026, predates the original posting of this note on 22 December 2026. Theorem 1 and Propositions 2–3 of that preprint already establish the exact averaged conclusion posed by Fici and Mignosi and by Fici, Mignosi and Shallit, using the same left-endpoint incidence bound and fixed-slope equidistribution. Its final paragraph explicitly leaves optimality of the constants undecided. The additional conclusion here is the exact liminf $1/24$ for every slope with unbounded partial quotients, proved using clusters of cuts at convergent denominators. The earlier averaged conclusion and the two universal inequalities are therefore credited to He.

# AI Usage

OpenAI models developed the argument in the original note, including the convergent-cluster proof of sharpness. A later literature check identified He’s earlier endpoint-incidence proof of the universal inequalities. No finite computation is used.

# AI Reviewers

An independent OpenAI reviewer checked the source formulations, rotation intervals, incidence argument, constants and clustered-limit sharpness.





Fici, Gabriele. 2014. “On the Maximum Number of Abelian Squares in a Word.” In *Algorithmics of Strings (Dagstuhl Seminar 14111)*, 4:35–36. Dagstuhl Reports 3.





Fici, Gabriele, and Filippo Mignosi. 2015. “Words with the Maximum Number of Abelian Squares.” In *Combinatorics on Words (WORDS 2015)*, 9304:122–34. Lecture Notes in Computer Science. Springer.





Fici, Gabriele, Filippo Mignosi, and Jeffrey Shallit. 2017. “Abelian-Square-Rich Words.” *Theoretical Computer Science* 684: 29–42. <https://doi.org/10.1016/j.tcs.2017.02.012>.

He, Zixuan. 2026. [Quadratic average abelian-square richness at every Sturmian slope](https://worldresearchstate.com/research/papers/WRS-P005946/v/1/). WRS-P005946-v1, 10 December. [doi:10.5281/zenodo.25035197](https://doi.org/10.5281/zenodo.25035197).
