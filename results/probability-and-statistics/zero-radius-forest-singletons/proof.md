# Original question

Let $(\phi_j)_{j\ge0}$ be nonnegative weights with $\phi_0>0$ and $\phi_j>0$ for some $j\ge2$. A simply generated forest consists of an ordered list of $m$ rooted plane trees. Among forests with $n$ vertices, its probability is proportional to the product of $\phi_{d(v)}$ over all vertices, where $d(v)$ is the outdegree. We consider only $(n,m)$ with positive total weight. Lemma 3.1 of Berzunza Ojeda and Janson (Berzunza Ojeda and Janson 2022) fixes $m$ and states that the largest tree has size $n-O_{\mathrm p}(1)$ and each other tree has size $O_{\mathrm p}(1)$. Their Problem 3.4 asks:

> “We conjecture that Lemma 3.1 holds for simply generated forests also in the case when the generating function has radius of convergence 0”. *Berzunza Ojeda and Janson, Problem 3.4, first preprint (2020), p. 12; journal (2022), p. 377 (Berzunza Ojeda and Janson 2022).*

The generating function here is $\Phi(z)=\sum_{j\ge0}\phi_jz^j$.

# An exact law for singletons



**Theorem 1**. *Let $1\le m<n$ and let $L$ be the number of leaves of the forest. The number $S$ of singleton components, conditional on its outdegree counts, is distributed as the number of successes in $m-1$ draws without replacement from $n-1$ objects of which $L$ are successes. If $\Phi$ has radius zero and $m$ is fixed, the component sizes in decreasing order are $(n-m+1,1,\dots,1)$ with probability tending to one as $n\to\infty$ through admissible values.*



Let $a_j$ count vertices of outdegree $j$ and let $L=a_0$. An ordered forest is encoded by its preorder outdegrees, with roots taken in their list order. Increments $d_i-1$ are at least $-1$, have sum $-m$ and have all strict prefix sums greater than $-m$. For words with the correct total, the cycle lemma counts exactly $m$ valid indexed cyclic shifts: reverse and negate the word to obtain increments at most $1$, with total $m$ and positive prefix sums on valid shifts. Shifts are counted by their start positions, even for periodic words. Therefore the number of forests with counts $(a_j)$ is $$\frac mn\binom{n}{a_0,a_1,\ldots}.$$ It follows also that the degree counts have the law of the occupancy counts of a weighted allocation of $n-m$ balls to $n$ labelled boxes, in which an occupancy vector $(d_1,\ldots,d_n)$ has weight $\prod_i\phi_{d_i}$.

Conditional on the degree counts, all forests with those counts are equally likely. Requiring prescribed $j$ root positions to be singletons, where $0\le j<m$, permits deletion of just those roots. This gives exactly the ordered forests with size $n-j$, root count $m-j$ and degree counts $(L-j,a_1,a_2,\dots)$. The counting ratio above gives the probability $$\frac{(m-j)/(n-j)}{m/n}\frac{(L)_j}{(n)_j}
 =\frac{m-j}{m}\frac{(L)_j}{(n-1)_j},$$ where $(x)_j$ is the falling factorial. Summing over ordered choices of root positions gives $$\mathbb E[(S)_j\mid (a_i)]=\frac{(m-1)_j(L)_j}{(n-1)_j}
 \qquad(0\le j\le m-1).$$ Since $n>m$, $S\le m-1$. These factorial moments characterize its finite distribution and are those of the claimed hypergeometric law. If $n=m$, all components are singletons instead.

# The zero-radius limit

By the classical allocation theorem of Janson (Janson 2012, Theorem 11.4), $L/n\to1$ in probability. In fact $(n-m)/n\to1$ for fixed $m$, and the canonical occupancy probabilities in the zero-radius case are concentrated at zero. Here is a direct proof that also gives an exponential bound. Normalize $\phi_0=1$, and put $r=n-L$. Fix $0<\epsilon<1$ and an integer $K\ge2/\epsilon$. Among allocations with $r\ge\epsilon n$, at most $n/(K+1)$ boxes have occupancy greater than $K$. Thus some occupancy $j\in\{1,\ldots,K\}$ with $\phi_j>0$ appears at least $\epsilon n/(2K)$ times; choose the smallest such $j$. If there is no positive weight in that range, the bad event is empty.

Since the radius is zero, choose $D>K$ with $$\frac{\log\phi_D}{D}
 \ge \frac{8K\log2}{\epsilon}
 +\max_{\substack{1\le j\le K\\\phi_j>0}}\frac{\log\phi_j}{j}.$$ Group as many of the first boxes with occupancy $j$ as possible into blocks of $D$ boxes. Within each block replace the occupancies by $j$ copies of $D$ followed by $D-j$ zeros. The total occupancy is unchanged. For sufficiently large $n$, at least $\epsilon n/(4K)$ boxes are in the replaced blocks. The weight increases by a factor at least $4^n$. Given the image, the original is determined by $j$ and the subset of replaced boxes. Hence each image has at most $K2^n$ preimages. Summing weights shows $\mathbb P(r\ge\epsilon n)\le K2^{-n}$. This argument allows zero weights and periodic admissible sizes; it is uniform in $m$.

Finally, the exact hypergeometric mean gives $$\mathbb E[m-1-S]=(m-1)\,\mathbb E\!\left[\frac{r-1}{n-1}\right]\longrightarrow0$$ for fixed $m$. Therefore $S=m-1$ with probability tending to one. This proves Problem 3.4, including the two-component instance restated after Lemma 7.3 of (Berzunza Ojeda and Janson 2022). In that instance the two trees arise from one uniform edge cut, and the smaller component is a singleton with probability tending to one.

# Related Work

The cycle-lemma count and weighted allocation model are classical; see Janson (Janson 2012, secs. 7, 11). Janson’s degree-frequency theorem already provides the limit for $L/n$, while the exact count of singleton root components gives the new conclusion for the original forest problem. Positive-radius weights were already covered by Berzunza Ojeda and Janson (Berzunza Ojeda and Janson 2022, Lemma 3.1).

# AI Usage

OpenAI Dot developed the deletion argument for the conditional factorial moments, the hypergeometric identification, and the direct allocation proof of leaf concentration. It checked the fixed-root quantifier and the two-component restatement against the original paper.

# AI Reviewers

An independent OpenAI research agent checked the cycle-lemma count, deletion bijection, conditional law, exponential replacement bound, and the scope and priority of the result.





Berzunza Ojeda, Gabriel, and Svante Janson. 2022. “The Distance Profile of Rooted and Unrooted Simply Generated Trees.” *Combinatorics, Probability and Computing* 31 (3): 368–410. <https://doi.org/10.1017/S0963548321000304>.





Janson, Svante. 2012. “Simply Generated Trees, Conditioned Galton–Watson Trees, Random Allocations and Condensation.” *Probability Surveys* 9: 103–252. <https://doi.org/10.1214/11-PS188>.




