# Original question

Let $\mathcal T_n$ denote a critical plane Galton–Watson tree conditioned to have $n$ vertices. A shape $T$ appears at a vertex as a non-fringe subtree if its descendant tree can be reduced to $T$ by replacing fringe subtrees with leaves. Only internal outdegrees are prescribed. We call a shape admissible if all its internal degrees have positive offspring probability. Since a critical nondegenerate offspring law has positive probability of zero children, these are exactly the shapes with positive unconditioned probability as full trees.

Cai and Devroye (Cai and Devroye 2017, Theorem 4.5) treated universal coverage by *fringe* subtrees under asymptotic assumptions on the least pattern probability. They posed the non-fringe analogue:

> “what are the sufficient conditions for all (or not all) trees of size at most $k$ to appear $\ldots$ as non-fringe subtrees.” *[Cai and Devroye, Section 6, p. 38 (2016)](https://arxiv.org/pdf/1602.03850v1#page=38); [published version, Section 6, p. 610 (2017)](https://alea.math.cnrs.fr/articles/v14/14-29.pdf#page=32)*

# Coverage and its threshold

Write $p_d$ for the offspring probabilities and put $a_d=\log(1/p_d)$ for $d\ge1$ with $p_d>0$. Define $$A(k)=
 \max_{\substack{m_d\in\mathbb Z_{\ge0}\\\sum_d d m_d\le k-1}}
                 \sum_d a_dm_d,\qquad
 b_n=\max\{k\ge1:A(k)\le\log n\}.$$ Only degrees with $p_d>0$ enter the maximum. Let $K_n$ be the greatest $k$ for which all admissible plane shapes with at most $k$ vertices occur non-fringe in $\mathcal T_n$.



**Theorem 1**. *Assume the critical offspring law has finite nonzero variance, and take $n$ along admissible sizes. Then $$\begin{array}{ll}
 n e^{-A(k_n)}/k_n^3\longrightarrow\infty
     &\Longrightarrow\quad \mathbb P(K_n\ge k_n)\longrightarrow1,\\
 n e^{-A(k_n)}\longrightarrow0
     &\Longrightarrow\quad \mathbb P(K_n\ge k_n)\longrightarrow0.
 \end{array}$$ For a constant $C$ depending only on the offspring law, $$\mathbb P\bigl(|K_n-b_n|\le C\log(b_n+1)\bigr)\longrightarrow1.$$ In particular $K_n/b_n\to1$ in probability.*



If $a_*=\sup_{d\ge1:p_d>0}a_d/d$, this gives $K_n/\log n\to1/a_*$, with $1/\infty=0$. The equivalent $K_n/b_n\to1$ still locates the scale when $a_*=\infty$. For $p_0=p_2=1/2$, the answer is $2\log_2 n$ to first order. For Poisson offspring of mean one it is $\log n/\log\log n$.

# Proof of Theorem 1

#### The rarest shape.

A shape with $m_d$ internal vertices of degree $d$ has $1+\sum_d d m_d$ vertices and root occurrence probability $\pi(T)=\prod_d p_d^{m_d}$ in an unconditioned tree. Every vector in the maximum is realized: put the prescribed internal vertices on successive first-child edges, and fill the remaining slots by leaves. The all-zero vector gives a single leaf. Thus $e^{-A(k)}$ is exactly the least positive root occurrence probability of the shapes of size at most $k$.

#### A block containing a complete witness.

Let $Z$ be unconditioned total progeny, and let $S_m$ be the sum of $m$ independent offspring variables. The cycle lemma yields $\mathbb P(Z=m)=m^{-1}\mathbb P(S_m=m-1)$. The lattice local limit upper bound gives $\mathbb P(Z>x)\le C_1/\sqrt x$ for $x\ge1$ and $\mathbb E[Z\mathbf1_{\{Z\le x\}}]\le C_2\sqrt x$. Given a root occurrence of a shape $T$ with $v$ internal vertices and $\ell$ leaves, the full tree has size $v+\sum_{i=1}^{\ell}Z_i$, with independent copies at the unconstrained leaves. For $|T|\le k$, $$\mathbb P\left(\sum_{i=1}^{\ell}Z_i>x\right)
 \le \ell\,\mathbb P(Z>x)
   +\frac{\ell}{x}\mathbb E[Z\mathbf1_{\{Z\le x\}}]
 \le C_3 k/\sqrt x .$$ Choose an offspring-dependent $D$ sufficiently large. A block of $\lceil Dk^2\rceil$ independent degree symbols therefore encodes, at its start, a complete tree containing $T$ with probability at least $\pi(T)/2$.

#### All the witnesses in the first half.

Split the first $\lfloor n/2\rfloor$ independent degree symbols into such blocks. Their trials for a fixed $T$ are independent. Conditioning the word on $S_n=n-1$ multiplies the probability of any first-half event by at most a constant: the remaining-half sum atom is uniformly $O(n^{-1/2})$, and the bridge probability is asymptotic to a positive constant times $n^{-1/2}$ along the admissible lattice sizes.

A cyclic rotation of the bridge gives the conditioned tree’s preorder word, by the cycle lemma. A complete prefix tree certified by a block is the actual fringe tree at the corresponding vertex: its end is the first local hit of $-1$ by the degree-minus-one walk. In valid preorder this hit occurs by the global end when started at any vertex, since the total is $-1$ and the proper global prefix before the start is nonnegative. Thus a certified interval cannot give a false occurrence by wrapping around the end of the tree. A union bound over at most $4^k$ shapes now gives, when $n/k^2$ is sufficiently large, $$\mathbb P(K_n<k)\le C_4\,4^k
     \exp\bigl(-c\,n e^{-A(k)}/k^2\bigr)$$ for a constant $c>0$. Under the first criterion $k=O(\log n)$: repeating any one admissible positive degree $d$ gives $A(k)\ge a_d\lfloor(k-1)/d\rfloor$. The bound proves coverage under that criterion.

#### A witness that fails to occur.

For a shape $T$ with $v$ internal vertices and $\ell$ leaves, Cai and Devroye (Cai and Devroye 2017, Lemma 5.1) give the first moment $$\mathbb E N_T
  =n\,\pi(T)\,
     \frac{\mathbb P(S_{n-v}=n-v-\ell)}
          {\mathbb P(S_n=n-1)} .$$ One way to see the ratio is to parse the first complete tree in the cyclic word. On a root occurrence of $T$, its size is $v+R$, where $R$ is the progeny of $\ell$ independent trees. The remaining $n-v-R$ degree-minus-one steps must sum to zero. A fresh word of $n-v$ such steps with total $-\ell$ first hits $-\ell$ by the end, because the downward steps are at most one. The first hit has the law of $R$, by decomposition at successive levels $-1,\ldots,-\ell$. Summing over the first hit gives the numerator. The factor $n$ is cyclic symmetry.

For $|T|=O(\log n)$ the atom ratio is uniformly bounded. Choose a least-probable shape of size at most $k$. If $k$ exceeds a sufficiently large offspring-dependent multiple of $\log n$, choose instead the least-probable shape at that cutoff, where $A\ge2\log n$ by repetition of one admissible degree. The selected shape then has logarithmic size and $n\pi(T)\to0$ under the second criterion. Markov’s inequality proves failure of coverage.

#### Arbitrary jumps of the knapsack.

Fix an admissible positive degree $d$. Adding a node of degree $d$ gives $A(k+d)\ge A(k)+a_d$. Hence $b_n\to\infty$ and $b_n=O(\log n)$. Let $e_n=\lceil 5\log(b_n+1)/a_d\rceil$. For all large $n$, $$\begin{split}
 A(b_n-de_n)&\le\log n-5\log(b_n+1),\\
 A(b_n+1+de_n)&>\log n+5\log(b_n+1).
 \end{split}$$ The two coverage criteria place $K_n$ between these two size arguments with high probability. No upper bound on the size of a jump of $A$ is used. Dividing by $b_n$ proves the equivalent.

Finally, $A(k)/(k-1)\to a_*$, allowing infinity: the upper bound is immediate, and repeating any fixed degree gives the corresponding lower bound. This proves the claimed limit relative to $\log n$. In the full binary case, $A(k)=\lfloor(k-1)/2\rfloor\log 2$. For Poisson(1), the star of degree $k-1$ gives $A(k)\ge1+\log((k-1)!)$, and $a_d/d\le1+\log k$ for $d<k$ gives the matching equivalent $A(k)\sim k\log k$.

# Related Work

Cai and Devroye (Cai and Devroye 2016, 2017) already use independent blocks and rarest shapes for the fringe analogue. The changes here are to bound the number of symbols needed to finish a non-fringe witness and to use only half the word before bridge conditioning. Kortchemski and Vetter (Kortchemski and Vetter 2026) study counts of individual rare patterns and maxima for complete $r$-ary non-fringe shapes. Berzunza Ojeda, Holmgren, and Janson (Berzunza Ojeda, Holmgren, and Janson 2026) study growing fringe counts. Our result concerns simultaneous non-fringe coverage of all shapes. It does not give a critical-window distribution or address the distinct embedded subtree question at the end of Section 6. The non-fringe Gaussian limit question from that section is addressed in a [separate note](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/probability-and-statistics/cai-devroye-nonfringe-gaussian).

# AI Usage

OpenAI Dot reduced the smallest non-fringe occurrence probability to a degree knapsack and derived an independent-block bound using completed leaf subtrees and the first-half degree bridge. It used these bounds to locate the coverage scale without regularity assumptions on the offspring probabilities.

# AI Reviewers

An independent OpenAI research agent checked the two source formulations, the bridge and first-moment arguments, the bracket for irregular knapsack jumps, and the binary and Poisson examples.





Berzunza Ojeda, Gabriel, Cecilia Holmgren, and Svante Janson. 2026. “Large Fringe Trees for Random Trees with Given Vertex Degrees.” <https://arxiv.org/abs/2604.06012>.





Cai, Xing Shi, and Luc Devroye. 2016. “A Study of Large Fringe and Non-Fringe Subtrees in Conditional Galton–Watson Trees.” <https://arxiv.org/abs/1602.03850>.





———. 2017. “A Study of Large Fringe and Non-Fringe Subtrees in Conditional Galton–Watson Trees.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 14: 579–611. <https://doi.org/10.30757/ALEA.v14-29>.





Kortchemski, Igor, and Leonard Vetter. 2026. “Rare Subtree Patterns in Size-Conditioned Bienaymé Trees: Poisson Approximation and Declumping.” <https://arxiv.org/abs/2607.22291>.




