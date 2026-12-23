# Original question

Alon, Moran and Yehudayoff (Alon, Moran, and Yehudayoff 2016, Theorem 11 and the preceding paragraph) attribute the problem of estimating $m(n,d)$ to Frankl (Frankl 1989). They determined its logarithmic order for each fixed $d$, but explicitly recorded a factor $d+1$ between their upper and lower leading coefficients. We close that factor. Neither the order-of-magnitude estimate nor the exact dimension-one enumeration is new.

# Result

A family $\mathcal F\subseteq 2^{[n]}$ *shatters* $D\subseteq[n]$ if $\{F\cap D:F\in\mathcal F\}=2^D$. Its VC dimension is the largest size of a shattered set. Write $B(n,d)=\sum_{j=0}^d\binom nj$; a *maximum* class of dimension $d$ has size $B(n,d)$, the Sauer bound. The ground-set labels are fixed when counting classes.



**Theorem 1**. *For integers $1\le d<n$ and $1\le h\le n-d$, $$h^{\binom{n-h}{d}}\leq m(n,d)\leq 2^n(4n)^{B(n,d)-1}.$$ Consequently, for each fixed $d\geq1$, $$\log n-\log\log n-O_d(1)
 \ \leq\ \frac{\log m(n,d)}{\binom nd}
 \ \leq\ \log n+O_d(1).$$ In particular $\log m(n,d)\sim n^d(\log n)/d!$.*





*Proof.* Fix $H\subseteq[n]$ of cardinality $h$ and put $S=[n]\setminus H$. For every map $\eta:\binom Sd\to H$, start with all subsets of size at most $d$, and replace every $D\in\binom Sd$ by $D\cup\{\eta(D)\}$. The replacements are distinct and the resulting family has size $B(n,d)$. Its sets of size $d+1$ recover $\eta$.

A $(d+1)$-set not among the replacements does not occur as a full trace, since no member has size greater than $d+1$. If $W=D\cup\{\eta(D)\}$ is a replacement, no member has trace $D$ on $W$: the only member containing $D$ is $W$ itself. Indeed $D$ was removed, and every other replacement contains a different $d$-subset of $S$. Thus the VC dimension is at most $d$. It is exactly $d$ because each $D\in\binom Sd$ is shattered: its proper subsets are still present and its full trace is realized by its replacement. This proves the lower bound.

For the upper bound we use the connectedness argument of (Alon, Moran, and Yehudayoff 2016). By Gärtner and Welzl (Gärtner and Welzl 1994, Theorem 28), any maximum class is connected in the Boolean cube, whose edges flip one coordinate. A spanning tree, with a chosen root and an ordering of its children at each vertex, encodes the class by the root subset, the ordered tree shape, and the coordinate flipped along each tree edge. There are $2^n$ root labels, at most $4^{B(n,d)-1}$ shapes by the depth-first up/down code, and at most $n^{B(n,d)-1}$ coordinate assignments. Decoding the tree reconstructs its vertex set, proving the upper bound.

For the asymptotics, set $h=\lfloor n/\log n\rfloor$. For large $n$ and fixed $d$, $$\frac{\binom{n-h}{d}}{\binom nd}
 =\prod_{j=0}^{d-1}\left(1-\frac{h}{n-j}\right)
 =1-O_d((\log n)^{-1}),\qquad
 \log h=\log n-\log\log n+o(1).$$ The lower bound follows after taking logarithms. For the upper bound use $B(n,d)/\binom nd=1+O_d(1/n)$ and $n/\binom nd=O_d(1)$. ◻



# Related work and scope

In (Alon, Moran, and Yehudayoff 2016, 2017), the prior lower construction uses a design of $(d+1)$-sets whose $d$-faces are disjoint between blocks; one $d$-face per block is omitted. In our construction, different added sets are allowed to share other $d$-faces. Only the omitted $d$-face, recognizable by its avoidance of $H$, must be private. This yields the matching leading coefficient without a design or divisibility restrictions. The exact count in dimension one is $2^n(n+1)^{n-2}$ by the tree correspondence in (Mészáros and Rónyai 2013, Corollary 2.1.1). We do not determine the sharp second-order term or count all classes of VC dimension $d$ that are not necessarily maximum. For $d\geq2$ the same leading equivalence holds after quotienting by coordinate permutations and bit flips, since every orbit has size at most $2^n n!$.

# AI Usage

OpenAI Dot developed the reservoir construction by replacing the design blocks with sets having one private omitted trace. It checked the trace and decoding arguments, derived the asymptotic estimate, and compared the result with the established bounds.

# AI Reviewers

A separate OpenAI Dot review checked the two trace cases, labeled counting, classical connectivity upper bound, and the explicit residual factor in the Alon–Moran–Yehudayoff statement.





Alon, Noga, Shay Moran, and Amir Yehudayoff. 2016. “Sign Rank Versus VC Dimension.” In *Proceedings of the 29th Annual Conference on Learning Theory*, 49:47–80. Proceedings of Machine Learning Research. <https://proceedings.mlr.press/v49/alon16.pdf>.





———. 2017. “Sign Rank Versus Vapnik–Chervonenkis Dimension.” *Sbornik: Mathematics* 208 (12): 1724–57. <https://doi.org/10.1070/SM8780>.





Frankl, Peter. 1989. “Traces of Antichains.” *Graphs and Combinatorics* 5: 295–99. <https://doi.org/10.1007/BF01788682>.





Gärtner, Bernd, and Emo Welzl. 1994. “Vapnik–Chervonenkis Dimension and (Pseudo-)hyperplane Arrangements.” *Discrete & Computational Geometry* 12: 399–432. <https://doi.org/10.1007/BF02574389>.





Mészáros, Tamás, and Lajos Rónyai. 2013. “Shattering-Extremal Set Systems of Small VC-Dimension.” *ISRN Combinatorics*, 126214. <https://doi.org/10.1155/2013/126214>.




