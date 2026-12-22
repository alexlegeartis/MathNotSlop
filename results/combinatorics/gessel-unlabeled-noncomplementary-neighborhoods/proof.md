Gessel asked how to count unlabeled graphs in which no two vertices have complementary neighborhoods (Gessel 2020; Mansour 2022). His slides phrase the question explicitly:

> “Is there any way to count unlabeled noncomplementary neighborhood graphs?” *Gessel, slide 88 (Gessel, n.d.); first posed March 14, 2020*

Neighborhoods are open and complementation is taken in the entire vertex set.

#### Signed fixed points.

Work over $\mathbb F_2$ with a symmetric zero-diagonal adjacency matrix $A$. For a permutation $\sigma$ and bit vector $e$, put $g=(\sigma,e)$. Its fixed-graph equations are $A_{\sigma i,\sigma j}=A_{ij}+e_i+e_j$. Let $F(g)$ count all fixed graphs and $R(g)$ count the reduced ones: no two rows of a reduced matrix differ by a constant vector. The value of $F(g)$ is zero if any orbit $O$ of unordered distinct pairs under $\sigma$ has odd total $\sum_{\{i,j\}\in O}(e_i+e_j)$. Otherwise $F(g)=2^{\#\{O\}}$, as each orbit has one independent initial bit.

#### The quotient.

Partition the rows of $A$ by equality up to adding the all-ones vector. In each block $C$ choose its least member $c$ and normalize $\rho_c=0$; for each $i\in C$, let $\rho_i$ be the constant difference of row $i$ and row $c$. Symmetry gives $$A_{ij}=B_{CD}+\rho_i+\rho_j\qquad (i\in C,\ j\in D), \quad B_{CD}=A_{cd}.$$ In particular $B_{CC}=0$ and the expansion diagonal is zero. The quotient $B$ is reduced: a constant difference between two of its rows would give the same constant difference between the representative rows of $A$ on all column blocks. Conversely any reduced $B$ expands to a matrix with exactly the prescribed partition and bits.

Say the signed partition $(\pi,\rho)$ is $g$-admissible if $\sigma$ permutes the blocks and $e_i+\rho_i+\rho_{\sigma i}$ is constant, say $e'_C$, on each block $C$. A fixed $A$ gives an admissible partition, as follows by comparing its row differences before and after the signed permutation. Conversely substituting the expansion in the fixed-graph equations leaves precisely $$B_{\sigma_\pi C,\sigma_\pi D}=B_{CD}+e'_C+e'_D.$$ For $C=D$ these equations are automatic by admissibility. Thus $g_\pi=(\sigma_\pi,e')$ is the signed action on the reduced quotient, and $$R(g)=F(g)-\sum_{\substack{(\pi,\rho)\ \text{admissible for}\ g\\ |\pi|<n}}R(g_\pi).
 \tag{1}$$ The discrete partition omitted from the sum contributes $R(g)$ itself. The empty-matrix value is 1.

#### Unlabeled enumeration.

For an ordinary permutation $\sigma$, forbidding complementary rows is exactly requiring a constant bit on each block. Hence the number $N(\sigma)$ of fixed noncomplementary graphs and the number $u_n$ of unlabeled noncomplementary graphs are $$N(\sigma)=\sum_{\pi:\,\sigma\pi=\pi}R(\sigma_\pi,0),\qquad
 u_n=\sum_{\lambda\vdash n}\frac{N(\sigma_\lambda)}{\prod_{d\ge1}d^{m_d}m_d!}.
 \tag{2}$$ Here $\sigma_\lambda$ has cycle type $\lambda$ and $m_d$ counts its $d$-cycles. The second identity is Burnside’s lemma. Equations (1) and (2) give an explicit ordinary generating series $\sum_{n\ge0}u_n x^n$, and (1) can be unrolled as a finite signed sum over chains of quotients. The recurrence may be memoized by the cycle lengths and the bit parity on each cycle: a switch changes $e_i$ by $a_i+a_{\sigma i}$, allowing any other vector with the same cycle sums. There are at most $2^k\operatorname{Bell}(k)$ signed partitions at size $k$ and at most exponentially many signed cycle types over sizes up to $n$. Thus the number of operations is $\exp(O(n\log n))$.

The first ten coefficients, starting with the empty graph, are $$1,\ 1,\ 1,\ 3,\ 7,\ 24,\ 108,\ 788,\ 9930,\ 237561.$$ As a labeled check, let $G(x)$ be the exponential generating function of all graphs and $Q(x)$ that of the reduced graphs. A block of size $k$ has $2^{k-1}$ bit assignments. Thus $G(x)=Q((e^{2x}-1)/2)$, whereas the noncomplementary labeled graphs have series $Q(e^x-1)=G(\tfrac12\log(2e^x-1))$, recovering Gessel’s formula.

# Related Work

Gessel gives the labeled enumeration in the 2022 interview. The signed quotient recovers it as a specialization; the new recurrence is for the unlabeled problem. The earlier literature on equal-neighborhood restrictions does not prohibit complementary open neighborhoods. A targeted search through 2026 did not locate the same unsigned enumeration.

# AI Usage

OpenAI developed the signed neighborhood quotient, the fixed-point recurrence and the Burnside enumeration. Exact integer computation verified the displayed counts, and separate enumeration of small graph orbits agreed through order six.

# AI Reviewers

An independent OpenAI reviewer checked the original question, signed decomposition, fixed-point recurrence and Burnside formula, and reproduced the coefficients through order seven using separate direct orbit enumeration.





Gessel, Ira M. 2020. “Comment on Counting Problems Where Labeled Is Known but Unlabeled Is Not.” MathOverflow, March 14. <https://mathoverflow.net/questions/182830/counting-problems-where-labeled-is-known-but-unlabeled-is-not>.





———. n.d. “Neighborhood-Restricted Graphs.” Author’s lecture slides, slide 88. <https://people.brandeis.edu/~gessel/homepage/slides/neighborhood-restricted-slides.pdf>.





Mansour, Toufik. 2022. “Interview with Ira Gessel.” *Enumerative Combinatorics and Applications* 2 (2): S3I8. <https://doi.org/10.54550/ECA2022V2S2I8>.




