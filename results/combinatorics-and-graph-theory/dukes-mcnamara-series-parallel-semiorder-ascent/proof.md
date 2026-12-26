# Proof

An ascent sequence corresponds to a $(2+2,3+1,N)$-free poset if and only if it avoids $101$ and $120$. Equivalently, every nonempty such sequence has a unique form
\[
0^{p_0}\prod_{j=1}^m j^{p_j}(j-1)^{q_j},
\quad p_j\ge1,\ q_j\ge0,\quad q_jq_{j+1}=0\ (1\le j<m).
\]
For length $n\ge1$, the number with $m$ ascents and $d$ descents is
\[
\binom{m-d+1}{d}\binom{n-1}{m+d},
\]
when $0\le d\le\lfloor(m+1)/2\rfloor$ and $m+d\le n-1$, and zero otherwise.

By Dukes and McNamara, Proposition 5.4 and Corollary 5.9(a), the $N$-free interval orders correspond exactly to the $101$-avoiding ascent sequences. Proposition 5.3 places these sequences in their self-modified class: any ascent attains the largest value permitted by the prefix. Thus splitting at ascents gives weakly decreasing blocks $B_0,\dots,B_m$ with $B_j$ starting at $j$ and all its entries at most $j$.

In the Fishburn matrix $M=f_{\rm AM}(a)$, Rules AM1 and AM2 apply exclusively (Proposition 3.6). Rule AM2 appends a row and column and begins the next diagonal entry; Rule AM1 increments the cell in the current last column with row one greater than the new letter. Inductively each letter $k$ of $B_j$ contributes one to cell $(k+1,j+1)$, with no displacement of existing entries. The classical bijections commute. The matrix criterion for semiorders quoted immediately after Problem 6.2 in the source is that no two nonzero cells $(i,j),(i',j')$ have $i>i'$ and $j<j'$.

Consequently, a $101$-avoiding sequence corresponds to a semiorder exactly when each earlier block's entries are at most every later block's entries. If an earlier entry $x$ exceeds an entry $z$ in a later block $B_j$, the initial letter $j$ of this block exceeds $x$; hence $x,j,z$ is a $120$ pattern. Conversely in a $120$ pattern $x,y,z$ with $z<x<y$, the first two entries lie in different weakly decreasing blocks. The first and third therefore also lie in different blocks and form a prohibited inversion. This proves the pattern criterion.

Since $B_{j-1}$ starts at $j-1$, the inter-block condition forces $B_j$ to contain only $j$ and $j-1$. Conversely these bounds imply the condition. Within these blocks a positive letter $k$ appears only in $B_k$ and possibly $B_{k+1}$, with its occurrences contiguous within each block. It participates as the repeated larger letter in a $101$ pattern exactly when both $q_k$ and $q_{k+1}$ are positive. Zero cannot be the larger letter. Every displayed sequence satisfies the ascent bound. This proves the unique run form.

Choose the $d$ nonadjacent positive-$q$ positions among $m$ slots, in $\binom{m-d+1}{d}$ ways. The $m+1+d$ positive run multiplicities sum to $n$ and have $\binom{n-1}{m+d}$ possibilities. This proves the refinement. In particular with $A=x/(1-x)$ and $B=A^2$, the generating function of arbitrary further runs of weights $A,B$ with no consecutive $B$ satisfies $S=1+AS+B(1+AS)$. The compulsory initial run contributes $A$, so the ordinary generating function is
\[
AS=\frac{x(1-2x+2x^2)}{1-4x+5x^2-3x^3}.
\]
This enumeration agrees with the known generating function; the contribution here is the original poset--ascent sequence correspondence.

Baxter and Pudwell \cite{BP} already enumerated the $(101,120)$-avoiding ascent sequences in Proposition 14; their sequence is A116703. Disanto et al.\ \cite{DPPR} studied enumeration of the same avoidance class of posets before the question was posed. Thus the generating function is not a new enumeration. Keller and Young study broader semiorder classes, in particular hereditary semiorders \cite{KY}. We have not located the precise correspondence under the original $f_{\rm AP}$ in the literature screened; archive checks cannot establish absolute priority. The result is not a solution of Problem 6.2, which concerns all semiorders.

Independent root review passed.
