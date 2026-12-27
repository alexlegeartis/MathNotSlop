# Which Wythoff positions have Grundy value one?

A move removes a positive number of tokens from one pile or the same positive number from both. The Grundy value $G(x,y)$ is the least nonnegative integer missing from the values at the options. With $\phi=(1+\sqrt5)/2$ and $p_n=\lfloor\phi n\rfloor$, the classical zero positions are $(p_n,p_n+n)$ and their reflections for $n\ge0$.

> Find an analogous characterization (that should be much faster than using the recurrence) for the positions where the Grundy function evaluates to 1.

[Zeilberger, Math 640, 30 April 2012, optional challenge 1](https://sites.math.rutgers.edu/~zeilberg/math640_12.html).

## The answer

Use Fibonacci weights $1,2,3,5,\ldots$ with binary digits and no adjacent ones. Read a positive index $n$ most significant digit first. Enter state zero on its first one, then follow the transitions in the [appendix table](note.pdf#page=6), also available as `TABLE` in [check.js](check.js). The final output is $100A_n+D_n$, where $-4\le D_n\le2$. Set $(A_0,D_0)=(0,1)$ and put

$$
a_n=p_n+A_n,\qquad d_n=n+D_n,\qquad b_n=a_n+d_n.
$$

**Theorem.** For all nonnegative integers $x,y$,

$$
G(x,y)=1
\quad\Longleftrightarrow\quad
\exists n\ge0,\quad (x,y)=(a_n,b_n)\ \text{or}\ (y,x)=(a_n,b_n).
$$

The $a_n$ increase strictly, $a_n\le b_n$ and $-1\le A_n\le2$. The first pairs are $(0,1),(2,2),(3,6),(4,8),(5,7)$. To test membership set $r=|x-y|$. The index must lie between $r-2$ and $r+4$, so try seven consecutive indices beginning at $\max(0,r-2)$. For $n<2^k$ the greedy expansion uses at most $2k$ digits, since the weights at least double every two steps. The shift rule below evaluates $p_n$ in one pass. Both algorithms take logarithmically many arithmetic operations on integers of logarithmic bit length.

## Why only inversions matter

Write $P_0$ for the classical family and $P_1$ for the proposed family, each with both orientations. We will check the following facts directly from the table.

1. In each family, the smaller coordinates increase strictly. Every nonnegative integer occurs in exactly one unordered pair as a coordinate, and in exactly one unordered pair as the absolute difference.
2. We have $a_i\ne p_{d_i}$. If $i<j$ but $d_i>d_j$, then

$$
a_i=p_{d_j}\quad\text{or}\quad i>0\ \text{and}\ a_i+d_j=b_{i-1}.
\tag{1}
$$

For example $d_4=2$ falls below $d_2=3$ and $d_3=4$. At the first crossing $(3,5)$ is a zero position. At the second, $(4,6)$ has a move to $(3,6)$.

A move within either family is impossible. It would preserve a coordinate or the difference, and cannot exchange the piles. The families are disjoint by $a_i\ne p_{d_i}$.

Suppose $x\le y$. Choose $j$ with $d_j=y-x$. If $x=a_j$ we have the pair itself. If $x>a_j$ we can move to it diagonally. Otherwise find the pair containing $x$.

* If $x=b_i$, its reflection $(x,a_i)$ is the position itself or a legal option.
* If $x=a_i$, then $i<j$. Again $(x,b_i)$ works unless $d_i>d_j$. In that case (1) puts $(x,y)$ in $P_0$ or gives the option $(a_{i-1},y)$ in $P_1$.

For $P_0$ the same proof needs no exceptions since the differences are the indices. By symmetry $P_0$ holds exactly when no option lies in $P_0$, and

$$
P_1(x,y)\iff \neg P_0(x,y)\ \land\
  \neg\exists (u,v),\ (x,y)\to(u,v)\ \land\ P_1(u,v).
$$

Induct on $x+y$. The first identity gives $G=0$ precisely on $P_0$. A nonzero position has a zero option, so has mex one precisely when no option has value one. This proves the claimed equivalence.

## Why eleven indices suffice

Let $S(n)$ shift each digit up one Fibonacci weight and $Q(n)$ be the final state. Give zero the padding state 164 with successors 164 and 0. The number $w(q)$ of legal next digits is two after zero and one after one. Appending a legal bit $c$ gives

$$
n'=S(n)+c,\qquad S(n')=S(n)+n+2c,\qquad Q(n')=\delta(Q(n),c).
$$

Thus $Z(n):=S(S(n))=S(n)+n$. Also $S(n+1)-S(n)=w(Q(n))$. To see the latter, induct on the padded word length, starting with the empty word. This gap makes the next level's children consecutive. Within a block of children, the new gap is two. From its last child to the next block the new gap is $w+1-2(w-1)=3-w$, the width of the last child. Leading zeros preserve the old values and the intervals grow without bound.

**The floor.** Let $\epsilon$ be one when the word is nonzero and has an even number of trailing zeros, and zero otherwise. The table determines this bit. Put $s=S(n)$ and $E(n,s)=s^2-n(n+s)$. The two digit updates send $E$ to $-E$ and $3n-s+1-E$ respectively. For $n>0$ the bounds

$$
3n\le2s\le4n,\qquad -n<E<s,\qquad E\le n\ \text{after a zero}
$$

follow by substitution beginning at $(1,2)$, using the last bound before appending one. The one update gives positive sign and the zero update reverses sign. Since $E(n,s+1)-E(n,s)=2s+1-n$, we obtain $E(n,s-\epsilon)\le0<E(n,s-\epsilon+1)$. The nonnegative root is $\phi n$, so $p_n=S(n)-\epsilon$.

**The finite certificate.** Replace each letter of $Q(n),\ldots,Q(n+10)$ by its list of children. The eleven-letter subblocks beginning at offsets $0\le c<w(Q(n))$ are the blocks at $S(n)+c$. [The supplied list](lean/Wythoff/Data.lean) of 989 blocks contains the initial block and is [closed under these operations](lean/Wythoff/Blocks.lean). Induction on the digits therefore covers every index. Partial sums of widths give $S(n+t)-S(n)$ and hence $a_{n+t}-S(n)$, $d_{n+t}-n$ and $b_{n+t}-Z(n)$. Set $A=D=0$ to use the same calculation for the zero family.

The table gives $S(i)-2\le a_i\le S(i)+2$ and $Z(i)-5\le b_i\le Z(i)+3$ in either family. These bounds, the bound on $D$ and the first four pairs give nonnegative $a_i,d_i$. Here are [the tests](lean/Wythoff/Tests.lean) and [the proof of their scope](lean/Wythoff/Consequences.lean).

* Compare the first two smaller coordinates. For $P_1$, difference $n+2$ occurs exactly once among indices $n,\ldots,n+6$. The bound on $D$ excludes every other index.
* Test disjointness and (1) for $i=n+4$ and $i<j\le i+6$. Later inversions are impossible. The index $d_i$ and, in an inversion, $d_j$ lie in $[n,n+6]$, so their floors are available.
* For both families and each integer $Z(n+2)\le x<Z(n+3)$ count occurrences of $x$ among $a_{S(n)+t},b_{n+t}$ for $0\le t\le10$. The count is one. Use the block and its zero child relative to $S(S(n))=Z(n)$. Since $4\le x-Z(n)\le8$, the endpoint bounds and the gaps of $S$ and $Z$ exclude all other indices.
* The first block also checks differences 0 and 1, indices 0 through 3 for disjointness and inversions, and coordinates 0 through 4 since $Z(2)=5$. For these small coordinates count coincident endpoints only once.

## The 825-state recognizer

The [two-track reader](lean/Wythoff/Reader.lean) scans padded Fibonacci words synchronously. It has 825 states with an implicit rejecting sink. For the forward direction [214 lists](lean/Wythoff/Plans.lean) contain runs on nearby pairs $(x,y)$ relative to an index prefix $n$, recording states, last digits and the residuals

$$
x-S(n),\qquad S(x)-Z(n),\qquad y-Z(n),\qquad S(y)-S(Z(n)).
$$

There are seven initial runs. Each child entry points to a parent entry and extends it by legal digits. The digit updates check the new residuals. Each list has an accepting entry at $(a_n,b_n)$ and a state map verifies symmetry.

For the converse [567 lists of live states](lean/Wythoff/Tracks.lean) group runs by first word. They start with just the initial state. On each first digit every live successor has a slot in the next list, and that slot determines its predecessor slot and second digit. At most one slot accepts. Tracing back gives uniqueness of the accepted second word. Padding both inputs by zero leaves the initial state fixed. Each first coordinate already has an accepted partner, which rules out extra acceptances.

## Related Work

[Vincent Zhu](https://github.com/vzhu08/math-results/blob/b682b2cd11581fbffe1eb2231ad304099668a8a7/results/wythoff-value-one/paper.tex) independently posted a finite-state rule for Grundy value one on 26 December 2026 at 07:05 UTC, before the first public version of this note. Our 164-state table and Lean-checked proof are an alternative construction and formalization, not a priority claim for the characterization. The historical prize is not claimed here.

[Blass and Fraenkel, Theorem 5.6 and Corollary 5.13](https://doi.org/10.1016/0304-3975(90)90098-3) bounded the displacement of one-positions and gave a recursive algorithm. [Nivasch, p. 382 and §3.4](https://library.slmath.org/books/Book56/files/43nivasch.pdf) explains the unresolved work per level and gives a logarithmic algorithm under his Conjecture 3.10. The fixed table here avoids that hypothesis. The convergence question remains open in this work.

[Mignoty et al. (2025), §2](https://doi.org/10.1007/s00182-025-00953-3) use Fibonacci automata for classical zero positions and redundant moves. [Renard and Rigo (2026), §§2 and 6](https://cs.uwaterloo.ca/journals/JIS/VOL29/Rigo/rigo5.pdf) treat changed terminals and blocking. The inversion test here handles value one with the original moves. By [Miyadera, Manabe and Fukui (2025), Corollary 2](https://math.colgate.edu/~integers/zg4/zg4.pdf), outside $[0,8]^2$ the same test detects losing positions with a pass available in their game.

## Verification and attribution

[Lean 4.33.1](lean/README.md) checks the two digit machines, the universal certificate and the induction for the full mex recurrence. The original [JavaScript verifier](check.js) checks the identity separately by a 40,497-state product. No sampling, priority or award assumption enters the theorem.

**AI Usage.** OpenAI Dot developed the table and original product proof. OpenAI Codex (GPT-6) developed the block and two-track certificates, formalized the result and revised the note.

**AI Reviewers.** A separate OpenAI Dot review checked the original proof and replayed the JavaScript verifier. There is no claim of human peer review.
