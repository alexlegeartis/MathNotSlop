# The 3-adic valuation of the linear Boros–Moll coefficient (2001)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Statement
For $m\ge1$ let $d_1(m)=P_m'(0)$, where the Boros–Moll polynomial is defined by
$
 P_m(a)=\frac{2^{m+3/2}(a+1)^{m+1/2}}{\pi}
 \int_0^\infty\frac{dx}{(x^4+2ax^2+1)^{m+1}}.
$
Boros, Moll and Shallit ([Problem 7.2, p. 57](https://cs.uwaterloo.ca/~shallit/Papers/boros-moll-shallit.pdf#page=11)) ask for infinitely many positive $m$ with $v_3(d_1(m))=0$, suggest successive gaps $2,7,20,61,\ldots$ satisfying $g_{j+1}=3g_j+(-1)^{j+1}$, and ask whether the valuations are unbounded. The question is repeated in [Boros and Moll, §7.9](https://doi.org/10.1017/CBO9780511617041). We give a characterization of all zero indices and prove that every nonnegative valuation occurs.

**Theorem.**
Write $m=\sum_{i\ge1}c_i3^{i-1}$, with $c_i\in\{0,1,2\}$ and all but finitely many $c_i=0$. Then $v_3(d_1(m))=0$ if and only if either all odd-position digits vanish, or all even-position digits vanish and $c_1\le1$.
For $u_n=(9^n-1)/8$, the increasing sequence $u_1,3u_1,u_2,3u_2,\ldots$ consists of zero indices and has the proposed gaps. Moreover,
$
 v_3\!\left(d_1\!\left(\frac{3^k-1}{2}\right)\right)=\lfloor k/2\rfloor
 \qquad(k\ge1).
$


## Proof
Set $P_\pm=\prod_{i=1}^m(4i\pm1)$. By [the source, eqs. (7.1)–(7.2)](https://arxiv.org/pdf/math/0308072v1#page=6),
$
 d_1(m)=\frac{(2m+1)P_--P_+}{2^{m+1}m!}.
$
It is positive by [the source, eq. (4.1)](https://arxiv.org/pdf/math/0308072v1#page=3). For $q=3^j$, let $a_j,b_j$ be the residues between $1$ and $q-1$ satisfying $4a_j\equiv1$ and $4b_j\equiv-1\pmod q$. Explicitly,
$
 (a_j,b_j)=\begin{cases}
 ((q+1)/4,(3q-1)/4),&j\text{ odd},\\
 ((3q+1)/4,(q-1)/4),&j\text{ even}.
 \end{cases}
$
Put $r_j=m\bmod 3^j$ and $E_-=\sum_{j\ge1}\mathbf1_{r_j\ge a_j}$, $E_+=\sum_{j\ge1}\mathbf1_{r_j\ge b_j}$. Both sums are finite since the thresholds are at least $(3^j-1)/4$. The number of factors $4i-1$ divisible by $3^j$ is $\lfloor m/3^j\rfloor+\mathbf1_{r_j\ge a_j}$, and similarly for $4i+1$. Legendre's formula therefore gives $v_3(P_\pm)-v_3(m!)=E_\pm$. The two terms in the expression for $d_1$ have valuations
$
 V_-=E_-+v_3(2m+1),\qquad V_+=E_+.
$
At least one is positive: take the smallest power $q=3^j>m$. Then $q\le3m$, $r_j=m$, and $\min(a_j,b_j)\le(q+1)/4\le m$. Consequently the difference has valuation zero exactly when one of the two terms has valuation zero; they cannot both be units. If $E_-=0$, then $a_1=1$ implies $3\mid m$, so $v_3(2m+1)=0$. Thus the zero indices are characterized by $E_-=0$ or $E_+=0$.

### Ternary digits
The explicit thresholds can also be written
$
 a_j=1+2\sum_{\substack{i\le j\\i\ {\rm even}}}3^{i-1},
 \qquad b_j=2\sum_{\substack{i\le j\\i\ {\rm odd}}}3^{i-1}.
$
If $E_-=0$, taking odd $j$ gives $r_j<a_j\le3^{j-1}$, forcing $c_j=0$. Conversely, if all odd-position digits vanish, every residue is at most $a_j-1$. Likewise, if $E_+=0$, taking even $j$ gives $r_j<b_j<3^{j-1}$, forcing $c_j=0$; at $j=1$, $b_1=2$ forces $c_1\le1$. Conversely, these digit restrictions imply $r_j\le b_j-1$ for every $j$.

### Gaps and unboundedness
The ternary expansions of $u_n$ and $3u_n$ alternate ones and zeros, ending respectively in one and zero. They both satisfy the digit criterion. Since $u_n<3u_n<u_{n+1}$, their successive gaps are
$
 g_{2n-1}=\frac{9^n-1}{4},\qquad g_{2n}=\frac{3\cdot9^n+1}{4}.
$
Thus $g_1=2$, $g_{2n}=3g_{2n-1}+1$ and $g_{2n+1}=3g_{2n}-1$. The subsequence itself and its gaps are known as OEIS A033113 and A015518 ([A033113](https://oeis.org/A033113), [A015518](https://oeis.org/A015518)); the result here is their valuation property. They do not exhaust the zeros, for example $m=6$ also satisfies the digit criterion.

Finally put $M_k=(3^k-1)/2$. For $1\le j\le k$ the residue is $(3^j-1)/2$, meeting or exceeding only $a_j$ for odd $j$ and only $b_j$ for even $j$. For $j>k$, neither threshold is reached, since the smaller is at least $(3^{k+1}-1)/4>M_k$. Hence $E_-(M_k)=\lceil k/2\rceil$ and $E_+(M_k)=\lfloor k/2\rfloor$. As $2M_k+1=3^k$, the two valuations are unequal and their minimum is $\lfloor k/2\rfloor$, proving the last assertion. In particular every nonnegative integer occurs.

The suggested general upper bound $v_3(d_1(m))=O(\log m)$ is not settled by this argument: the two term valuations can coincide, allowing cancellation.

**Related normalization.** The experiments on odd-prime valuations in [Experimental Mathematics in Action, pp. 180, 184](https://www.routledge.com/Experimental-Mathematics-in-Action-1st-Edition/Bailey-Borwein-Calkin-Luke-Girgensohn-Moll/p/book/9781568812717) and the asymptotic suggestion in [Moll and Manna, eq. (8.13)](https://arxiv.org/pdf/0812.3374v1#page=14) concern normalized integers $A_{\ell,m}=\ell!\,m!\,2^{m+\ell}d_\ell(m)$. In particular $v_3(A_{1,m})=v_3(m!)+v_3(d_1(m))$. The conjectural asymptotic $v_p(A_{\ell,m})\sim m/(p-1)$ is a separate question, not established here.

## AI Usage and Reviewers

The research and preparation of this note were led by OpenAI Dot. An independent OpenAI Dot agent checked the original proof and source and supplied the ternary digit characterization. A second agent independently checked the original proof. The revised argument was independently checked.

## AI Reviewers

The note was independently reviewed.
