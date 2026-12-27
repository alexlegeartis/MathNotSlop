::: slopquestion
For $w_j=jF_j$ and $T_k=\sum_{j\le k}w_j$, what is the limiting ratio of the number of distinct subset sums of $w_1,\ldots,w_k$ to $T_k$, and which $w_k$ are sums of earlier distinct generators?
:::

Let $A_k=\{\sum_{j\le k}\epsilon_jw_j:\epsilon_j\in\{0,1\}\}$ with $A_0=\{0\}$. Define $S_k=|A_k|$. We prove $$S_k=T_k+1-19936-1776(k-26)\quad(k\ge26)$$ and that $w_k\in A_{k-1}$ exactly for positive $k$ outside $\{1,2,3,4,5,6,8,9,14\}$.

# Hole recurrences

Let $H=\mathbb Z_{\ge0}\setminus\bigcup_k A_k$, and $H_k=[0,T_k]\cap\mathbb Z\setminus A_k$. Since the weights increase, holes below $w_{k+1}$ are global; finite holes are symmetric by complementary subsets. Let $L_j$ be Lucas numbers. The identities $$w_k-w_{k-1}-w_{k-2}=L_{k-1},\quad
 T_{k-2}=w_k-L_{k+1}+2$$ follow from Fibonacci recurrence (also used in [@bruck]). For $k\ge26$, $w_k\le T_{k-1}<w_{k+1}<T_k$, using $L_{k+2}\le6F_k$. Put $R_k=T_{k-1}-w_k=w_{k-1}-L_{k+1}+2<w_{k-1}$.

Since $A_k=A_{k-1}\cup(w_k+A_{k-1})$, a missing value in the overlap $[w_k,T_{k-1}]$ requires two holes $n-w_k$ and $T_{k-1}-n$ summing to $R_k$. Both are below $w_{k-1}$ and hence global. Thus the overlap is hole-free iff $R_k\notin H+H$, and $w_k\in A_{k-1}$ iff $R_k\notin H$. If the overlap is hole-free, the finite holes of $A_k$ consist exactly of the global holes below $w_k$ and their $T_k$-reflections. With $B_k=H\cap[w_k,w_{k+1})$ and $D_k=\{w_{k+1}-n:n\in B_k\}$, this gives $$B_k=\{T_k-h:h\in H,\ T_k-w_{k+1}<h<w_k\}.$$

# Exact finite base

The following short integer check verifies $|H\cap[0,w_{26})|=9968$, every $B_k$ for $26\le k\le32$ has $888$ holes and $D_k\subset[1,L_{k+2}-3]$, the overlap condition, and all early exceptions. The dense bitset is used only through $k=26$; later sets are sparse.

    F=[0,1]
    for j in range(1,70): F.append(F[-1]+F[-2])
    w=lambda i:i*F[i]
    L=lambda i:F[i-1]+F[i+1]
    T=lambda i:sum(w(j) for j in range(1,i+1))
    b=1; bad=[]
    for j in range(1,27):
        if not ((b>>w(j))&1): bad.append(j)
        b|=b<<w(j)
    assert bad==[1,2,3,4,5,6,8,9,14]
    assert T(26)+1-b.bit_count()==19936
    q=T(25)-w(26)+1
    assert ((b>>w(26))&((1<<q)-1))==(1<<q)-1
    N=w(27)
    h=((1<<N)-1) ^ (b&((1<<N)-1))
    holes=set()
    for i,t in enumerate(h.to_bytes((N+7)//8,'little')):
        while t:
            x=t&-t
            holes.add(8*i+x.bit_length()-1)
            t-=x
    assert sum(x<w(26) for x in holes)==9968
    d=[w(27)-x for x in holes if w(26)<=x<w(27)]
    assert len(d)==888 and min(d)==25044
    assert max(d)==693061<L(28)-2
    for k in range(27,33):
        R=T(k-1)-w(k)
        assert R not in holes
        assert all(R-x not in holes for x in holes)
        shell={T(k)-a for a in holes
               if T(k)-w(k+1)<a<w(k)}
        assert len(shell)==888
        assert all(w(k)<=x<w(k+1) for x in shell)
        assert all(1<=w(k+1)-x<=L(k+2)-3 for x in shell)
        holes|=shell

# Infinite induction

Suppose all shells $26\le j<k$ have size 888 and deficits in $[1,L_{j+2}-3]$, where $k\ge33$. Shell $B_{k-2}$ lies above $R_k$, since its minimum is at least $w_{k-1}-L_k+3$. Relevant holes thus lie below $w_{k-2}$. The largest two possible shells $B_{k-3},B_{k-4}$ have respective minima bounded below by $w_{k-2}-L_{k-1}+3$ and $w_{k-3}-L_{k-2}+3$.

Two holes from $B_{k-3}$ sum above $R_k$ because $2w_{k-2}>w_{k-1}$ and $L_k>L_{k-1}$. One from each of the two largest shells also exceeds $R_k$: their sum is at least $w_{k-1}-L_{k-2}-L_k+6$, and $L_{k+1}-L_k-L_{k-2}=L_{k-3}>0$. If neither hole is in the largest shell, the sum is below $2w_{k-3}$; if one is in it and the other below $w_{k-4}$, their sum is below $w_{k-2}+w_{k-4}$. Both are less than $R_k$, as follows from $$\begin{split}
 R_k-w_{k-2}-w_{k-4}&=(m-6)F_m-13F_{m+1}+2,\\
 R_k-2w_{k-3}&=-(m'+2)F_{m'}+(m'-5)F_{m'+1}+2,
\end{split}$$ where $m=k-5\ge28$, $m'=k-3\ge30$. These are positive by $3/2\le F_{j+1}/F_j\le5/3$ for $j\ge4$. Hence $R_k\notin H+H$; also $R_k>w_{k-2}$ and is below $B_{k-2}$, so $R_k\notin H$.

The shell recurrence at $k$ has source interval $(R_{k+1},w_k)$, inside the preceding shell's numerical band because $R_{k+1}>w_{k-1}$ by the same general inequality. It contains every hole of $B_{k-1}$ because its deficits are at most $L_{k+1}-3<L_{k+2}-2$. Therefore $$D_k=\{L_{k+2}-2-d:d\in D_{k-1}\}.$$ It has 888 elements and deficits in the required interval. This closes induction.

The exact count follows since $|H\cap[0,w_k)|=9968+888(k-26)$ and finite holes occur in two reflected copies. Exponential growth of $T_k$ proves the original limit one. The early exceptions and later $R_k\notin H$ prove part B. The 1999 answer [@bruck] used $S(k)$ for the coefficient counting representations of a target integer $k$ in an infinite product, not the original number of distinct targets from the first $k$ weights, and explicitly left B partial. Its finite observations are consistent with the classification apart from a duplicated printed index.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the global-shell recurrence and infinite induction, and produced the small exact finite certificate. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently replayed every finite assertion and checked the symbolic hole-pair inequalities and both original problem statements.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
