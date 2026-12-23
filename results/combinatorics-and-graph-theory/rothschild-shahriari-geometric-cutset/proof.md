# Question

A cutset meets every maximal chain. Rothschild and Shahriari write in (Rothschild and Shahriari 2006, sec. 2, p. 1786):

> We ask whether Conjecture 2 is true for geometric lattices.

We answer this separate extension question. Their numbered conjecture concerns full projective subspace lattices and is not refuted here.

# Eleven points

Partition the points as $R=\{r_1,r_2,r_3\}$, $A=\{a_1,a_2,a_3,a_4\}$ and $B=\{b_1,b_2,b_3,b_4\}$. For $1\le i\le3$ specify nine lines $$D_i=(R\setminus\{r_i\})\cup\{a_i,b_i\},\qquad
E_i=\{r_i,a_i,b_4\},\qquad F_i=\{r_i,a_4,b_i\}.$$ No two of these lines meet in more than one point, by inspection. Complete every pair not yet on a line by putting it on a two-point line. The points and lines, with a bottom and top, form a rank-three geometric lattice. Indeed, the independent sets of the corresponding matroid are the sets of size at most two and the triples not on a line. A pair can be augmented from an independent triple because that triple is not wholly on the line determined by the pair. All other exchange cases are immediate; $R$ itself is independent.

Let $C$ consist of the eight points in $A\cup B$ and the nine displayed lines. Every line through an $r_i$ is displayed, since these lines account for all ten pairs containing $r_i$. Therefore every incident point-line pair meets $C$, so $C$ is a cutset.

If a maximal antichain $T$ of the full lattice lay in $C$ and omitted two points of $A$, their two-point line could be added to $T$. Thus $T$ omits at most one point of $A$ and similarly of $B$. Each line selected by $T$ contains both an omitted point of $A$ and an omitted point of $B$. Since a pair lies on a unique line, $T$ selects at most one line. That line contains at most two points of $R$, so an uncovered point of $R$ can be added to $T$, a contradiction.

The lattice is representable over $\mathbb Q$. Take $r_i$ to be the coordinate points and the remaining coordinates as follows: $$\begin{array}{c|cccc}
 &1&2&3&4\\ \hline
a_i&(0,2,5)&(1,0,5)&(1,2,0)&(1,1,1)\\
b_i&(0,1,1)&(1,0,1)&(1,1,0)&(1,2,5).
\end{array}$$ The three $D_i$ are on the coordinate lines, and $E_i$ and $F_i$ are spanned by $r_i$ with $b_4$ and $a_4$, respectively. The vectors are nonproportional. The exact arithmetic below checks that the only collinear triples are the 18 from the prescribed lines; the abstract counterexample needs no computation.

# Sharpness with three omissions

Write $R$ for the omitted points of any cutset in rank three. If the cutset contains bottom or top, it contains a singleton maximal antichain. Otherwise it contains every line meeting $R$. If $R$ is empty, the point rank is a maximal antichain. If one line contains $R$, take that line and all points outside it. In particular no counterexample omits at most two points.

Let $R=\{r_1,r_2,r_3\}$ be noncollinear and let $D_i$ join the other two points. Suppose some chosen lines cover $R$ and all the non-$R$ points of their union $U$ lie in a single line meeting $R$. Then all points outside $U$ together with all lines lying entirely in $U$ form a maximal antichain: omitted points lie on the chosen lines, and omitted lines contain a selected point. Moreover every line contained in $U$ meets $R$: otherwise it would be contained in the single $R$-meeting line, which is impossible. Hence this antichain is in the cutset.

If $D_i$ contains at most one non-$R$ point, apply that observation to $D_i$ and a line through $r_i$ containing that point if present. Thus each $D_i$ must contain at least two non-$R$ points, six distinct points altogether. For each non-$R$ point $x$ of a fixed $D_i$, the line $r_i x$ needs another non-$R$ point, or the same observation applies. Its extra point must lie outside all three $D_j$ by uniqueness of lines. Different $x$ require different extra points since their lines through $r_i$ are distinct. There are at least eight non-$R$ points, and at least eleven in total.

Rank three is smallest possible: in rank two a cutset omitting the extrema must contain all points. No minimum point count is claimed for more than three omissions.

# Exact coordinate check

    from itertools import combinations
    R = [(1,0,0),(0,1,0),(0,0,1)]
    A = [(0,2,5),(1,0,5),(1,2,0),(1,1,1)]
    B = [(0,1,1),(1,0,1),(1,1,0),(1,2,5)]
    v = R + A + B
    lines = []
    for i in range(3):
        lines += [{(i+1)%3,(i+2)%3,3+i,7+i},
                  {i,3+i,10}, {i,6,7+i}]
    def det(a,b,c):
        x,y,z=a; p,q,r=b; u,w,t=c
        return x*(q*t-r*w)-y*(p*t-r*u)+z*(p*w-q*u)
    zero = {I for I in combinations(range(11),3)
            if det(*(v[j] for j in I)) == 0}
    expected = {I for L in lines for I in combinations(sorted(L),3)}
    assert len(zero) == 18 and zero == expected

# AI Usage

OpenAI Dot located and checked the historical question, devised the rank-three example and rational realization, derived the conditional sharpness statement, and prepared the proof and coordinate check.

# AI Reviewers

A separate OpenAI review independently checked the abstract incidence structure, the cutset and maximal-antichain arguments, and sharpness for three omitted points.





Rothschild, Bruce, and Shahriar Shahriari. 2006. “Cutsets and Anti-Chains in Linear Lattices.” *Journal of Combinatorial Theory, Series A* 113 (8): 1783–90. <https://doi.org/10.1016/j.jcta.2006.03.022>.




