# The greedy weakly complete sequences of Knapp and Paul (2012)

Alexey Kravatskiy

Research led by OpenAI Dot.

Knapp and Paul formulated [Conjecture B](https://math.colgate.edu/~integers/m4/m4.pdf#page=16) in 2012.

> If a sequence defined by our method begins with $a_1=n$ and $a_2=n+d$, with $d<n$, then the elements of the sequence are exactly the elements of the set …

Here the display is omitted; its equivalent block formula is in the note. The case $d=1$ is their Theorem 2; [Fox and Knapp (2013), Theorem 1](https://cs.uwaterloo.ca/journals/JIS/VOL16/Knapp/knapp5.pdf#page=2) covers $2\le d\le n-8$. We prove the formula uniformly for $2\le d<n$.

## Subset-sum invariant

Let $h=n+d-1$, $b=d-1$, $e=n-d$, $B=[0,n-1]\setminus\{b\}$, and $P_0=\{n\}\cup[n+d,2n+d-1]$. Intervals denote integer intervals. For a finite prefix $P$, write $T=\sum_{p\in P}p$ and let $R(P)$ be its subset sums, including the empty sum. The invariant is
$$
R(P)=\{0,n\}\cup[h+1,T-h-1]\cup\{T-n,T\},\qquad T\ge2h+3.
$$
It holds for $P_0$: the smallest possible two-term sum is $2n+d$, so every term of $P_0$ is selected. The $m$-element sums of $[n+d,2n+d-1]$ fill $[L_m,U_m]$ where
$$
L_m=m(n+d)+m(m-1)/2,\quad U_m=m(2n+d-1)-m(m-1)/2.
$$
For $1\le m\le n-1$, their width $m(n-m)$ is at least $n-1$, so adding the optional term $n$ fills $[L_m,U_m+n]$. Successive intervals touch or overlap because $L_{m+1}-U_m-n-1=m^2+m(1-n)+d-1\le0$ for $1\le m\le n-2$. Their union is the central interval of the invariant. The cases $m=0,n$ supply the four isolated endpoints.

Assume the invariant and put $A=T-h$, $S=\sum_{t\in B}t=n(n-1)/2-b$. The end of the prefix is above $h$ and below $A$. For $P_0$ this is direct, and later follows from $A'=nA+S$. Integers up to $A-1$ after the last term are represented. For $0\le j\le n-1$, complementation in $T$ shows that $A+j$ is represented exactly when $h-j=n$, i.e. $j=b$. Since their differences are less than the smallest old term $n$ and two new terms have sum greater than $A+n-1$, appending any of the missing terms cannot create a representation of another. Thus the next block is exactly $A+B$.

After appending it, $T'=T+(n-1)A+S$. The low gaps are unchanged and the high gaps reflect them. We fill $[h+1,T'-h-1]$.

## Joining the intervals

For $0\le m\le n-1$ let $Q_m$ denote the sums of exactly $m$ distinct elements of $B$, and put $l_m=\min Q_m$, $u_m=\max Q_m$. The gaps between consecutive members of $Q_m$ are at most two: advance one coordinate of a sorted $m$-subset at a time to the next available $B$-element. Since the old central interval has cardinality at least two, its translations by all $m$-element sums of the new block fill
$$
C_m=[mA+l_m+h+1,\ mA+u_m+T-h-1].
$$
The endpoints increase with $m$, and the first and last intervals have the desired extreme endpoints.

The first possible gap is $[A,A+h]$. For $0\le j\le n-1$, $A+j$ is a new term unless $j=b$, in which case it equals $T-n$. For $0\le j\le b$, $A+n+j$ is a new term plus $n$ unless $j=b$, in which case it equals $T$. Reflection in $T'$ fills the last gap.

For an integer $x$ in the gap between $C_m$ and $C_{m+1}$, $1\le m\le n-3$, set
$$
y=x-(m+1)A-l_{m+1},\qquad z=mA+u_m+T-x.
$$
Then $y,z\le h$ and $y+z=h+\delta$, where $\delta=u_m-l_{m+1}$. We show below that $\delta\ge0$. This gives $y,z\ge0$. If one of them equals $0$ or $n$, the required representation is immediate. Otherwise it suffices to find either
$$
l_{m+1}+r\in Q_{m+1},\ y-r\in\{0,n\},
$$
or
$$
u_m-r\in Q_m,\ z-r\in\{0,n\}.
$$
The first uses an old low sum, and the second uses an old high sum $T-(z-r)$.

Complementation gives $Q_{n-1-j}=S-Q_j$, so it suffices to treat $m\le(n-2)/2$, exchanging $y,z$ when reflecting. Direct summation gives
$$
\delta=m(n-m-1)-\max(0,m+1-b)-\max(0,m-e).
$$
Both correction terms cannot be positive since that would imply $b+e\le2m-1\le n-3$, contradicting $b+e=n-1$. Each is at most $m$.

Suppose $m\ge2$ and $n\ge7$. Then $\delta\ge m(n-m-2)\ge2(n-4)\ge6$, so $y\ge6$. For $j=m+1$ the width satisfies $w=u_j-l_j\ge j(n-1-j)+1\ge3(n-4)+1$: pair the smallest $j$ and largest $j$ elements of $B$ in order. Each difference is at least $n-1-j$, and the index intervals together cross the omitted integer $b$, increasing at least one difference by one. The second inequality follows by concavity on $3\le j\le n/2$. Consequently $w-1\ge n+2$. Choose $r=y$ if $y\le n+1$ and $r=y-n$ otherwise. This gives $1<r<w-1$. By [Fox and Knapp, Lemma 2](https://cs.uwaterloo.ca/journals/JIS/VOL16/Knapp/knapp5.pdf#page=3), the only possible omissions from $[l_j,u_j]$ for $2\le j\le n-3$ are $l_j+1$ and $u_j-1$. Hence $l_j+r\in Q_j$.

Suppose $m=1$ and $n\ge5$. If $b=1$, then $\delta=n-3$ and $z\ge n-3$. The omitted upper displacement in $Q_1$ is $e=n-2$. For $z<n$ take $r=z$; the sole failure $z=e$ implies $y=n$, already treated. For $z>n$ necessarily $z=n+1$, so $r=z-n=1\ne e$ works.

If $b\ge2$, then $\delta=n-2$. The same two choices work except possibly when $z=n+e$: for $z<n$, $z\ge n-2>e$ excludes failure, and for $z>n$ failure requires $z-n=e$. In this case $y=2b-1\ge3$. The width of $Q_2$ is $2n-5$ if $e=1$, and $2n-4$ otherwise. In the first case $y=u_2-l_2$; in the second $1<y<u_2-l_2-1$. Taking $r=y$ from the lower endpoint works.

The only remaining cases are $n=4,m=1$ and $n=6,m=2$. All possible $y$ with $y,z\in[1,h]\setminus\{n\}$ are in the table; $z=h+\delta-y$. The listed displacement $r$ works from the lower endpoint of $Q_{m+1}$ except when prefixed with U, which indicates the upper endpoint of $Q_m$. Each entry is checked by directly summing the indicated number of distinct members of $B$.

| $n$ | $b$ | $m$ | $\delta$ | $y$ | $r$ |
|---:|---:|---:|---:|---|---|
| 4 | 1 | 1 | 1 | 1, 3, 5 | 1, 3, U1 |
| 4 | 2 | 1 | 2 | 2, 3, 5, 6 | 2, 3, U3, 2 |
| 6 | 1 | 2 | 4 | 4, 7 | 4, 7 |
| 6 | 2 | 2 | 5 | 5, 8 | 5, 8 |
| 6 | 3 | 2 | 6 | 7, 8 | 7, 8 |
| 6 | 4 | 2 | 5 | 5, 7, 8, 10 | 5, 7, 2, 4 |

For $n=4$, the two rows use $Q_1=\{0,2,3\}$ and $Q_2=\{2,3,5\}$ for $b=1$, and $Q_1=\{0,1,3\}$ and $Q_2=\{1,3,4\}$ for $b=2$. For $n=6$, the four sets $Q_3$ for $b=1,2,3,4$ are respectively $[5,12]$, $[4,12]\setminus\{11\}$, $[3,11]\setminus\{4\}$, and $[3,10]$. Each lower and upper endpoint is the minimum or maximum of the corresponding set.

This completes the invariant for all blocks.

## Explicit formula

By the invariant, the first terms of the blocks satisfy
$$
A_1=\sum_{p\in P_0}p-h,\qquad A_{i+1}=nA_i+S.
$$
Solving the recurrence yields $A_i=a n^i-c$ where $c=S/(n-1)$ and $a=(A_1+c)/n$. Substituting $P_0$ and $S$ gives the coefficients of Conjecture B.

## AI Usage and Reviewers

The research and preparation of this note were led by OpenAI Dot. An independent OpenAI Dot agent checked the original proof and source and supplied the simplification of the interior-gap argument. The revised proof was independently checked.

## AI Reviewers

The note was independently reviewed.
