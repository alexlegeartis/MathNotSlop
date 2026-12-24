-2.8ex -0.8ex -.2ex 1.45ex .2exThe conjecture Let $a(P)$ be the largest
induced semiorder size of an interval order $P$, and
$s(n)=\min_{|P|=n}a(P)$. Fishburn's conjecture [@fishburn abstract and
Section 4] is that $s(n)\log_2 n/n$ converges to a constant in $[1,3]$.
His additional guess of value three is not proved here. An interval
order is represented by intervals ordered by strict separation;
semiorders are exactly interval orders with no induced $3+1$. Ordered
sums of semiorders are semiorders.

::: theorem
**Theorem 1**. *Let $F(s)=\max\{|P|:a(P)\le s\}$. There exists
$$L=\lim_{s\to\infty}\frac{F(s)}{s\log_2s}
 =\sup_{s\ge1,d\ge3}\frac{(1-2/d)F(s)}{s\log_2(ds)}
 \in[1/3,1/\log_2 3],$$ where $d,s$ are integers. Consequently
$s(n)\log_2 n/n\to 1/L$.*
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exMarkers and amplification Choose a
representation of $P$ with all endpoints distinct, by first expanding
slightly to turn contacts into positive overlaps and then perturbing
endpoints without changing the order. Let $n=|P|$, $s=a(P)$ and $f(t)$
be the largest semiorder among intervals ending at or before $t$. Each
right endpoint increases $f$ by zero or one. At the $s$ jump endpoints,
insert tiny open marker intervals just before the right endpoint, after
every preceding endpoint. Each parent interval either entirely contains
or misses each marker.

Every induced semiorder $U\subseteq P$ covers at least $|U|$ markers by
its interval union. Indeed, in a connected union component $[\ell,r]$
with subfamily $U_C$, a prefix-optimal semiorder ending before $\ell$
followed by $U_C$ is a semiorder. Thus $f(r)-f(\ell)\ge|U_C|$. All these
jump markers lie in that component, entirely inside at least one
selected interval since no endpoint lies in a marker. Distinct union
components contribute disjoint markers.

Take any second interval order $Q$, let $q=a(Q)$, and let $h$ be its
largest subset of height at most two. Insert a scaled copy of $Q$ inside
each marker, and replace every parent interval by $m$ identical copies,
where $0\le m\le q-h$. The resulting order $P^*$ has $s|Q|+mn$ points
and $a(P^*)=sq$. The lower bound selects largest semiorders from all
marker copies in ordered sum. For the upper bound, an induced semiorder
in $P^*$ has parent support $U$, itself a semiorder. Every marker
covered by $U$ allows at most $h$ selected children: an induced chain of
three there is incomparable with a selected parent and forms $3+1$. An
uncovered marker contributes at most $q$, while parents contribute at
most $m|U|$. Hence the size is at most $sq-(q-h)|U|+m|U|\le sq$.

For any order $R$ with $r=a(R)$, use as $Q$ an ordered sum of $d\ge3$
copies of $R$. Then $q=dr$, while $h\le2r$ because any height-two subset
splits into two antichains, each lying in one copy and of size at most
$r$. With $m=(d-2)r$, the amplification produces $R'$ with
$$a(R')=sdr,\qquad
 \frac{|R'|}{a(R')}=\frac{|R|}{r}+(1-2/d)\frac ns .$$ -2.8ex -0.8ex
-.2ex 1.45ex .2exExistence and characterization The lower bound of
Fishburn ensures $F(s)$ is finite; an extremizer has $a(P)=s$ by
appending ordered singleton points if necessary. The corrected partition
bound of Jiang, Jiang and Jiang [@jiang Corollary 1], for claw number at
most two, implies $F(s)\le s\lfloor\log_3(2F(s)+1)\rfloor$. In
particular $\log F(s)/\log s\to1$ and
$B:=\limsup F(s)/(s\log_2s)\le1/\log_2 3$.

Fix integers $s,d$, and choose the parent with $n=F(s)$. Starting from a
singleton and repeating amplification gives $R_j$ with $a(R_j)=K^j$,
$K=sd$, and $|R_j|/K^j=1+jA$, $A=(1-2/d)F(s)/s$. For arbitrary large
$N$, take $j=\lfloor\log_K(N/\log N)\rfloor$ and
$t=\lfloor N/K^j\rfloor$. An ordered sum of $t$ such copies proves
$$\liminf_{N\to\infty}\frac{F(N)}{N\log_2N}\ge\frac{A}{\log_2K},$$ as
$tK^j/N\to1$ and $j/\log_2N\to1/\log_2K$. Now take $s_i\to\infty$ on a
subsequence attaining $B$ and $d_i=\max(3,\lceil\log_2s_i\rceil)$. For
every $i$ the bound holds with fixed $s_i,d_i$, and letting $i$ grow
gives $\liminf\ge B$. This proves convergence, and the same argument
identifies the supremum in the theorem.

For the lower bound $B\ge1/3$, use a depth-$H$ full binary tree of
nested intervals, with siblings strictly disjoint and $2^{H-j}$ copies
at each depth-$j$ node. There are $(H+1)2^H$ points. In any semiorder
the maximal selected node types under ancestry have total weight at most
$2^H$. Below a selected maximal type there cannot be three pairwise
ancestry-incomparable selected types, since they and the maximal type
form $3+1$. Thus by Dilworth their types are covered by two chains,
whose total weight below a depth-$j$ node is less than $2\cdot2^{H-j}$.
The full semiorder has size at most $3\cdot2^H$. Hence $B\ge1/3$, as in
Fishburn's original hierarchical bound.

Finally $F(s(n)-1)<n\le F(s(n))$ by heredity, and $F(s)\sim Ls\log_2s$
implies $n\sim Ls(n)\log_2s(n)$. Therefore the asserted limit is
$1/L\in[\log_2 3,3]$. The primary convergence conjecture is proved; the
explicit value remains unsettled here. -2.8ex -0.8ex -.2ex 1.45ex
.2ex\*AI Usage OpenAI Dot developed the marker amplification argument
and asymptotic inversion. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers
Independent mathematical and source review checked the original
conjecture, interval marker counting and corrected partition bound.
