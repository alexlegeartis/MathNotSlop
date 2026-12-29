# Convergence of iterated partial complements (2004)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every increasing sequence of positive integers beginning at $1$ and having infinite complement converges under even iteration of the first partial-complement operator. Each coordinate eventually stabilizes, and the limit is a rank sequence associated with a positive real slope or its left-hand limit. This proves Kimberling and Brown's Conjecture 5.5. The proof combines a finite-prefix bound with a classification of reciprocal partial-complement pairs.

## The question

Let $\mathbb N=\{1,2,\ldots\}$ and let $\mathcal R$ be the set of strictly increasing sequences $r=(r_0,r_1,\ldots)$ of positive integers with $r_0=1$ and infinite complement in $\mathbb N$. We identify a sequence with its range when forming a complement. Write $C_A(h)$ for the $h$th smallest element of $\mathbb N\setminus A$ whenever the complement is infinite. The first partial complement of $r$ is the sequence $s=tr$ given by
$$
s_0=1,\qquad s_{i+1}=C_r(s_i).
$$
For $\theta>0$, order the pairs $(h,k)\in\mathbb Z_{\ge0}^2$ by increasing $h+k\theta$, breaking ties by increasing $k$. Starting ranks at $1$, the rank of $(0,i)$ is
$$
r_\theta(i)=i+1+\sum_{j=1}^i\lfloor j\theta\rfloor.
$$
This is equation (14) of Kimberling and Brown [Kimberling and Brown (2004)](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21). Equation (25) defines $r_{\theta-}$ as the coordinatewise left limit of $r_\phi$ as $\phi\uparrow\theta$; equivalently
$$
r_{\theta-}(i)=i+1+\sum_{j=1}^i(\lceil j\theta\rceil-1).
$$
For irrational $\theta$ the two sequences coincide.

Kimberling and Brown asked:

> Suppose $r\in R$. Then there exists a positive real number $\theta$ such that $\lim_{n\to\infty}t^{(2n)}r$ is one of the sequences $r_\theta$ and $r_{(\theta-)}$.
>
> [Kimberling and Brown (2004), p. 21, Conjecture 5.5](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21).

**Theorem.** For every $r\in\mathcal R$, the even iterates $t^{2n}r$ converge coordinatewise, with each coordinate eventually constant. Their limit belongs to $\mathcal R$ and is $r_\theta$ or $r_{\theta-}$ for some $\theta>0$. These rank sequences are precisely the fixed points of $t^2$.

## Stabilization of each coordinate

For any $A$ containing $1$ with infinite complement, $C_A(h)\ge h+1$ and $C_A$ is strictly increasing. Its orbit from $1$ is therefore infinite and strictly increasing. If $A$ is infinite, the orbit avoids $A$ except at $1$, so $t$ maps $\mathcal R$ into itself. Every output $s=tr$ has nondecreasing gaps, since
$$
s_{i+1}-s_i=C_r(s_i)-C_r(s_{i-1})\ge s_i-s_{i-1}
\quad(i\ge1).
$$

Two invariants will be useful. Let $\ell\ge2$ be the first integer omitted by $r$. Then $s_1=\ell$, so $C_s(h)=h+1$ for $1\le h\le\ell-2$. Thus $t^2r$ starts with $1,\ldots,\ell-1$ and omits $\ell$. Also the second term $r_1$ is invariant under $t^2$: if $r_1=2$, then $s$ omits $2$, whereas if $r_1=k>2$, then $s$ starts with $1,\ldots,k-1$ and omits $k$. In either case $(ts)_1=r_1$.

We use the finite-prefix observation underlying Lemmas 4.1–4.2 and 5.1 of [Kimberling and Brown (2004)](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21): if $A,B$ have identical membership in $\{1,\ldots,L\}$, their complement enumeration agrees for as long as its values are at most $L$. Hence their increasing orbits from $1$ also have identical membership in this interval. This observation applies to finite sets as well.

Put $q^{(n)}=t^{2n}r$. The coordinates $0$ and $1$ are invariant. Suppose inductively that coordinates $0,\ldots,j-1$, for $j\ge2$, are constant from some iterate onward. Let $A$ be their common range, of cardinality $j$, and put $a=q_{j-1}$. In any such iterate $q=q^{(n)}$, write $x=q_j$, $s=tq$, and $y=(ts)_j$. Let $S$ be the orbit from $1$ under $C_A$. For sufficiently large $h$, $C_A(h)=h+j$; consequently $S$ eventually advances by the constant gap $j\ge2$ and has infinite complement. Define the finite bound
$$
Y=C_S(a).
$$
It depends only on the already stabilized prefix, not on $x$ or the remaining tail.

Since $A\subseteq q$, we have $C_q(h)\ge C_A(h)$. Monotonicity then gives $s_i\ge S_i$ for every orbit index $i$. Thus the number of $s$-points up to any integer is at most the number of $S$-points there; equivalently $C_s(h)\le C_S(h)$. The preceding coordinate in $ts$ still equals $a$, whence $y=C_s(a)\le Y$.

If $x>Y$, then $q$ and $A$ agree through $Y$, and the finite-prefix observation gives identical membership of $s$ and $S$ there. Thus $y=Y$. If $x\le Y$, the two orbits agree below $x$. Moreover $x\notin s$ because $x\in q$ and $x>1$. With $N_D(M)=\#(\{1,\ldots,M\}\setminus D)$,
$$
N_s(x)=N_S(x)+\mathbf 1_{\{x\in S\}}.
$$
If $x<Y$, then $N_S(x)\le a-1$, so $N_s(x)\le a$. As $x$ is a complement point of $s$, this implies $x\le C_s(a)=y$. If $x=Y$, then $Y\notin S$ and $N_S(Y)=a$, hence $N_s(Y)=a$ and $y=Y$. In summary,
$$
x>Y\Longrightarrow y=Y,\qquad
x\le Y\Longrightarrow x\le y\le Y .
$$
After at most one iteration this coordinate is a nondecreasing integer sequence bounded by the fixed $Y$. It eventually stabilizes. Induction proves stabilization of every coordinate.

The limit $q^\infty$ is strictly increasing and begins at $1$, because every adjacent pair eventually takes constant values. Its gaps are nondecreasing. The invariant first omitted point $\ell$ remains omitted, so some gap is at least $2$. Nondecreasing gaps now imply infinite complement, and $q^\infty\in\mathcal R$. Finite-prefix dependence gives continuity of $t$ at every point of $\mathcal R$: each prescribed finite output prefix depends only on membership of the input in a sufficiently long initial interval. Thus
$$
t^2q^\infty=\lim_{n\to\infty}t^2q^{(n)}=q^\infty.
$$
To finish it remains to classify the fixed points.

## Reciprocal partial complements

Suppose $R=(r_0,r_1,\ldots)\in\mathcal R$ is fixed by $t^2$ and $S=(s_0,s_1,\ldots)=tR$. Use capital letters also for their ranges. Since $R=tS$ and $S=tR$, the sets are disjoint except for their common initial point $1$. Their next values satisfy
$$
\begin{aligned}
r_{i+1}&=r_i+\#(S\cap[1,r_{i+1}]),\\
s_{j+1}&=s_j+\#(R\cap[1,s_{j+1}]).
\end{aligned}
$$
Indeed the next values are complement points with ranks $r_i$ and $s_j$ in the respective complements.

Merge the two sets in increasing order, counting the common point $1$ once and labeling every later event $R$ or $S$. After a finite prefix, let $r_a,s_b$ be the last values and let $m=a+1,n=b+1$ be the respective counts including $1$. Define tentative next values
$$
u=r_a+n,\qquad v=s_b+m.
$$
The next event must be at $\min(u,v)$, with the corresponding label when $u\ne v$ and either label when $u=v$. To see this, both true next values are at least their tentative values because counts cannot decrease. At the earliest true next event, the opposite count is unchanged, so its value is its tentative value. If the other tentative value were strictly smaller, no intervening events up to that value would mean that it was already the required complement point, a contradiction.

Among the $ab$ pairs of noninitial events in the prefix consisting of one of each label, let $P$ count the pairs in which $R$ precedes $S$, and let $Q$ count the reverse order. Then
$$
d:=v-u=P-Q.
$$
Initially both sides vanish. Inserting an $R$ event changes $d$ by $1-n=-b$ and adds exactly $b$ pairs to $Q$; inserting an $S$ event changes $d$ by $m-1=a$ and adds exactly $a$ pairs to $P$. This establishes the identity.

We compare with the known irrational rank pairs $(r_\theta,r_{1/\theta})$, which are reciprocal partial complements by Corollary 1.2 of [Kimberling and Brown (2004)](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21). Their merged axis ranks have the same ordering as the positive multiples $i\theta$ and $j$, with $i,j\ge1$, of the two axes. Their actual integer ranks satisfy the tentative-value rule just proved.


**Claim.** Every finite merged prefix of a reciprocal pair is realized, with its integer values, by an irrational rank pair.



The claim is trivial for the initial common event $1$. Suppose the prefix with $a$ noninitial $R$ events and $b$ noninitial $S$ events is realized. The positive real slopes with precisely that strict axis-merge prefix form a nonempty open interval $I$. Indeed impose the comparisons $i\theta<j$ or $i\theta>j$ for every pair of already merged positive axes, $1\le i\le a,\ 1\le j\le b$, according to their order, and impose $a\theta<n$ and $b<m\theta$. The latter inequalities ensure that neither next axis event precedes the last included event on the opposite axis. When $a$ or $b$ is zero the corresponding comparisons are vacuous. These conditions are necessary and sufficient. For every irrational slope in $I$, the integer event values agree with the given prefix, because the tentative-value rule uniquely determines the value for each chosen label.

Set $\theta_0=n/m$. In the rectangle
$\{1,\ldots,m-1\}\times\{1,\ldots,n-1\}$, the map
$$
(i,j)\longmapsto(m-i,n-j)
$$
interchanges the strict signs of $i\theta_0-j$. Exactly $g-1$ pairs give equality, where $g=\gcd(m,n)$: they have $i=tm/g,\ j=tn/g$ for $1\le t\le g-1$. This includes the empty-rectangle cases, for which $g=1$. At an irrational $\theta\in I$, the sign statistic $P-Q$ counts comparisons $i\theta<j$ minus comparisons $i\theta>j$. When $\theta<\theta_0$, every strict less-than pair at $\theta_0$ stays less and each equality pair becomes less, so $d\ge g-1$. Similarly $\theta>\theta_0$ implies $d\le -(g-1)$.

If $d>0$, the given next event is $R$, and every irrational $\theta\in I$ must satisfy $\theta<\theta_0$, hence $m\theta<n$. The rank pair also takes $R$ next. If $d<0$, the argument is reversed. If $d=0$, then $g=1$ since an irrational slope differs from $\theta_0$. There is no equality in the earlier rectangle at $\theta_0$, and the strict-sign statistic there is zero by reflection. As $\theta$ increases, each individual comparison can change only from less to greater; therefore equality of the statistic at $\theta$ and $\theta_0$ means that no earlier comparison changes. The additional inequalities $a\theta_0<n$ and $b<m\theta_0$ are strict. It follows that $\theta_0$ is in the open interval $I$. We may choose an irrational slope in $I$ on either side of $\theta_0$ to realize either permitted next label. In every case the tentative-value rule gives the correct integer value. Induction proves the claim.

## Passage to a limiting slope

Choose irrational slopes $\theta_L$ realizing the first $L$ merged events of a fixed pair. Both first noninitial events eventually occur in those prefixes, and the rank formula gives
$$
r_1=2+\lfloor\theta_L\rfloor,\qquad
s_1=2+\lfloor1/\theta_L\rfloor .
$$
Thus for large $L$, $1/(s_1-1)<\theta_L<r_1-1$. There is a convergent subsequence with limit $\theta>0$. For every fixed $i$, all sufficiently long matching prefixes include $r_i$, whence $r_{\theta_L}(i)=r_i$. If $\theta$ is irrational, each finite floor sum is locally constant at $\theta$, giving $R=r_\theta$. If $\theta$ is rational, pass to an infinite further subsequence from above or from below. The floor formula is right-continuous and its left limit is the ceiling formula in the introduction. Hence $R=r_\theta$ or $R=r_{\theta-}$, respectively.

The reverse inclusion of these rank families in the fixed set is already established in Corollary 1.2 and Corollaries 4.2–4.3 of [Kimberling and Brown (2004)](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21). Together with coordinate stabilization this proves the theorem and Conjecture 5.5.

## Related Work

Kimberling and Brown [Kimberling and Brown (2004)](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21) constructed the rank families, established their reciprocal partial-complement identities, and proved finite-prefix continuity. Their section 5 explicitly leaves convergence and exhaustion of the fixed set unresolved. The new ingredients here are the finite bounding orbit and the cross-event comparison argument; neither uses their Conjectures 5.1–5.4. Those four assertions are distinct from the present question.

Kimberling's complementary equations [Kimberling (2007), Complementary Equations](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling/kimberling26.pdf) concern sequences partitioning $\mathbb N$, whereas our reciprocal partial complements need not partition it. His work on interspersions associated with fractions [Kimberling (2007), Interspersions and Fractal Sequences](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling3/kimberling602.pdf) and on fixed-index dispersions from a Pell-type equation [Kimberling (2007), The Equation and Related Dispersions](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling2/kimberling45.pdf) addresses different array constructions. Carey [Carey (2013)](https://arxiv.org/abs/1303.0888v1) uses ordered lattice-point differences to define rich infinite words, and Amini and Jahangiri [Amini and Jahangiri (2016)](https://arxiv.org/abs/1612.09481v1) study upper and lower trimming of doubly fractal signatures. None of these proofs yields the arbitrary-input even-iterate convergence considered here. Hewitt's thesis [Hewitt (2010)](https://knowledge.library.iup.edu/etd/1010/) concerns distributions of fractional powers; its full text was not available for comparison. No earlier exact proof was located in the literature and recent-result sources inspected through December 2026; this is not an exhaustive priority claim.

## AI Usage

OpenAI Dot developed the proof and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot agent independently checked the coordinate-stabilization argument, the reciprocal-pair classification, the original question and the related literature. No human or Lean verification is claimed.

## References

- Clark Kimberling and John E. Brown. [Partial Complements and Transposable Dispersions](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.html). *Journal of Integer Sequences* 7 (2004), Article 04.1.6.
- Clark Kimberling. [Complementary Equations](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling/kimberling26.pdf). *Journal of Integer Sequences* 10 (2007), Article 07.1.4.
- Clark Kimberling. [Interspersions and Fractal Sequences Associated with Fractions $c^j/d^k$](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling3/kimberling602.pdf). *Journal of Integer Sequences* 10 (2007), Article 07.5.1.
- Clark Kimberling. [The Equation $(j+k+1)^2-4k=Qn^2$ and Related Dispersions](https://cs.uwaterloo.ca/journals/JIS/VOL10/Kimberling2/kimberling45.pdf). *Journal of Integer Sequences* 10 (2007), Article 07.2.7.
- Norman Carey. Lambda Words: A Class of Rich Words Defined Over an Infinite Alphabet. [arXiv:1303.0888v1](https://arxiv.org/abs/1303.0888v1), 2013.
- Matin Amini and Majid Jahangiri. A Novel Proof for Kimberling's Conjecture on Doubly Fractal Sequences. [arXiv:1612.09481v1](https://arxiv.org/abs/1612.09481v1), 2016.
- Jared Hewitt. [An Analysis of the Distribution of Numbers of the Form $\alpha^x\beta^y$](https://knowledge.library.iup.edu/etd/1010/). Thesis, Indiana University of Pennsylvania, 2010.
