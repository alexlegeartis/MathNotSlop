# Pebbling Mixed Cartesian Products of Cycles

Alexey Kravatskiy · Math Not Slop · 15 December 2026

[PDF](note.pdf) · [LaTeX](note.tex)

**Abstract.** We prove that the pebbling number of a Cartesian product of cycles is at most the product of their individual pebbling numbers, with no restriction on the number of pentagons. We also give a sufficient condition for delivering two pebbles at this same product threshold. The proof starts from the theorem on powers of the pentagon. It keeps track of how many pebbles a layer can send sideways while still contributing to a solution, then orders the odd factors so that a bound for four pebbles is preserved.

## 1. The product bound

A pebbling move takes two pebbles from a vertex and puts one at a neighbor. Let $\pi_t(G)$ be the least number of pebbles from which every distribution can put $t$ pebbles on any one prescribed vertex. Write $\pi(G)=\pi_1(G)$. In a Cartesian product an edge changes one coordinate along an edge of its factor.

**Theorem 1 (Products of cycles).** Let $Y=C_{m_1}\square\cdots\square C_{m_k}$, with $k\ge1$ and every $m_i\ge3$. Set $p=\prod_{i=1}^k\pi(C_{m_i})$. Then

$$
\pi(Y)\le p.
$$

If a distribution of $N$ pebbles on $Y$ has $q$ vertices bearing an odd number of pebbles and $N+q>2p$, it can put two pebbles on any prescribed vertex.

The factors in the bound are individual cycles, not two arbitrarily grouped subproducts. Nor do we claim equality in the first assertion. Herscovici proved the two-cycle case [[H]](https://doi.org/10.1002/jgt.10080) and treated products of many cycles by adjoining non-pentagons to a base satisfying an additional condition [[M]](https://doi.org/10.1016/j.disc.2007.12.045), in particular to the square of the pentagon. We allow arbitrarily many pentagons by using the result on their pure powers [[K]](https://github.com/alexlegeartis/MathNotSlop/tree/21446391ba35348f1c1e9389171fcdd34fed249a/results/graph-theory/chung-pentagon-powers). The proof below does not assume the general product inequality of [[C]](https://doi.org/10.1137/0402041).

For a distribution $F$ on a graph $G$ with $m$ vertices, put

$$
a(F)=\sum_v\left\lceil F(v)/2\right\rceil,\qquad b(F)=\sum_v\left\lfloor F(v)/2\right\rfloor.
$$

Thus $N=a+b$, $q=a-b\le m$. For an integer $p\ge m$ write $\mathcal P(G,p)$ if mass at least $p$ suffices for one pebble and $a>p$ suffices for two. The second condition is the odd two-pebbling property when $p=\pi(G)$; we will also use it when $p$ is merely an upper bound.

View the copies of $G$ as layers; a column fixes a vertex of $G$. A transfer of $t$ pebbles to a neighboring layer uses $t$ disjoint pairs in the sending layer and preserves the $G$-coordinate of each pair. It decreases $a$ there by $t$ and increases $a$ in the receiving layer by at least $(t-m)/2$: the mass rises by $t$ and the number of odd piles can fall by at most $m$. A stronger estimate holds when the arrivals in each column are even. Then the increase is exactly $t/2$. Such a transfer is possible for any even $t$ with $0\le t\le a(F)-2m$ in the sending layer: the number of disjoint groups of four there satisfies $2\sum_v\lfloor F(v)/4\rfloor\ge a(F)-2m$, by checking each pile modulo four. Send two pebbles from each of $t/2$ such groups. If $\mathcal P(G,p)$ holds, $a>p+t$ permits the transfer while retaining a solution for two pebbles, since $b\ge a-m$. Likewise $N\ge p+2t$ retains a solution for one, and $N\ge\pi_4(G)+2t$ retains a solution for four: in either case $b=(N-q)/2\ge t$.

## 2. Transfers along a path

**Lemma 2 (Short factors and paths).** Suppose $\mathcal P(G,p)$. Then $\mathcal P(K_j\square G,jp)$ holds for $j=2,3$. On a path of $r\ge1$ successive $G$-layers the following masses suffice, respectively:

$$
2^{r-1}p,\qquad (2^r-1)p,\qquad (2^r-2)p,
$$

to reach one prescribed vertex; to put a pebble in a fixed column in every layer simultaneously; and to do so in all layers except the last.

**Proof.** In $K_j\square G$ number the target layer $0$, and use subscripts for layer statistics. If $N_0+\sum_{i\ne0}b_i\ge p$, transfers give one pebble at the target. Otherwise total mass at least $jp$ forces some $a_i>p$ with $i\ne0$, so that two pebbles in that layer give one across the edge.

Now suppose $\sum_i a_i>jp$. Unless $a_0>p$ or two other layers have $a_i>p$, a single other layer has $a_i>2p-a_0$. Transfer $H=\max(0,p-N_0)\le p-a_0$ from it to layer $0$, retaining two at the desired column. These give one output, and layer $0$ can supply the other independently.

For a path, map the cube of dimension $r-1$ to the path by Hamming weight. Lift the initial distribution to any preimages and choose a preimage of the target. The result for $K_2$ iterated on the cube gives the first bound; every move projects to a legal move.

For the second bound, omit the lighter endpoint layer. The other $r-1$ layers contain at least half the mass, hence at least $(2^{r-1}-1)p$ pebbles. Reserve that many to fill their targets inductively. The remaining $2^{r-1}p$ suffice for the omitted endpoint. In the third problem, if the first layer has at least $2^{r-1}p$ pebbles, disjoint groups of $2^ip$ there fill the targets at distances $0\le i\le r-2$, by first gathering $2^i$ pebbles in the column. Otherwise include the whole first layer in a group of $2^{r-1}p$ for its target. The rest lie on the suffix, enough by induction with the last layer still omitted. Both inductions start at $r=1$. ∎

Here and below, a path filled in one column can relay a pebble: a pair at its far end moves inward, meeting one waiting pebble at each step.

**Lemma 3 (One side of a cycle).** Let layers $1,\ldots,s$ run away from layer $0$. Assume $\mathcal P(G,p)$. For an integer $H\ge0$ put

$$
t_1=H,\qquad t_{i+1}=\max(0,p+2t_i-N_i).
$$

If $a_j>p+t_j$ for some $j$, the first $j$ layers can send $H$ pebbles to layer $0$ in unspecified columns and one additional pebble to a prescribed target there. Such a $j$ exists whenever

$$
S=\sum_{i=1}^s a_i>2^{s-1}(p+H).
$$

If this inequality holds but no earlier index than $s$ passes the test, the last layer can first send up to $S-2^{s-1}(p+H)-1$ pebbles to a different neighbor.

**Proof.** Layer $j$ sends $t_j$ pebbles inward and retains two in the desired column. Each intermediate layer $i$ has at least $p+2t_i$ pebbles after receiving $t_{i+1}$, so it sends $t_i$ and retains one in that column. The pair can now travel all the way to layer $0$.

Whenever the test fails at $i$, we have $t_{i+1}\le p+2t_i-a_i$, since the right side is nonnegative. If the first $s-1$ tests fail, iteration gives

$$
p+t_s\le 2^{s-1}(p+H)-\sum_{i<s}2^{s-1-i}a_i.
$$

Consequently $a_s-(p+t_s)\ge S-2^{s-1}(p+H)$. This proves both assertions, since each preliminary transfer costs one unit of $a_s$. ∎

For $H=0$ this gives one output. For $H=\max(0,p-N_0)$ the $H$ other pebbles allow a second output from layer $0$ without using the first.

## 3. Even cycles

In Sections 3 and 4 assume $\mathcal P(G,p)$, write $m=|V(G)|$ and set

$$
L=2^n,\qquad P=Lp/2,\qquad f=(4L-(-1)^n)/3.
$$

These parameters reflect the cycle formula of Herscovici [[H]](https://doi.org/10.1002/jgt.10080), also stated in [[T]](https://glennhurlbert.github.io/Papers/tPE.pdf):

$$
\pi_t(C_{2n})=Lt,\qquad \pi_t(C_{2n+1})=f+L(t-1).
$$

By symmetry the target layer is $0$.

**Lemma 4 (Even cycles).** For $n\ge2$, $\mathcal P(C_{2n}\square G,Lp)$ holds.

**Proof.** For $n=2$ use $C_4=K_2\square K_2$. Let $n\ge3$. Two paths from layer $0$ to the opposite layer $E$ have interiors $A$ and $B$, each of length $n-1$ in layers. Write $M_A,M_B$ for their masses and $I_A,I_B$ for their sums of $a_i$. Put $e=a_E$.

Suppose first that the total mass is at least $2P$ but one pebble cannot be delivered. Label so that $M_A\ge M_B$. Sending all $b_E$ available pairs toward $A$ and applying Lemma 2 on the $n$ layers consisting of $A$ and layer $0$ gives

$$
N_0+M_A+b_E<P,\qquad e>P-M_B.
$$

If $M_A\le P-p$, send $P-p-M_A$ pebbles from $E$ into $A$, retaining two in $E$ because $e>P-M_A$. Fill the column in all $n-1$ layers of $A$ by Lemma 2 and relay the pair. The same argument works without a transfer if $M_A>P-p$ and $e>p$. Failure thus forces $e\le p$ and $P-p<M_B\le M_A<P$.

Put $\delta=M_B-(P-p)$, let $V$ be the layer of $B$ next to $E$, and let $J=M_B-N_V$. The shorter path toward $0$ gives $J+b_V<P/2$, whence

$$
a_V>M_B-P/2=P/2-p+\delta\ge p+\delta.
$$

If $a_V>P/2-J$, transfer $\max(0,P/2-p-J)$ pebbles from $V$ inward and keep two there. The $n-2$ remaining layers have enough to fill their column, so this solves the problem. Otherwise

$$
b_V=M_B-J-a_V\ge P/2-p+\delta\ge p+\delta,
$$

since $P\ge4p$. Send all $b_V$ available pairs from $V$ toward $E$. As $N_E\ge e>P-M_B=p-\delta$, the resulting mass at $E$ exceeds $2p$. Two disjoint groups of $p$ pebbles there supply a pair in the desired column, and $A$ is untouched. This proves the first assertion.

For two outputs suppose $a_0+I_A+I_B+e>2P$, yet two are impossible. Then $a_0\le p$. Set $H=\max(0,p-N_0)\le p-a_0$. Lemma 3 applied with and without the opposite layer gives for $i=A,B$

$$
I_i\le P/2+(L/4)H,\qquad I_i+e\le P+(L/2)H.
$$

If $I_A>P/2$, the interior $A$ supplies one output, so $I_B+e\le P$. But $I_A+a_0\le P$, a contradiction. Thus both $I_i\le P/2$.

Relabel the sides so that $I_B\ge I_A$. Set $t=e-(P-I_A)-1\ge P-a_0-I_B\ge0$. Layer $E$ can send $t$ pebbles to $B$ while still giving one output along $A$. Indeed, if a test of Lemma 3 on $A$ succeeds with $H=0$, layer $E$ is free and $b_E\ge e-p\ge t$. Otherwise apply the final assertion of Lemma 3 with $E$ last.

If $a_0=0$, the new mass on $B$ is at least $I_B+t\ge P$. Two disjoint groups of mass $P/2$ each reach the nearest layer of $B$ in the target column by Lemma 2, giving another output. If $a_0\ge1$, the bound on $I_A+e$ gives

$$
I_B\ge P+1-a_0-(L/2)H\ge 3a_0+1\ge a_0+2.
$$

Thus the even integer $s=P-2I_B+2$ satisfies $2\le s\le t$. We can choose the transfers in pairs within columns. Indeed, $e\ge 2P+1-a_0-I_A-I_B$ gives
$$
 e-2m-s\ge P-a_0+I_B-I_A-2m-1\ge p-1\ge0.
$$
Use $s/2$ disjoint groups of four in $E$ to send $s$ pebbles to $B$. The budget $t$ ensures that $A$ still supplies one output. The new sum on $B$ is exactly $I_B+s/2=P/2+1$, enough for the second output by Lemma 3. ∎

## 4. Odd cycles of length at least seven

Here each of the sides $A,B$ has $n$ layers, with the two farthest layers adjacent.

**Lemma 5 (Two outputs on an odd cycle).** Let $n\ge3$. On $C_{2n+1}\square G$, $\sum_i a_i>fp$ suffices for two outputs.

**Proof.** Assume failure. Again $H=\max(0,p-N_0)\le p-a_0$. Let $S_A,S_B$ be the sums of $a_i$ on the two sides. By Lemma 3 each is at most $P+(L/2)H$, and the sum in its first $n-1$ layers is at most $P/2+(L/4)H\le P$. At most one side exceeds $P$, since otherwise the sides give independent outputs with $H=0$. If neither exceeds $P$, the total is at most $(L+1)p\le fp$.

So put $S_A=P+x$, $S_B=P-y$, with $x>0$ and $y\ge0$. If $x>p$, we can send $x-p$ pebbles from the far end of $A$ to that of $B$ while keeping an output from $A$. If an earlier test with $H=0$ succeeds, the last layer is free and has $a_n\ge x$, hence $b_n\ge x-p$. Otherwise the last assertion of Lemma 3 allows even $x-1$ transfers. The receiving layer gains at least $(x-p-m)/2$ in its ceiling sum, so failure on $B$ implies $y\ge(x-p-m)/2$, also true when $x\le p$. Since $x\le(L/2)H$ and $H\le p$,

$$
\sum_i a_i\le Lp+p-H+(x+p+m)/2
 \le (5L/4)p+(p+m)/2\le fp.
$$

The last inequality uses $m\le p$ and $f-5L/4=(L-4(-1)^n)/12\ge1$ for $n\ge3$. ∎

**Lemma 6 (One output on an odd cycle).** For $n\ge3$, $\mathcal P(C_{2n+1}\square G,fp)$ holds if

$$
\pi_4(G)\le R=\frac{13-(-1)^n}{4}p-\frac m2.
$$

**Proof.** Only one output remains to be proved. Suppose the total mass is at least $fp$ but the target cannot be reached. For each side $i$ let $U_i$ be the mass in the first $n-1$ layers, $X_i$ the mass of the last layer, and $b_i$ its number of disjoint pairs. Thus $N_0<p$ and $U_i+N_0<P$ by Lemma 2.

Move the $b_B$ pairs of the last layer of $B$ across to the last layer of $A$, making its mass $W=X_A+b_B$. We claim, writing $U=U_A$, that

$$
W+\tfrac32 U<2P-4p+R. \tag{1}
$$

If $U\le P-2p$ and $W\ge R+2(P-2p-U)$, transfer $P-2p-U$ pebbles inward, keeping four at the far end. By Lemma 2 the $n-1$ interior layers can fill the desired column in all but the last of them. Four pebbles at the far end give two in that last interior layer, enough to relay a pebble. Thus $W<R+2(P-2p-U)$, proving (1) here.

If $P-2p<U\le P-p$, mass $W\ge 2P-2U$ would permit a transfer of $P-p-U$ inward with $2p$ left, enough for two in the desired column. Fill all interior layers and relay the pair. Therefore $W+\tfrac32 U<\tfrac32P+p$.

If $U>P-p$, the new last layer has $a\le p$, or it could supply two while the interior is filled. It has $b<P-U-N_0$, by sending all its pairs inward and using Lemma 2. Consequently $W+\tfrac32 U<p+P+\tfrac12 U-N_0<\tfrac32P+p$. In the last two cases (1) follows since $P/2+R\ge5p$.

Repeat the test from the original distribution with $A,B$ reversed. Adding the two inequalities and using $b_i\ge(X_i-m)/2$ gives

$$
\tfrac32(fp-N_0)-m<4P-8p+2R=\tfrac32(f-1)p-m,
$$

contrary to $N_0<p$. ∎

## 5. Ordering the odd factors

**Lemma 7 (Gathering within fibers).** If $\pi_t(Q)\le h+D(t-1)$ for every $t\ge1$, and $G$ has $m$ vertices, then for all $s\ge1$,

$$
\pi_s(Q\square G)\le(h-1)m+D(\pi_s(G)-1)+1. \tag{2}
$$

**Proof.** Gather the maximum possible number $k_v$ at the target $Q$-coordinate within each fiber over $v\in V(G)$. Its initial mass was at most $h-1+Dk_v$. If the sum of the $k_v$ is at least $\pi_s(G)$, solve in the copy of $G$; otherwise sum the mass bounds. ∎

**Lemma 8 (Pentagon powers).** Let $X_d=C_5^{\square d}$, $d\ge1$. Then $\mathcal P(X_d,5^d)$ holds with $\pi(X_d)=5^d$. Moreover,

$$
\pi_4(X_1)=17,\qquad \pi_4(X_d)\le3\cdot5^d\quad(d\ge2).
$$

**Proof.** The first two statements concerning $\mathcal P$ and $\pi$ are Theorem 1 of [[K]](https://github.com/alexlegeartis/MathNotSlop/tree/21446391ba35348f1c1e9389171fcdd34fed249a/results/graph-theory/chung-pentagon-powers). The cycle formula gives $17$. Gao and Yin [[G]](https://doi.org/10.1016/j.disc.2013.08.024) give $\pi_t(X_2)=16t+7$ for $t\ge2$, in particular $\pi_4(X_2)=71$. Thus a fiber $X_2$ yielding a maximum of $k$ pebbles has mass at most $24+16k$, improved by two if $k>0$.

For $X_3=X_2\square C_5$, failure to gather four implies $\sum k_v\le16$. If the sum is positive, total mass is at most $5\cdot24+16\cdot16-2=374$, and the zero case is smaller. This proves $\pi_4(X_3)\le375$. For $d\ge4$, use (2) with $Q=X_2$, $h=25$, $D=16$ and $G=X_{d-2}$. Induction gives $\pi_4(X_d)\le(24+16\cdot3)5^{d-2}<3\cdot5^d$. ∎

We will use the following product theorem, due to Herscovici [[H]](https://doi.org/10.1002/jgt.10080) and stated as Theorem 2.2 of [[X]](https://ajc.maths.uq.edu.au/pdf/65/ajc_v65_p124.pdf). If $G$ has $m\ge5$ vertices, $\mathcal P(G,p)$ holds with $p=\pi(G)$, and

$$
4\pi_4(G)<14p-2(m-5), \tag{3}
$$

then $\pi(C_{2n+1}\square G)\le fp$ for $n\ge3$. We invoke it only for $G=X_d$ or a single odd cycle, where $p$ is the actual pebbling number. Combined with Lemma 5 it gives $\mathcal P$ on the product. Lemma 8 implies (3) for all $X_d$, including $4\cdot17<70$ for $d=1$.

For a current product $G$ with threshold $p$, write $\rho=m/p$ and $\gamma=\pi_4(G)/p$. For a new odd cycle $Q=C_{2n+1}$, $n\ge3$, put $\eta=(2n+1)/f$, $\ell=L/f$. Its own normalized four-pebble number is $\gamma_Q=1+3\ell$. With threshold $fp$ on the product, (2) gives

$$
\rho'=\eta\rho,\qquad \gamma'\le \rho+\ell\gamma. \tag{4}
$$

Call the cycle type I for $n$ even and type II for $n$ odd. Directly from the cycle formula,

$$
\begin{array}{c|ccc}
&\eta&\ell&\gamma_Q\\ \hline
{\rm I}&\le3/7&\le16/21&\le23/7\\
{\rm II}&\le7/11&<3/4&<13/4
\end{array}
$$

Indeed, the orders start at $9$ and $7$, respectively, and $f(n+2)=4f(n)+(-1)^n$. Also $\gamma_Q\le7/2-\eta/2$ in both types: equivalently $f\ge4n+2+3(-1)^n$, with equality at the first member of each type. In particular (3) holds for these individual cycles. They have $\mathcal P(Q,f)$ by the cycle formula and Lemma 5 with a single vertex as base.

**Lemma 9 (Stable bounds).** Assume $\mathcal P(G,p)$. The following bounds are preserved when a cycle of the indicated type is adjoined, and the resulting graph has $\mathcal P$ at threshold $fp$:

$$
\begin{array}{c|cc}
{\rm I}&\rho\le3/7&\gamma\le3-\rho/2\\
{\rm II}&\rho\le7/11&\gamma\le7/2-\rho/2 .
\end{array} \tag{5}
$$

The first row implies the second.

**Proof.** The hypothesis on $\gamma$ in each row is precisely the sufficient bound of Lemma 6. The ratio $\rho$ decreases. In type I, (4) gives $\gamma'\le3/7+(16/21)3=19/7<3-3/14$. In type II it gives

$$
\gamma'\le\rho+\tfrac34(7/2-\rho/2)=21/8+5\rho/8\le21/8+35/88<7/2-7/22.
$$
 ∎

## 6. Proof of the product theorem

**Proof of Theorem 1.** By Lemmas 2 and 4, triangles and even cycles can be added at the end. The graph on one vertex satisfies $\mathcal P$ with threshold $1$. It remains to combine $d$ pentagons with odd cycles of length at least seven. Call these latter cycles long and list them with all of type I first. If there are no long cycles, use Lemma 8. Otherwise write $Q$ for the first long cycle. We show how to enter the appropriate row of (5); Lemma 9 then completes the induction.

### At least two pentagons

For $d\ge2$ start with $X_d$ and adjoin $Q$ by (3) and Lemma 5. To estimate the four-pebble number, regroup this same graph as $X_2\square Z$ with $Z=X_{d-2}\square Q$, where $X_0$ denotes a single vertex. At threshold $5^{d-2}f$ the graph $Z$ has $\rho_Z=\eta$ and $\gamma_Z\le18/5$. Indeed, if $d=2$ this holds for $Q$ itself; otherwise use (4) and Lemma 8 to get

$$
\gamma_Z\le1+(16/21)(17/5)<18/5.
$$

No one-pebble estimate on $Z$ is needed for this regrouping. By (2) with $X_2$ as the fiber, the product has

$$
\rho'=\eta,\qquad \gamma'\le(24/25)\eta+(16/25)(18/5).
$$

For type I the right side is less than $3-3/14$; for type II it is less than $7/2-7/22$. Thus the relevant row of (5) holds.

### At most one pentagon and at least two type I cycles

Start with two type I cycles, postponing any lone pentagon. The first cycle satisfies (3), so the pair has $\mathcal P$ by that theorem and Lemma 5. Their product has $\rho'\le9/49$. If possible, take a cycle of order at least $13$ as the first, giving $\rho\le13/85$. Then (4) yields

$$
\gamma'\le13/85+(16/21)(23/7)<3-3/14.
$$

Otherwise both are $C_9$. In this case (2) gives $\pi_4\le20\cdot9+16\cdot68+1=1269$, below $3\cdot441-81/2$. We therefore have row I. Adjoin the remaining type I factors by Lemma 9.

If $d=1$, now insert the pentagon. For the current graph $G$ we have $m/p\le9/49<2/9$ and $\pi_2(G)\le2p$ by disjoint groups. Equation (2) with $Q=C_5$ gives

$$
\pi(C_5\square G)\le4m+4p\le5p,\qquad
\pi_2(C_5\square G)\le4m+8p\le10p-5m.
$$

Since the product has $5m$ vertices, $N+q>10p$ implies $N>10p-5m$. This gives $\mathcal P$ at $5p$. Further $\rho'=\rho$ and $\gamma'\le(4/5)(\rho+\gamma)\le(4/5)(9/49+3)$, sufficient for row II. With or without a pentagon, adjoin all type II factors.

### At most one pentagon and at most one type I cycle

After $Q$ only type II factors remain. For $d=0$ the cycle $Q$ itself satisfies row II. For $d=1$ adjoin $Q$ to $X_1$ using (3) and Lemma 5, then use (2) in the opposite order, with $C_5$ as the fiber. This gives

$$
\rho'=\eta\le7/11,\qquad
\gamma'\le(4/5)(\eta+\gamma_Q)
 \le(4/5)(7/11+23/7)<7/2-7/22.
$$

Again row II applies. These cases exhaust the product. ∎

## Acknowledgment

OpenAI Dot developed the argument and assisted in checking the estimates and writing the note. The proof of Theorem 1 uses the finite certificate in the separate pentagon-power result [[K]](https://github.com/alexlegeartis/MathNotSlop/tree/21446391ba35348f1c1e9389171fcdd34fed249a/results/graph-theory/chung-pentagon-powers).

## References

- [C] F. R. K. Chung, [Pebbling in hypercubes](https://doi.org/10.1137/0402041), SIAM J. Discrete Math. 2 (1989), 467–472, Questions 3 and 5.
- [H] D. S. Herscovici, [Graham's pebbling conjecture on products of cycles](https://doi.org/10.1002/jgt.10080), J. Graph Theory 42 (2003), 141–154.
- [M] D. S. Herscovici, [Graham's pebbling conjecture on products of many cycles](https://doi.org/10.1016/j.disc.2007.12.045), Discrete Math. 308 (2008), 6501–6512.
- [T] D. S. Herscovici, B. D. Hester and G. H. Hurlbert, [$t$-Pebbling and extensions](https://glennhurlbert.github.io/Papers/tPE.pdf), Graphs Combin. 29 (2013), 955–975; Proposition 2.3 in the linked version.
- [G] Z.-T. Gao and J.-H. Yin, [The $t$-pebbling number of $C_5\square C_5$](https://doi.org/10.1016/j.disc.2013.08.024), Discrete Math. 313 (2013), 2778–2791.
- [X] Z.-J. Xia, Y.-L. Pan and J.-M. Xu, [Pebbling numbers of the Cartesian product of cycles and graphs](https://ajc.maths.uq.edu.au/pdf/65/ajc_v65_p124.pdf), Australas. J. Combin. 65 (2016), 124–136, Theorem 2.2.
- [K] A. Kravatskiy, [Pebbling Cartesian Powers of the Pentagon](https://github.com/alexlegeartis/MathNotSlop/tree/21446391ba35348f1c1e9389171fcdd34fed249a/results/graph-theory/chung-pentagon-powers), Math Not Slop (2026), Theorem 1.

Correction (31 December 2026). The earlier transfer estimate overlooked arrivals in different odd piles. The proofs of Lemmas 4 and 5 now use total mass, paired transfers within columns, and the general parity bound. The statements are unchanged.
