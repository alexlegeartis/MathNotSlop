# Recovering the Symbol of a Stationary Determinantal Process

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We answer Question 9.7 of Lyons and Steif affirmatively. The law of a stationary determinantal process on the integers determines its symbol up to translation and reflection, with no exceptional set of symbols. The result holds on all countable torsion-free abelian groups. We reduce the problem to Loewy's finite theorem on principal minors by eliminating indices with Schur complements. The sole obstruction to this reduction is a geometric sequence of Fourier coefficients, for which minors of orders at most four suffice.

## 1. The reconstruction problem

Use additive notation for a countable discrete torsion-free abelian group $G$, and let $\widehat G$ be its dual with normalized Haar measure. A measurable $f:\widehat G\to[0,1]$ defines the kernel

$$
k(t)=\int_{\widehat G} f(\chi)\overline{\chi(t)}\,d\chi,
 \qquad K(x,y)=k(y-x).
$$

The law $\mathbb P^f$ of the associated stationary determinantal process is determined by its inclusion probabilities $\mathbb P^f(A\subseteq X)=\det K[A,A]$ for finite $A\subseteq G$.

**Theorem 1.** For two such symbols, $\mathbb P^f=\mathbb P^g$ if and only if

$$
g(\chi)=f(\eta\chi^\epsilon)\quad\text{almost everywhere}
 \qquad\text{for some }\eta\in\widehat G,\quad\epsilon\in\{1,-1\}.
$$

For $G=\mathbb Z$ this is Question 9.7 of Lyons and Steif [1]. Ghosh [2, Theorem 1.6] proved recovery outside a possibly meagre exceptional set of symbols in the $L^\infty$ topology. A general kernel theorem of Sapranidis Mantelos [3, Theorem 1.1] assumes nonvanishing off the diagonal and nonvanishing of all two-by-two minors on disjoint row and column sets. We allow zeros of both kinds.

We prove a matrix statement. Suppose $K(x,y)=k(y-x)$ and $L(x,y)=l(y-x)$ are Hermitian kernels with $k,l$ vanishing at infinity, and all corresponding finite principal minors equal. We will show that

$$
l(t)=\gamma(t) k(\epsilon t)
 \quad(t\in G)
$$

for a character $\gamma$ of $G$ and one fixed sign $\epsilon$. The decay assumption holds for our symbols by square summability. Fourier uniqueness then gives Theorem 1, taking $\eta=\gamma^\epsilon$. The converse follows because multiplying by a character gives diagonal conjugation, and reversing the sign transposes the kernel.

## 2. From finite to infinite matrices

The support graph of a Hermitian matrix joins distinct indices $x,y$ when $K(x,y)\ne0$. Call a partition $A,B$ a cut if each part contains at least two indices and the cross matrix $K[A,B]$ has rank at most one, meaning that all its two-by-two minors vanish.

**Lemma 2.** Let $K,L$ be Hermitian matrices on a countably infinite set with identical corresponding finite principal minors. If the support graph of $K$ is connected and $K$ has no cut, then $L=UKU^*$ or $L=UK^{\mathsf T}U^*$ for a diagonal unitary $U$. These are entrywise identities.

*Proof.* For finite matrices of size at least four the assertion is Loewy's theorem [4]: graph connectivity gives irreducibility and the two cross ranks coincide by Hermitian symmetry. Loewy gives diagonal similarity, possibly after transposition. Minors of orders one and two imply equal diagonals and equal entry moduli, so the diagonal multipliers have constant modulus along each edge. Connectivity allows us to normalize them to modulus one.

Fix a finite set $Y$ of at least four indices. There is a finite connected enlargement $F$ such that no cut of $K[F,F]$ splits $Y$ into two sets of size at least two. Otherwise take cuts along an increasing exhaustion by finite connected sets containing $Y$. After taking a subsequence the side of each index stabilizes, by countability. The resulting partition still splits $Y$ in the indicated way and all its cross minors vanish, a contradiction.

We eliminate indices of $F\setminus Y$ one at a time. Write $P,Q$ for the current pair of matrices. At index $i$ choose a small real $t\ne0$, change both diagonal entries there to $t^{-1}$, then take the Schur complement. On the remaining set $J$ this gives

$$
P'=P[J,J]-tP[J,i]P[i,J]
$$

and likewise for $Q'$. For every $D\subseteq J$,

$$
\det P'[D,D]
 =t\det P[D\cup\{i\},D\cup\{i\}]
   +(1-tP_{ii})\det P[D,D].
$$

This follows by expanding in the changed diagonal entry. Thus the new pair still has identical principal minors.

Except for finitely many $t$, every old edge not incident to $i$ survives and each pair of its distinct neighbors becomes adjacent. This preserves connectivity. Consider any partition $A,B$ of $J$ splitting $Y$ into two sets of size at least two. Its new cross matrix is

$$
D-txy^*,\qquad D=P[A,B],\quad x=P[A,i],\quad y=P[B,i].
$$

If its rank were at most one for infinitely many $t$, all two-by-two minors would vanish identically. In particular $\operatorname{rank}D\le1$. If $D=0$, assigning $i$ to either part lifts the partition to a cut of $P$. Otherwise write $D=uv^*$. The vanishing minors force $x$ proportional to $u$ or $y$ proportional to $v$: if both pairs were independent, the product

$$
[u\ x]\operatorname{diag}(1,-t)[v\ y]^*
$$

would have rank two for $t\ne0$. In the first case place $i$ in $B$, in the second place it in $A$. Either gives a forbidden cut of $P$. There are only finitely many partitions, so the connectivity and cut conditions can both be preserved with arbitrarily small nonzero $t$ at each step.

The final matrices on $Y$ are connected and have no cut, so the finite theorem applies. Repeat the fixed elimination order with all parameters of absolute value less than $1/n$. The resulting matrices tend to the original restrictions to $Y$ by continuity of the update formula at zero. By compactness of the phases and the two choices of transpose, the same conclusion holds on those restrictions. Finally exhaust all indices by such $Y$ and again pass to a subsequence with fixed transpose choice and coordinatewise convergent phases. □

## 3. Cuts in translation-invariant kernels

Minors of orders one and two give $k(0)=l(0)$ and $|k(t)|=|l(t)|$. Let $H$ be the subgroup generated by the nonzero off-diagonal support of $k$. The case $H=\{0\}$ is immediate. Otherwise $H$ is infinite, and restricting to $H$ gives a connected support graph. Off $H$ both functions vanish.

**Lemma 3.** If $K$ on $H$ has a cut, then $H$ is infinite cyclic. In a suitable identification with $\mathbb Z$ one has

$$
k(n)=k(1)b^{n-1}\qquad(n\ge1),\qquad k(1)\ne0,\quad |b|<1 .
$$

*Proof.* Let the parts of the cut be $A,B$. First, neither part can be finite. Equip $H$ with a translation-invariant total order, for example by embedding it into $H\otimes_{\mathbb Z}\mathbb Q$ by torsion-freeness and using lexicographic order in a fixed ordered basis. If $A$ is finite, let $v,u$ be its least and greatest points, and put $p=u-v>0$. For any $d>0$ the points $u+d$ and $v-d$ belong to $B$. Some $k(d)\ne0$ for $d>0$, so row $u$ on $B$ is nonzero and row $v$ is a multiple $c$ of row $u$. At the two indicated columns this gives, for all $d>0$,

$$
k(p+d)=c k(d),\qquad \overline{k(d)}=c\,\overline{k(p+d)}.
$$

Thus $|c|=1$, contradicting decay along $d+np$ for a $d$ with $k(d)\ne0$. Interchanging the parts excludes finite $B$.

For each fixed support step $g\ne0$, only finitely many edges of step $g$ cross the cut. Otherwise, reversing the step if necessary, infinitely many pairs $x,x+g$ lie in $A,B$ respectively. For two such pairs the vanishing cross minor implies

$$
k(g)^2=k(y+g-x)k(x+g-y).
$$

Fix $x$ and let $y$ escape finite sets to contradict decay.

If $H$ is not cyclic then $H/\langle g\rangle$ is infinite: finite index $M$ would embed $H$ into $\langle g\rangle$ by multiplication by $M$. On each coset of $\langle g\rangle$ the two tails in the $g$ direction have constant colors, and only finitely many cosets are not monochromatic. For each other support step $h$, comparison of $x+ng$ with $x+h+ng$ for $n\to+\infty$ and $n\to-\infty$ shows that their respective tail colors agree, since only finitely many $h$-edges cross. As the support generates $H$, all positive tails have the same color and all negative tails have the same color. A monochromatic coset forces these two colors to agree. The other color then occupies only finitely many points, a contradiction.

Identify $H$ with $\mathbb Z$. Only finitely many unit steps cross the cut, even if $k(1)=0$: translate a fixed path of support steps from zero to one. A color change forces at least one of its finitely many steps to cross, and each step can do so in only finitely many translates. The two tails must have different colors. Name the parts so $A$ contains the negative tail, $B$ the positive tail, and let $a=\max A$.

If the positive support is unbounded, for every sufficiently large $p$ row $a-p$ on $B$ is a multiple $c_p$ of row $a$. Evaluating at $a+n$ gives

$$
k(n+p)=c_p k(n)\quad(n\ge1).
$$

Here $c_p\ne0$ by unbounded support. Comparing consecutive $p,p+1$ gives $k(n+1)=(c_{p+1}/c_p)k(n)$ for every $n\ge1$, as required by decay and nonzero support.

Otherwise let $q$ be the greatest positive support step. Each residue class modulo $q$ has a transition $x\in A$, $x+q\in B$ from the negative to the positive tail. Take one such $x$ per class in increasing order, with columns $x+q$ in the same order. This cross submatrix is triangular with diagonal $k(q)\ne0$. Thus $q\le1$, giving the conclusion with $b=0$. □

## 4. Reconstruction

If there is no cut on $H$, apply Lemma 2. After possibly replacing $k(t)$ by $k(-t)$, there are phases $u_x$ with

$$
l(y-x)=u_x\bar u_y k(y-x)\qquad(x,y\in H).
$$

For each support step $t$ the ratio $u_x\bar u_{x+t}$ is independent of $x$. Multiplying along a path of support steps proves this for every $t\in H$, and the resulting function of $t$ is a character.

**Lemma 4.** If $k$ has the form in Lemma 3, the same conclusion up to a character and reversal follows from principal minors of orders at most four.

*Proof.* Multiply each sequence by a character to arrange $k(1)=l(1)=a>0$. The sequence $k$ is still geometric with some ratio $b$ of modulus less than one. If $b=0$ the entry moduli suffice. Otherwise the minor on $\{0,1,2\}$ gives $\operatorname{Re} k(2)=\operatorname{Re} l(2)$ by the three-cycle contribution. After conjugating $l$ if necessary they agree at two.

Inductively suppose equality at positive indices below $n\ge3$. The minor on $\{0,1,n\}$ determines

$$
\operatorname{Re}\big(\bar k(n)P\big),\qquad P=k(1)k(n-1)=a^2 b^{n-2}.
$$

Here and below $\bar k(n)$ means $\overline{k(n)}$. If $b$ is real this already forces $l(n)=k(n)$ by equality of moduli. Otherwise use the minor on $\{0,1,2,n\}$. Terms from shorter cycles agree: transpositions use moduli, and each three-cycle paired with its reverse is determined by the corresponding three-index minor and lower orders. Among four-cycles only those using the edge between zero and $n$ can differ. Pairing them with their reverses determines

$$
\operatorname{Re}\big(\bar k(n)Q\big),\qquad
 Q=k(1)^2 k(n-2)+k(2)k(-1)k(n-1).
$$

Since $Q/P=a(b^{-1}+b)$ is nonreal when $b$ is nonreal and $0<|b|<1$, these two real measurements give $l(n)=k(n)$. This proves the induction. □

In both cases the character on $H$ extends to $G$. Indeed, when adjoining $x$ choose its image as an $n$th root of the image of $nx$ if $n$ is the least positive integer with $nx\in H$, and arbitrarily on the circle if none exists. The defining relation then ensures consistency; iterate along an enumeration of $G$. Both coefficients vanish outside $H$, proving the matrix statement and Theorem 1.

### A consequence in Euclidean space

Let $k,l$ on $\mathbb R^d$ be continuous Hermitian functions vanishing at infinity with $k(0)>0$. Suppose their difference kernels $k(y-x),l(y-x)$ have equal corresponding principal minors on every finite set. Apply the matrix statement on the nested lattices $(1/n!)\mathbb Z^d$. By compactness on the countable union $\mathbb Q^d$, a subsequence gives one sign and a character $\gamma$ there with $l(t)=\gamma(t)k(\epsilon t)$. Near zero the quotient $l(t)/k(\epsilon t)$ is continuous, so $\gamma$ extends continuously to $\mathbb R^d$. Hence $l(t)=e^{i\langle b,t\rangle}k(\epsilon t)$ for some $b\in\mathbb R^d$, by continuity and the description of continuous characters of Euclidean space.

**AI usage.** OpenAI Dot developed the reduction and drafted this note.

## References

1. R. Lyons and J. E. Steif. [Stationary determinantal processes: phase multiplicity, Bernoullicity, entropy, and domination](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54). Duke Math. J. 120 (2003), 515–575, Question 9.7.

2. S. Ghosh. [Determinantal processes and completeness of random exponentials: the critical case](https://arxiv.org/pdf/1211.2435#page=6). arXiv:1211.2435, Theorem 1.6 and Section 5.

3. H. Sapranidis Mantelos. [Determinantally equivalent nonzero functions](https://arxiv.org/pdf/2302.02471#page=3). arXiv:2302.02471, Theorem 1.1.

4. R. Loewy. [Principal minors and diagonal similarity of matrices](https://doi.org/10.1016/0024-3795(86)90015-7). Linear Algebra Appl. 78 (1986), 23–64.
