# The range of planar Assouad projection functions (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A function $f:G(1,2)\to[0,1]$ is realizable as the Assouad dimension of every orthogonal projection of a fixed compact planar set if and only if each strict sublevel $\{f<a\}$ is $F_\sigma$. The realizing compact set can be chosen countable, with Assouad dimension zero and at most one accumulation point. This answers a question of Fraser and Käenmäki (2018), extending the known upper-semicontinuous case. In particular the Baire class 2 condition is insufficient even for even functions on the circle.

## Original question
Let $\mathcal P=G(1,2)$ be the projective circle of unoriented lines through the origin, with its angular metric, and let $P_v$ be orthogonal projection onto $v\in\mathcal P$. Fraser and Käenmäki [Fraser–Käenmäki 2018](https://arxiv.org/pdf/1811.00951v1#page=9); [Fraser–Käenmäki 2020, Section 4](https://arxiv.org/pdf/1811.00951v3#page=13) studied the possible Assouad dimensions of projections of a compact set. They proved that every upper-semicontinuous function on $\mathcal P$ can be realized, and left the full range open. Fraser's January 2025 update [Fraser 2025 open problems, Bonus Question 1, p. 6](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=6) asks:

> Which functions can be realised as $\pi\mapsto\dim_A\pi F$ for a fixed compact set $F\subseteq\mathbb R^2$?

The same question asks whether every Baire class 2 function on $S^1$ with values in $[0,1]$ is realizable. Since opposite directions define the same projection line, such functions must be even. Our negative example is even, and the range characterization is on $\mathcal P$.

**Theorem 1**. For a function $f:\mathcal P\to[0,1]$, the following are equivalent:

1.  There is a nonempty compact planar set $F$ with $\dim_{\mathrm A}P_vF=f(v)$ for all $v\in\mathcal P$.

2.  For every $a\in\mathbb R$, the set $\{v:f(v)<a\}$ is $F_\sigma$ (a countable union of closed sets).

3.  Such an $F$ exists with $\dim_{\mathrm A}F=0$, and can be countable with at most one accumulation point.

On $S^1$, the criterion is the same strict-sublevel condition together with evenness. There are even Baire class 2 functions that fail this condition.

## Necessity
Write $N_r(E)$ for the minimum number of sets of diameter at most $r$ covering $E$. We use closed balls and the definition

$$
\dim_{\mathrm A}E=\inf\{s\ge0:\exists C<\infty\ \forall x\in E,\ 0<r<R,
N_r(E\cap B(x,R))\le C(R/r)^s\}.
$$

Allowing arbitrary centers changes only the constant: in a nonempty intersection use a point of $E$ as center and radius $2R$. A maximal strictly $r$-separated finite subset supplies a cover by radius-$r$ balls; a diameter-$r$ cover set contains at most one such point.

Fix nonempty compact $F$. For rational $\alpha>0$ and integer $C\ge1$, let $H_{\alpha,C}$ consist of directions $v$ for which, for every $M\ge1$, every $x_0,\ldots,x_M\in F$ and every $0<r<R$, the conditions

$$
\|P_v(x_j-x_0)\|<R\ (1\le j\le M),\qquad
\|P_v(x_j-x_k)\|>r\ (j\ne k,\ j,k\ge1)
$$

imply $M\le C(R/r)^\alpha$. For fixed data the geometric inequalities are strict and depend continuously on $v$, so violations form open sets. Thus $H_{\alpha,C}$ is closed.

For $a>0$, we have

$$
\{v:\dim_{\mathrm A}P_vF<a\}=\bigcup_{\substack{\alpha\in\mathbb Q\\0<\alpha<a}}\
\bigcup_{C\ge1}H_{\alpha,C}.\tag{1}
$$

The inclusion from left to right follows from the covering estimate at a rational exponent strictly between $\dim_{\mathrm A}P_vF$ and $a$. Conversely, for $v\in H_{\alpha,C}$ choose a maximal strictly $r/2$-separated family in $P_vF$ inside a closed radius-$R$ ball centered in $P_vF$. Apply the definition of $H_{\alpha,C}$ to preimages, with open radius $2R$ and separation $r/2$. Its cardinality is at most $C(4R/r)^\alpha$ and maximality gives a diameter-$r$ cover. Thus $\dim_{\mathrm A}P_vF\le\alpha<a$. If $a\le0$ the sublevel is empty. This refines the finite-packing lower-semicontinuity argument of Fraser [Fraser 2014, Lemmas 5.2 and 5.4, Theorem 2.6](https://arxiv.org/pdf/1301.2934#page=19).

## Uniform bounds for finite blocks
For $n\ge1$, $0<q\le1$, put $c=2^{-1/q}\in(0,1/2]$, $N=2^n$ and

$$
X_{c,n}=\left\{\sum_{k=1}^n(1-c)\varepsilon_k c^{k-1}:
\varepsilon_k\in\{0,1\}\right\}=\{x_1<\cdots<x_N\}.
$$

Two words first differing at position $j$ have difference at least

$$
(1-c)c^{j-1}-(1-c)\sum_{k=j+1}^n c^{k-1}
=(1-2c)c^{j-1}+c^n\ge c^n.
$$

Thus all points are distinct with gaps at least $\delta=c^n$, including $c=1/2$ (dyadic left endpoints).

**Lemma 1**. There is an absolute $C_0$ such that for every $q,n$ and real center $x$,

$$
N_r(X_{c,n}\cap B(x,R))\le C_0(R/r)^q\qquad(0<r<R).\tag{2}
$$

For $0<\rho\le1/2$, the geometric set $Z_{\rho,N}=\{\rho^{N-j}:1\le j\le N\}$ satisfies, for every $\epsilon>0$,

$$
N_r(Z_{\rho,N}\cap B(x,R))\le C_\epsilon(R/r)^\epsilon,\tag{3}
$$

with $C_\epsilon$ independent of $\rho,N$.

Proof. For $R<1$, choose $k$ minimal with $c^k\le R$ and $l\ge k$ minimal with $c^l\le r$. The cylinder intervals at each level have disjoint interiors, including $c=1/2$. An interval of length $2R<2c^{k-1}$ meets at most five level-$(k-1)$ intervals. If $n<k$, it meets at most five level-$n$ intervals, each associated with one point. Otherwise at most ten level-$k$ intervals are met, each covered by at most $2^{l-k}$ descendants (or individual points if $l>n$). Since $R\ge c^k$ and $r<c^{l-1}$, $2^{l-k}\le2(R/r)^q$. For $R\ge1$ use level zero, or one cover if $r\ge1$. Thus $C_0=20$ suffices.

In the geometric set consecutive ratios are at least two. Points above $4R$ are separated by more than $2R$, hence at most one lies in the ball. Points at most $r$ have diameter at most $r$, and the remaining points number at most $1+\log_2(4R/r)$. This logarithm is bounded by a constant times $(R/r)^\epsilon$. ◻

For each block separately choose $0<\rho\le\delta/8$ and let $z_j=\rho^{N-j}$. Thus successive geometric gaps $\Delta z_j=z_{j+1}-z_j$ increase by the factor $\rho^{-1}$. Given a preferred line $u$, choose orthonormal vectors $e\in u,e^\perp$, and use the block

$$
K=\{\eta x_j e+ z_j e^\perp:1\le j\le N\},\qquad
0<\eta\le\tfrac14\min_j\Delta z_j.
$$

All distances in $K$ are between $z_j-z_i$ and $2(z_j-z_i)$ for $i<j$, because $\eta(x_j-x_i)\le(z_j-z_i)/4$. Thus $K$ itself satisfies the uniform covering bound (3) for every positive exponent, up to a change in constant.

For a projection at angle $\beta\in[-\pi/2,\pi/2]$ relative to $e$, write the projected scalars $p_j=A x_j+B z_j$ with $A=\eta\cos\beta$, $B=\sin\beta$.

**Lemma 2**. For any $\epsilon>0$, the projected block satisfies

$$
N_r(\{p_j\}\cap B(x,R))\le C'_\epsilon(R/r)^{\max(q,\epsilon)}\tag{4}
$$

with $C'_\epsilon$ independent of $q,n,\eta,\rho,u,v$. If $|\tan\beta|\le\eta\delta/2$, its projection is bi-Lipschitz equivalent to $|A|X_{c,n}$ with factors $1/2,3/2$. If $|\tan\beta|\ge2\eta/\min_j\Delta z_j$, including $|\beta|=\pi/2$, the corresponding comparison is with $|B|Z_{\rho,N}$.

Proof. The cases $A=0$ and $B=0$ follow from Lemma 1. Otherwise the consecutive ratios $D_j=|B|\Delta z_j/|A|$ increase by a factor $\rho^{-1}\ge8/\delta$. There is at most one ratio strictly between $\delta/2$ and $2$. Split the consecutive indices into at most two chains, one with all internal gaps having $D_j\le\delta/2$ and the other with all internal gaps having $D_j\ge2$. Split across the intermediate gap if present, or at the transition otherwise; a singleton or shared endpoint is harmless. For any two points in the small-gap chain, summing $|B|\Delta z_j\le |A|\Delta x_j/2$ gives

$$
\tfrac12|A|(x_j-x_i)\le|p_j-p_i|\le\tfrac32|A|(x_j-x_i).
$$

In the other chain sum $|B|\Delta z_j\ge2|A|\Delta x_j$ to obtain the analogous bounds with $|B|(z_j-z_i)$. These comparisons hold even for opposite signs of $A$ and $B$. For example, the preimages in the first chain of a radius-$R$ ball lie within radius $4R/|A|$ of any one such preimage. A diameter-$r/(2|A|)$ cover maps to a diameter-$3r/4$ cover. Lemma 1 therefore applies with ratio $8R/r$, and the factor $8^q$ is bounded independently of $q$. The other chain follows identically from (3). Adding both bounds proves (4). The asserted inner and outer angular inequalities make all gaps small or large respectively, giving the whole-block comparisons. ◻

Given any open $V\subseteq\mathcal P$ and $u\in V$, choose $a\in(0,\pi/4]$ so its open angular ball about $u$ lies in $V$. Put $\eta=(\min_j\Delta z_j)\tan a/4$. Every projection outside $V$ then obeys the whole-block geometric estimate, while on a positive open cone about $u$ it has the full finite Cantor behavior. By second countability, the open inner cones of these blocks as $u$ ranges over $V$ have a countable subcover. We have thus constructed countably many blocks of fixed depth $n$ and exponent $q$ whose inner cones cover $V$, with the uniform geometric bound outside $V$.

## Sparse gluing
**Lemma 3**. Let $K_i$ be finite sets in the planar ball of radius $2$ about the origin. Put $t_i=(2^{-i},4^{-i})$ and

$$
F=\{0\}\cup\bigcup_i(t_i+16^{-i}K_i).
$$

The set $F$ is countable compact with no possible accumulation point other than zero. In the plane or under any fixed orthogonal projection, a common intra-block covering estimate at exponent $s$ for all arbitrary centers and scales implies that the corresponding union has Assouad dimension at most $s$.

Proof. Compactness follows from the uniform convergence of the placed blocks to zero. In the projected case the scalar centers are $a_i=b2^{-i}+d4^{-i}$ for a fixed unit vector $(b,d)$. If $b=0$, the absolute values decrease with ratio $1/4$; otherwise their ratio tends to $1/2$ and $|a_i|\sim |b|2^{-i}$. In the plane set $a_i=t_i$. Discard finitely many initial blocks so that $|a_{i+1}|\le3|a_i|/4$ and the radius $2\cdot16^{-i}\le|a_i|/16$ in each case. For $j>i$, the distance between the placed blocks is at least

$$
|a_i|-|a_j|-(|a_i|+|a_j|)/16\ge |a_i|/8.
$$

The distance from zero is at least $15|a_i|/16$.

If a radius-$R$ ball meets a tail block with $|a_i|>16R$, separation ensures it meets no other tail block or zero; the uniform intra-block covering estimate applies. Otherwise every met tail block has $|a_i|\le16R$. All blocks with $|a_i|\le r/4$ lie with zero inside a ball of radius $17r/64$, covered by one diameter-$r$ set. At most $1+\log(64R/r)/\log(4/3)$ indices satisfy $r/4<|a_i|\le16R$. Applying the uniform bound to each met block, and adding the finitely many initially discarded points, gives a bound of the form

$$
C^(1+\log(R/r))(R/r)^s,
$$

where in the projected case the constant may depend on the fixed direction. Absorb the logarithm into any positive power and take the infimum of exponents. This proves the assertion. The proof does not depend on the relation between the enumeration index and the preferred angle or block depth. ◻

## Sufficiency: encoding all superlevels
Suppose condition 2 holds. For each dyadic rational $q\in(0,1]$ write $E_q=\{f\ge q\}$, a $G_\delta$ set. Choose open sets $U_{q,n}$ decreasing in $n$ with intersection $E_q$. Put

$$
D_n=\{k/2^n:1\le k\le 2^n\},\qquad
V_{n,q}=\bigcap_{\substack{p\in D_n\\p\le q}}U_{p,n}\quad(q\in D_n).
$$

Each $V_{n,q}$ is open and contains $E_q$. For every pair $(n,q)$ with nonempty $V_{n,q}$ take the countable family of depth-$n$, exponent-$q$ angular blocks from Lemma 2 and its construction. Enumerate the union of all families and glue by Lemma 3 (if empty use $F=\{0\}$). Every planar block is uniformly controlled by (3) at every positive exponent, so $\dim_{\mathrm A}F=0$.

Fix $v\in\mathcal P$. If $0<q\le f(v)$ is dyadic, then for every sufficiently large $n$, $q\in D_n$ and $v\in E_q\subseteq V_{n,q}$. Some depth-$n$ block has inner cone containing $v$. Its translated and scaled projected $2^n$ points lie in $P_vF$, have diameter at most $3L/2$ and minimal gap at least $Lc^n/2$, where $L=16^{-i}|A|>0$ and $c=2^{-1/q}$. Take a ball of radius $R=2L$ centered at a point of this block and $r=Lc^n/4$. Then

$$
N_r(P_vF\cap B(x,R))\ge2^n,\qquad R/r=8c^{-n}.
$$

For every $s<q$ the ratio $2^n/(8c^{-n})^s$ diverges as $n\to\infty$. Thus $\dim_{\mathrm A}P_vF\ge q$. Taking the supremum of the dyadics gives $\dim_{\mathrm A}P_vF\ge f(v)$, including $f(v)=0$ trivially and $f(v)=1$ by $q=1$.

For the reverse inequality assume $f(v)<1$ and fix a dyadic $p>f(v)$. There exists $n_0$ such that $p\in D_n$ and $v\notin U_{p,n}$ for all $n\ge n_0$. Consequently whenever $n\ge n_0$ and $q\in D_n$, $q\ge p$, we have $v\notin V_{n,q}$. Every associated block obeys the whole-block geometric estimate in direction $v$ at exponent $p$. For all $q<p$ the uniform estimate (4) with $\epsilon=p$ gives the same exponent $p$. Finally every block of depth $n<n_0$ has at most $2^{n_0}$ points, even though there may be infinitely many such blocks. Each satisfies a common exponent-$p$ covering estimate. Lemma 3 gives $\dim_{\mathrm A}P_vF\le p$, and letting $p\downarrow f(v)$ yields the upper bound. If $f(v)=1$, use the dimension bound for subsets of a line. This proves the equivalence in Theorem 1.

## Baire class 2
Let $D$ be a countable dense subset of $\mathcal P$. The indicator $\mathbf1_D$ is Baire class 2, since it is the pointwise limit of indicators of increasing finite closed subsets, which are upper semicontinuous. But its strict sublevel $\mathcal P\setminus D$ at $1/2$ is not $F_\sigma$: each closed set avoiding the dense set $D$ has empty interior, so such a representation would express $\mathcal P$ as the union of two meagre sets, contrary to the Baire category theorem. The function is therefore not realizable. Pullback to the circle is even and Baire class 2. Conversely for even functions the quotient $S^1\to\mathcal P$ takes closed sets to closed sets, in addition to being continuous, so the criterion passes in both directions. As an example beyond the semicontinuous cases, the opposite indicator $\mathbf1_{\mathcal P\setminus D}$ has $F_\sigma$ strict sublevels and is neither upper nor lower semicontinuous, and hence is realizable. Every function satisfying the criterion is Baire class 2: strict superlevels are countable unions of the $G_\delta$ sets $\{f\ge q\}$ with rational $q$ above the threshold, so inverse images of open intervals are $G_{\delta\sigma}$. Thus the range is a proper subclass of the Baire-2 functions.

## Related Work
Fraser [Fraser 2014](https://arxiv.org/pdf/1301.2934#page=19) established Baire class 2 measurability of the projection function using lower semicontinuity of finite packings. Our necessity is a direct refinement of that argument. Fraser and Käenmäki [Fraser–Käenmäki 2018](https://arxiv.org/pdf/1811.00951v1#page=9); [Fraser–Käenmäki 2020](https://arxiv.org/pdf/1811.00951v3#page=13) prove the upper-semicontinuous case, including ambient Assouad dimension zero, via stretched finite Cantor/geometric blocks and sparse locations on a parabola. The new ingredients here are the uniform two-chain bound over all angles and the levelwise countable open localization that yields every prescription with $F_\sigma$ strict sublevels. The earlier finite blocks, their geometric placement, and the ambient-dimension-zero feature in the upper-semicontinuous case are credited.

Fraser and Orponen [Fraser–Orponen 2017](https://doi.org/10.1112/plms.12012) study distinct projection values and almost-sure bounds; Orponen [Orponen 2021](https://arxiv.org/abs/1902.04993) and Wu [Wu 2025](https://arxiv.org/abs/2503.21923v2) give stronger restrictions on directions with projected dimension below the ambient dimension. These impose no positive lower bound for the ambient-zero sets constructed here. The maintained list of Fraser [Fraser 2025 open problems](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=6), which also credits Balka's related measurability observation, reposes the range question. Later accounts by Fraser [Fraser 2025 survey](https://doi.org/10.1007/s40687-025-00496-9), Falconer [Falconer 2026](https://arxiv.org/pdf/2602.22002#page=13), and Falconer, Fraser and Käenmäki [Falconer–Fraser–Käenmäki 2026](https://arxiv.org/pdf/2606.28830v1#page=4) distinguish the upper-semicontinuous realization from questions concerning the Assouad spectrum. Our statement is only about ordinary Assouad dimensions of planar projections, not the simultaneous prescription of the spectra.

## AI Usage

OpenAI Dot developed the uniform angular estimate and the open-level construction, and checked the relevant literature.

## AI Reviewers

Two separate OpenAI Dot researchers checked the full characterization, the original question and the relevant prior work; the second review was independent of the first verdict.

## References

- [Fraser–Käenmäki 2018](https://arxiv.org/pdf/1811.00951v1#page=9)
- [Fraser–Käenmäki 2020](https://arxiv.org/pdf/1811.00951v3#page=13)
- [Fraser 2025 open problems](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=6)
- [Fraser 2014](https://arxiv.org/pdf/1301.2934#page=19)
- [Fraser–Orponen 2017](https://doi.org/10.1112/plms.12012)
- [Orponen 2021](https://arxiv.org/abs/1902.04993)
- [Wu 2025](https://arxiv.org/abs/2503.21923v2)
- [Fraser 2025 survey](https://doi.org/10.1007/s40687-025-00496-9)
- [Falconer 2026](https://arxiv.org/pdf/2602.22002#page=13)
- [Falconer–Fraser–Käenmäki 2026](https://arxiv.org/pdf/2606.28830v1#page=4)
