# Linear Induced Saturation for Disjoint Unions of Chains (2025)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We prove that every finite disjoint union of chains has induced saturation number $O(n)$ in the Boolean lattice, resolving Ji, Patkós and Yue's 2025 Conjecture 1.1. The construction extends their equal-length case by using a fixed core adapted to the shortest chain and tagged prefix chains with windows long enough for the longest chain. All omitted sets except for a family of linear size complete an induced copy of the prescribed poset. A maximal extension of the construction therefore gives the required bound. The rate is sharp as a bound for the class, though the stronger constant-bound conjecture for mixed lengths is not addressed.

## Original question

For a finite poset $P$, an induced copy in the Boolean lattice $2^{[n]}$ is an injective map preserving and reflecting order. A family is induced $P$-saturated if it contains no induced copy of $P$, but adjoining any omitted set creates such a copy. Write $\operatorname{sat}^*(n,P)$ for its minimum possible cardinality, and $C_i$ for the chain with $i$ elements.

Ji, Patkós and Yue ([Ji–Patkós–Yue 2026, Conjecture 1.1, p. 2 of v1](https://arxiv.org/pdf/2505.23128v1#page=2)) ask in their [2025 preprint](https://arxiv.org/pdf/2505.23128v1#page=2):


For any $i_1\ge i_2\ge\cdots\ge i_m$, there exists $C=C(i_1,i_2,\ldots,i_m)$ such that
$$
 \operatorname{sat}^*\left(n,\bigoplus_{j=1}^m C_{i_j}\right)\le C\cdot n.
$$


The symbol $\bigoplus$ denotes the union of pairwise incomparable components. This is also Conjecture 1.1 in the revised preprint and Conjecture 1 in the 2026 version of record. Their equal-length Theorem 1.2 (Theorem 2 in the published article) established the bound for $mC_k$. Theorem 1.1 of the preprint (Theorem 1 in print), credited to Keszegh et al. ([Keszegh et al. 2021, Theorem 3.8](https://doi.org/10.1016/j.jcta.2021.105497)), gives a constant bound when the longest chain is unique. We prove the full linear bound.

## Proof of the linear bound

**Theorem.** For every nonempty finite sequence of positive integers $i_1,\ldots,i_m$, there is a constant $C$ depending only on the sequence such that
$$
\operatorname{sat}^*(n,C_{i_1}+\cdots+C_{i_m})\le Cn\qquad(n\ge1).
$$


For $m=1$, this is the classical constant-bound chain case. One can verify directly: for $k=i_1=1$ use the empty family; for $k=2$ use $\{\varnothing\}$. For $k\ge3$ and $n\ge k-2$, partition $[n]$ into $k-2$ nonempty blocks (e.g. $k-3$ singletons and one remaining block) and take all unions of blocks. The resulting copy of the $(k-2)$-dimensional Boolean lattice has height $k-1$. Every omitted subset $G$ partially intersects the nonsingleton block, so is strictly between the two consecutive block unions given by its present singleton blocks and by adding the whole remaining block. Insert $G$ at that step of a maximal chain. This produces a $k$-chain, and the family has at most $2^{k-2}$ elements. If the remaining block is also a singleton, there are no omitted sets. Finitely many smaller $n$ can be absorbed in $C$. Below assume $m\ge2$ and reorder the chains so $i_1\ge\cdots\ge i_m$.

Write $s=i_m$ for the shortest and $K=i_1$ for the longest chain size. Put
$$
J=[m-1],\quad q=m-1+\max\{0,s-2\},\quad H=[q],\quad
U=H\setminus J,\quad R=[n]\setminus H,\quad T=[m,n].
$$
The elements of $J$ will separate the first $m-1$ components. Choose $n\ge q+K+s+1$, so in particular $|R|>s$. All smaller positive $n$ are covered by increasing the final constant (any maximal family exists in the finite Boolean lattice).

For every $u\in J$ introduce the full tagged prefix spine
$$
\mathcal S_u=\{D_u(t):m-1\le t\le n\},\qquad
D_u(t)=\{u\}\cup[m,t],
$$
where $[m,m-1]=\varnothing$. It is a chain; spines with different tags have every pair of members incomparable, since each contains its own tag but not the other tag.

When $s\ge2$, introduce also the low sets and the high sets
$$
\mathcal L_z=\{A\subseteq[n]: |A|=z,\ |A\cap H|\ge z-1\}
\quad (2\le z\le s),
$$
$$
\mathcal B_z=\{R\cup E:E\subseteq H,\ |E|=z\}
\quad (0\le z\le s-2),
$$
and put $\mathcal E=\bigcup_{z=2}^s\mathcal L_z\cup\bigcup_{z=0}^{s-2}\mathcal B_z$.
For $s=1$, set $\mathcal E=\varnothing$. Define the starting family
$$
\mathcal F=\mathcal E\cup\bigcup_{u\in J}\mathcal S_u.
$$
The low and high families are those of Ji, Patkós and Yue's equal-length construction in Section 2.1, with $s$ as the common length of the fillers. We replace their truncated spines by full tagged prefix spines. The new ingredient is that arbitrarily long required components can lie entirely inside suitable prefix windows, with only $O(n)$ exceptional sets, while the low/high fillers are used only for the shortest required component. This is the decoupling of shortest and longest lengths.

**1. Size and induced $P$-freeness.** The spines contribute at most $(m-1)(n-m+2)$ sets. Each low set consists of a subset of the fixed core $H$ and at most one element of $R$, so there are at most $2^q(n+1)$ low sets; at most $2^q$ high sets occur. Hence $|\mathcal F|=O_{m,s}(n)$.

For $s\ge2$, the height of $\mathcal E$ is at most $s-1$. A strict chain entirely in low sets uses at most one member of each of the $s-1$ sizes $2,\ldots,s$; a strict chain entirely in high sets uses at most one core size $0,\ldots,s-2$. No high set is contained in a low set since every high set contains $R$, whose size is greater than $s$. In a mixed chain, the last low member, of size $z$, includes at least $z-1$ core elements, so the first high member has core size at least $z-1$. There are at most $z-1$ low members and at most $s-z$ high members, thus at most $s-1$ members total. For $s=1$ the asserted height bound is immediate.

Suppose an induced copy of $P=\bigoplus_{j=1}^m C_{i_j}$ occurred in $\mathcal F$. Every component has at least $s$ members, so each has a member on some spine, since no $s$-chain lies in $\mathcal E$. No two distinct components can meet the same spine because members of that spine are pairwise comparable. This needs at least $m$ distinct spines, whereas there are only $m-1$. Contradiction. This also handles possible overlaps of $\mathcal E$ and the spines, by selecting a spine occurrence for a member outside $\mathcal E$.

**2. A linear exceptional family.** Let $G\subseteq[n]$, and use
$$
j=|G\cap J|,\quad l=|G\cap H|,\quad
a=\min(T\setminus G),\quad b=\max(T\cap G).
$$
Allow $a=n+1$ and $b=m-1$ when the respective sets are empty. We designate the following sets as exceptional, whether or not they are already in $\mathcal F$:
- $G$ has at most one element outside $H$. There are at most $2^q(n-q+1)$ such sets.
- $b<q+K$, so $G\subseteq[q+K-1]$. There are at most $2^{q+K-1}$.
- $j\ge2$ and $a>n-K+1$. In this case all tail elements from $m$ through $n-K+1$ belong to $G$, so there are at most $2^{m+K-2}$ possibilities.
- $j=1$ and either $a=n+1$ or $b-a<K$. The all-tail case has at most $m-1$ possibilities. Otherwise, when $a\in T$, all tail elements below $a$ belong to $G$, and no tail element $>a+K-1$ belongs to $G$, even if $b<a$. Thus the choices outside a window of at most $K$ consecutive tail elements are fixed, yielding at most $(m-1)(n-m+1)2^K$ possibilities.

Call their union $\mathcal X$. It has $O_{m,s,K}(n)$ elements. For a nonexceptional $G\notin\mathcal F$, we have $b\in R$, $b\ge q+K$, and at least two elements in $G\cap R$. If its core size $l\le s-2$ and $s\ge2$, then $G\cap R\ne R$; otherwise $G=R\cup(G\cap H)\in\mathcal B_l$, contrary to $G\notin\mathcal F$.

We show that every such $G$ gives an induced copy of $P$ in $\mathcal F\cup\{G\}$.

**3. The spine windows and the shortest component.** If the shortest component is an $s$-chain $\mathcal C$ containing $G$ and all its other members are in $\mathcal E$, it suffices to find $t$, $m-1\le t\le n-K+1$, such that all members of $\mathcal C$ are incomparable with every member of every window
$$
D_u(t),D_u(t+1),\ldots,D_u(t+K-1)\quad(u\in J).
$$
These windows for distinct $u$ are mutually incomparable as explained already. Assign the $m-1$ required chain lengths $i_1,\ldots,i_{m-1}$ arbitrarily to the tags and take the corresponding numbers of (say first) members of each window. Together with $\mathcal C$ they induce exactly $P$. The key common witnesses in each case below are indicated explicitly. All shortest-chain inclusions are strict.

First take $s=1$; then $\mathcal C=\{G\}$ without fillers.
- If $j=0$ use $t=q=m-1$. Every spine window member contains its tag absent from $G$, and omits $b\in G$ since $b\ge q+K$.
- If $j=1$, use $t=a$. The nonexceptional conditions give $a\in T$, $b\ge a+K$, so every window member contains $a\notin G$ and omits $b\in G$.
- If $j\ge2$, use $t=a$. Here $a\le n-K+1$; every window member contains $a\notin G$, and has just one tag so misses at least one of the $\ge2$ tags in $G$.
In each case the two witnesses prove incomparability of $G$ with all chosen spine members.

Now let $s\ge2$. Use nested core subsets $A_i\subseteq G\cap H$ of size $i$ whenever needed; choices with specified tags are possible because those tags are present. Write $A_i(b)=A_i\cup\{b\}$. When $i\ge1$ and $i+1\le s$, the latter belongs to $\mathcal L_{i+1}$ since $b\in R$. Also, $A_i\in\mathcal L_i$ for $2\le i\le s$. If $l\le s-2$, use a chain of extended core subsets $E_l=G\cap H\subset E_{l+1}\subset\cdots\subset E_{s-2}$, with $|E_i|=i$, and write $B_i=R\cup E_i\in\mathcal B_i$. Then $G\subsetneq B_l$, by the preceding observation. Any specified core element absent from all $E_i$ will also be absent from every $B_i$.

**Case A: $j=0$.** Choose $t=q$, so the spine windows omit $b$ and each contains its own tag. Construct $\mathcal C$ as follows.
- If $l\ge s-1$, take
$$
A_1(b)\subset\cdots\subset A_{s-1}(b)\subset G.
$$
The final inclusion is strict, since $G$ has at least two elements of $R$. This has length $s$.
- If $l\le s-2$, take
$$
A_1(b)\subset\cdots\subset A_l(b)\subset G
\subset B_l\subset\cdots\subset B_{s-2}.
$$
The initial list is omitted when $l=0$. Choose $E_i$ wholly in $U$ (possible since $|U|=s-2$). The number of members is $l+1+(s-1-l)=s$. The inclusion into $G$ is strict because at least two elements of $G$ lie in $R$; the inclusion from $G$ is strict as before. In both subcases, every shortest-chain set contains $b$ and none has any tag. Thus the two witnesses are $b$ and the particular spine tag $u$.

**Case B: $j=1$, $l\ge s-1$.** Use $t=a$. The exceptions ensure $a\in T$, $b-a\ge K$, and so every window member includes $a$ and excludes $b$. Take
$$
A_1(b)\subset\cdots\subset A_{s-1}(b)\subset G,
$$
with $A_1$ the unique tag if desired. All these sets contain $b$ and omit $a$, since all are subsets of $G$. Strictness and length $s$ follow as in Case A. These are the two incomparable witnesses.

**Case C: $j=1$, $l\le s-2$.** Among the $s-2$ auxiliary core elements of $U$, at most $l-1\le s-3$ belong to $G$; choose some $a_0\in U\setminus G$. This case cannot occur for $s=2$. Take $t=q$, so any window contains $a_0$ and excludes $b$. Choose the extensions $E_i$ to avoid $a_0$; this is possible because $|H\setminus\{a_0\}|=q-1\ge s-2$, and the starting core does not contain $a_0$. Take
$$
A_1(b)\subset\cdots\subset A_l(b)\subset G
\subset B_l\subset\cdots\subset B_{s-2}.
$$
All members contain $b$ and omit $a_0$; they are incomparable with all spine window members by those two witnesses. They form a strict $s$-chain by the same count $l+1+(s-1-l)$.

**Case D: $j\ge2$, $l\ge s-1$.** Use $t=a\le n-K+1$. Every window member includes $a\notin G$, and has one tag only, whereas every shortest-component set will have at least two tags. If $s=2$, take $A_2\subsetneq G$ comprising two present tags, then $G$; the inclusion is strict because $G$ also contains at least two elements of $R$, and $A_2\in\mathcal L_2$. If $s\ge3$, choose $A_2$ to consist of two tags and successively extend among $G\cap H$, then take
$$
A_2\subset\cdots\subset A_{s-1}
\subset A_{s-1}(b)\subset G.
$$
The number is $(s-2)+1+1=s$. Strictness again uses the two elements of $G\cap R$. All members lie inside $G$, so omit $a$, and all contain the two chosen tags. These supply the requisite two-sided witnesses against each spine.

**Case E: $j\ge2$, $l\le s-2$.** In particular $s\ge4$. An auxiliary core element $a_0\in U\setminus G$ exists, since at most $l-2\le s-4$ of the $s-2$ such elements lie in $G$. Choose $t=q$. Choose core extensions $E_i$ avoiding $a_0$ as in Case C. Starting with two tags in $A_2$, take
$$
A_2\subset\cdots\subset A_l
\subset A_l(b)\subset G\subset B_l\subset\cdots\subset B_{s-2}.
$$
The number is $(l-1)+1+1+(s-1-l)=s$. All inclusions are strict: $b\notin H$, there is an element of $G\cap R$ distinct from $b$, and $G\ne B_l$. Every member contains both tags and omits $a_0$. Each spine window member contains $a_0$ and at most one of the tags. This proves incomparable witnesses in both directions.

The five cases are exhaustive. Each produces all $m$ components of $P$ with no cross comparisons, proving saturation upon adding $G$ to the starting family. All selected windows exist: for $t=q$ use $n\ge q+K+s+1$; for $j=1,t=a$ use $a+K-1<b\le n$; for $j\ge2,t=a$ use $a\le n-K+1$. We do not need to prescribe the locations of the longer component lengths beyond the requirement that each is at most $K$.

**4. Greedy completion.** Starting with the induced $P$-free family $\mathcal F$, extend it to an inclusion-maximal induced $P$-free family $\mathcal F'$. This is possible in the finite ground lattice. No $G\notin\mathcal F\cup\mathcal X$ belongs to a $P$-free extension of $\mathcal F$, since $\mathcal F\cup\{G\}$ already contains $P$. Thus $\mathcal F'\subseteq \mathcal F\cup\mathcal X$, so its size is $O_{m,s,K}(n)$. Maximality says precisely that it is induced $P$-saturated. This completes the proof, with one constant independent of all $n\ge1$. This greedy completion argument is the observation of Ji, Patkós and Yue immediately before their Section 2.

## Related Work

The source's equal-length theorem already supplies the low and high families, the use of witnesses in different chains, and the final greedy completion ([Ji–Patkós–Yue 2026, Section 2.1 and the preceding remarks](https://arxiv.org/pdf/2505.23128v1#page=2)). The additional ingredient here is to use the shortest required length for the fillers and full prefix spines for all the other chains. The one-tag case reduces to a gap condition, with at most a linear number of exceptions. This makes the longer chain lengths independent of the filler height and yields the full inequality for arbitrary mixed lengths.

Keszegh et al. ([Keszegh et al. 2021, Theorem 3.8](https://doi.org/10.1016/j.jcta.2021.105497)) give a constant upper bound for unions with a unique longest chain; their Proposition 3.9 and Theorem 3.11 give $n+2\le\operatorname{sat}^*(n,2C_2)\le2n$. Martin and Veldt ([Martin–Veldt 2024](https://arxiv.org/abs/2408.14648)) refine the $2C_2$ bounds. Thus the linear rate cannot be improved uniformly over this class. For individual chain posets, stronger constant bounds are classical, with improved estimates in ([Martin–Veldt 2025](https://doi.org/10.37236/12910)). The general polynomial upper bound of Bastide et al. ([Bastide et al. 2025](https://doi.org/10.1016/j.ejc.2024.103970)) does not give the present linear conclusion. The recent survey by Axenovich, Martin and Patkós ([Axenovich–Martin–Patkós 2026](https://doi.org/10.1017/9781009766012.003)) provides broader context for extremal poset theory.

Ivan and Jaffe ([Ivan–Jaffe 2026](https://arxiv.org/abs/2509.10294)) study linear sums in which all elements of one summand are above those of another; this is a different operation from the incomparable union considered here. Their subsequent example of a five-point poset with induced saturation of order $\sqrt n$ ([Ivan–Jaffe 2026](https://arxiv.org/abs/2612.44961)) disproves the universal bounded-versus-linear dichotomy. The hypergrid results of Çiçeksiz et al. ([Çiçeksiz et al. 2026](https://arxiv.org/abs/2604.12641)) extend the bounded-versus-square-root lower-bound dichotomy to products of longer chains, and explicitly discuss the separate boundedness conjecture for unequal incomparable chains. We do not settle the stronger Conjecture 1.2 of Ji, Patkós and Yue, nor claim a bound for arbitrary posets.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical arguments, the relevant prior work and the stated scope.
