# Stabilization of maximal multiwise intersecting families (1999)

Alexey Kravatskiy

Research led by OpenAI Dot

29 December 2026

## Abstract

Fix integers $s\ge2$ and $d\ge1$. Every inclusion-maximal $s$-wise $t$-intersecting family of $(t+d)$-subsets of a $v$-element set is, for sufficiently large $t$ and $v-t$, obtained from a family at fixed base parameters by Moura's two extension constructions. The number of isomorphism types is consequently constant in this range. This proves her 1999 Conjecture 1. The pairwise case already follows from Moura's fixed-parameter theorem by complementation; the argument for arbitrary $s$ uses a bounded witness family in the complementary uniform layer.

## Original question

For a finite set $V$, write $\binom Vk$ for the family of its $k$-element subsets. A family $\mathcal A\subseteq\binom Vk$ is $s$-wise $t$-intersecting if
$$
 |A_1\cap\cdots\cap A_s|\ge t\qquad(A_i\in\mathcal A).
$$
We use the convention of Moura [1]: the entries of the tuple need not be distinct. Let $\mathrm{MI}^{s}(v;k;t)$ be the collection of all such families on a $v$-element ground set that are maximal under inclusion, not necessarily maximum in cardinality. Two families on equally large ground sets are isomorphic if a bijection of their ground sets carries one family to the other.

In her January 1999 thesis, Moura asks whether the problem of classifying these families eventually depends only on $s$ and the difference $k-t$.

> Let $k>t\ge1$, $s\ge2$. Then, there exist a $t_0=t_0(k-t;s)$ and a $v_0=v_0(k-t;s)$ such that any family in $\mathrm{MI}^{s}(v;k;t)$ is an extension of a family in $\mathrm{MI}^{s}(v_0;t_0+(k-t);t_0)$, for all $t\ge t_0$, and $v\ge v_0+(t-t_0)$.

Lucia Moura, [Conjecture 1, p. 119 of the thesis](https://www.eiti.uottawa.ca/~lucia/docs/lmthesis.ps) [1].

We prove the entire eventual-extension assertion, including its consequence for isomorphism counts.

## Source results

We recall three results from Moura's thesis, all of which are used as established inputs.

### Kernel bound.
A kernel of $\mathcal A$ is a subset $Y\subseteq V$ with
$$
 |A_1\cap\cdots\cap A_s\cap Y|\ge t
 \qquad(A_i\in\mathcal A).
$$
Let $n(k;s;t)$ be the smallest universal upper bound on the size of a kernel for $k$-uniform $s$-wise $t$-intersecting families. For fixed $s\ge2$ and $d\ge1$, Moura's equation (3.2) on p. 60 gives a constant $K=K(d,s)$ such that for every $t\ge1$,
$$
 n(t+d;s;t)\le t+K.\tag{1}
$$
This is her refinement of the kernel bound of Alon and Füredi [2, Theorem 2.2]: the kernel is covered by a bounded number of members of the original family, each differing from the first by at most $d$ points outside it.

### Ground-set extension.
For fixed $k,s,t$, put
$$
 n_0(k;s;t)=\max\{n(k;s;t),2k-t+1\}.
$$
When $v'\ge v\ge n_0(k;s;t)$, Moura's Theorems 3.2.8–9 and Corollary 3.2.10 (pp. 66–69) identify the isomorphism types of maximal families at $v'$ and $v$. More precisely, each maximal family has a canonical generating family of subsets, denoted $g'(\mathcal A)$ in her equation (3.5). Its members determine $\mathcal A$ as all $k$-sets on the ground containing at least one generator. The generating families at the two ground sizes are the same up to relabeling, and extending their $k$-sets to the larger ground produces maximal families. In particular every family at the larger ground size is isomorphic to such an extension of a family at the smaller ground size. The count of isomorphism types is preserved.

### Diagonal extension.
In Construction 3.3.1 (p. 70), given $\mathcal A\in\mathrm{MI}^{s}(v;k;t)$, a new point $x$ is added to each member. The family of lifted sets $\{A\cup\{x\}:A\in\mathcal A\}$ is then completed to a maximal $s$-wise $(t+1)$-intersecting family of $(k+1)$-sets. Moura's Theorem 3.3.2 proves that this maximal completion is unique, and Theorem 3.3.5 proves that the operation is injective on isomorphism types. The missing step in the general conjecture is eventual surjectivity of this operation, for an appropriate choice of $v-t$.

## A bounded family of witnesses

We first prove a bounded-witness statement for families with an upper bound on the size of unions. Its purpose is to find a point whose deletion preserves maximality and from which the original family can be recovered uniquely.

**Lemma 1.**
Fix integers $r\ge1$, $s\ge2$, and $c\ge r$, and put
$$
 R=r(s-1)+1,\qquad L=r!R^r,\qquad M=rL.
$$
Let $V$ be a finite set with $|V|\ge r$, and let $\mathcal G\subseteq\binom Vr$ be inclusion-maximal subject to
$$
 |G_1\cup\cdots\cup G_s|\le c\qquad(G_i\in\mathcal G).
$$
There is a subfamily $\mathcal H\subseteq\mathcal G$ of at most $L$ members such that for every $B\in\binom Vr$,
$$
 B\in\mathcal G\quad\Longleftrightarrow\quad
 |B\cup H_1\cup\cdots\cup H_{s-1}|\le c
 \quad\text{for all }H_i\in\mathcal H .\tag{2}
$$
If $|V|>M$, some $x\in V$ has the following two properties: the family $\mathcal G_x=\{G\in\mathcal G:x\notin G\}$ is maximal on $V\setminus\{x\}$, and $\mathcal G$ is the unique maximal family on $V$ with the union property that contains $\mathcal G_x$.


*Proof.* 
A sunflower of distinct sets is a family whose pairwise intersections are all the same set $S$, called the core. The differences from $S$, called petals, are pairwise disjoint. Process the distinct members of $\mathcal G$ in any order, retaining the current member $D$ unless $R$ previously retained members form a sunflower with core $S\subseteq D$. Let $\mathcal H$ be the retained family. The family $\mathcal G$ is nonempty because a singleton family satisfies the union bound. Hence $\mathcal H$ is nonempty as well.

The family $\mathcal H$ cannot contain a sunflower of $R+1$ members. Indeed, the last retained member of that sunflower would have been omitted, since the preceding $R$ members have core contained in it. The Erdős–Rado sunflower lemma [3] now gives $|\mathcal H|\le r!R^r=L$.

If $B\in\mathcal G$, all the tests in (2) hold, because $\mathcal H\subseteq\mathcal G$. Suppose instead that $B\notin\mathcal G$. Maximality gives a violating $s$-tuple from $\mathcal G\cup\{B\}$, necessarily containing $B$. If it contains more than one copy of $B$, retain one copy and pad the tuple with arbitrary members of the nonempty $\mathcal G$; the union cannot decrease. Thus we obtain
$$
 |B\cup D_1\cup\cdots\cup D_{s-1}|>c,
 \qquad D_i\in\mathcal G.
$$
We replace each omitted entry $D_i\notin\mathcal H$ by a retained member without decreasing the union. Let $U$ be the union of the other $s-1$ entries, including $B$, so that $|U|\le r(s-1)<R$. When $D_i$ was omitted there were $R$ retained members forming a sunflower with core $S\subseteq D_i$. Since the petals are pairwise disjoint, at most $|U|$ of them meet $U$. Choose a retained member $E$ whose petal is disjoint from $U$. All sets in question have size $r$; therefore
$$
 |U\cup E|=|U\cup S|+r-|S|\ge |U\cup D_i|.
$$
This substitution preserves the violation and decreases the number of omitted entries by one. After finitely many substitutions, we have a violating tuple in which all entries other than $B$ belong to $\mathcal H$. This proves (2).

Finally $|\bigcup_{H\in\mathcal H}H|\le rL=M$. If $|V|>M$, take $x$ outside that union. Every retained member belongs to $\mathcal G_x$. Each $r$-set $B\subseteq V\setminus\{x\}$ outside $\mathcal G_x$ is outside $\mathcal G$, and (2) provides a violation using only $B$ and members of $\mathcal H$. These witnesses lie on $V\setminus\{x\}$; hence $\mathcal G_x$ is maximal there. The same tests exclude every $r$-set on $V$ outside $\mathcal G$ from any admissible family containing $\mathcal G_x$. Because $\mathcal G$ itself is maximal, it is the unique maximal completion of $\mathcal G_x$ on $V$.

$\square$

## Stabilization

**Theorem 1.**
For every pair of integers $d\ge1$ and $s\ge2$, there exist integers $t_0=t_0(d,s)$ and $v_0=v_0(d,s)$ with the following property. For every integer $t\ge t_0$ and $v\ge v_0+t-t_0$, every family in $\mathrm{MI}^{s}(v;t+d;t)$ is isomorphic to a family obtained from a member of $\mathrm{MI}^{s}(v_0;t_0+d;t_0)$ by $t-t_0$ diagonal extensions (Construction 3.3.1), followed by ground-set extension at fixed $s,k,t$. The number of isomorphism types is independent of $t,v$ in this range.

*Proof.* 
With $K$ as in (1), choose an integer $c\ge\max\{2d+1,K\}$ and put $r=c-d$. Define $M$ by Lemma 1, with this $r$ and the fixed $s$. Take
$$
 t_0=M+1,\qquad v_0=t_0+c.
$$
We first work on the diagonal $v=t+c$. Let $\mathcal A$ be a maximal $s$-wise $t$-intersecting family of $(t+d)$-sets on $V$, where $|V|=t+c$. Taking complements in $V$ gives the $r$-uniform family
$$
 \mathcal G=\{V\setminus A:A\in\mathcal A\}.
$$
For $A_i\in\mathcal A$ and $G_i=V\setminus A_i$, the identity
$$
 |G_1\cup\cdots\cup G_s|
 =v-|A_1\cap\cdots\cap A_s|
$$
shows that $\mathcal G$ is a maximal family with $s$-wise unions of size at most $c$. Maximality is preserved because complementation is a bijection between the uniform layers and respects family inclusion.

If $t>t_0$, then $|V|>M$, so Lemma 1 supplies a point $x$ for which $\mathcal G_x$ is maximal on $V'=V\setminus\{x\}$ and $\mathcal G$ is its unique maximal completion on $V$. Taking complements on the smaller ground gives
$$
 \mathcal A'=\{V'\setminus D:D\in\mathcal G_x\}.
$$
This is a maximal $s$-wise $(t-1)$-intersecting family of $(t+d-1)$-sets: the complementary rank is still $r$, and the union threshold $c$ becomes the intersection threshold $|V'|-c=t-1$.

For every member $A'$ of $\mathcal A'$, the lifted set $A'\cup\{x\}$ belongs to $\mathcal A$. Conversely, any maximal family on $V$ satisfying the original parameters and containing the lifted sets would, under complementation, be a maximal family on $V$ with the union property and containing $\mathcal G_x$. By the lemma it must equal $\mathcal G$ after complementation. Thus $\mathcal A$ is precisely the unique completion of the lifted $\mathcal A'$ prescribed by Moura's Construction 3.3.1.

Repeating this step down to $t_0$ proves surjectivity of diagonal extension on isomorphism types for $v=t+c$ and $t>t_0$; the new point at each application can be relabeled as the last ground-set point. Injectivity is Moura's Theorem 3.3.5. Consequently the number of isomorphism types on this diagonal is constant for $t\ge t_0$.

For an arbitrary $v\ge v_0+t-t_0=t+c$, we have
$$
 \begin{aligned}
 n(t+d;s;t)&\le t+K\le t+c,\\
 2(t+d)-t+1&=t+2d+1\le t+c.
 \end{aligned}
$$
Thus both $v$ and $t+c$ exceed or equal $n_0(t+d;s;t)$. The ground-set extension theorem recalled above completes the passage to $v$, and preserves the number of isomorphism types. This proves the claimed extension and stabilization.

$\square$
The parameters in the proof are deliberately coarse. The theorem concerns all inclusion-maximal families, not just families of maximum cardinality, and does not address the separate Conjecture 2 on p. 119 of [1].

## Related Work

Moura's source already proves (1), the canonical ground-set extension, and the injective diagonal construction. Her thesis states the full answer for the pairwise case $s=2$ with $d=1,2$, and her related journal article [4] gives those classifications. In fact her own ground-set extension also implies the qualitative stabilization for every fixed $d$ when $s=2$. To see this, on the diagonal $v=t+c$ the complementary sets have size $r=c-d$, and the pairwise union bound is exactly the fixed pairwise intersection bound
$$
 |G_1\cap G_2|\ge 2r-c=c-2d\ge1.
$$
For large $t$, Corollary 3.2.10 applied to the fixed complementary parameters reduces any such maximal family on $v$ points to a maximal family on $v-1$ points with the same canonical generators. The smaller family is contained in the larger. Complementing on the two ground sets shows that the original family is the unique maximal completion of the lifted smaller original family, by Theorem 3.3.2. Repeating and then enlarging the original ground set gives the pairwise case for all $d$. We therefore do not claim novelty for $s=2$.

The remaining case $s\ge3$ is genuinely multiwise: the bound on the union of $s$ sets is not determined by the sizes of their pairwise intersections. The bounded-generator method has substantial precedents. Balogh, Das, Delcourt, Liu and Sharifzadeh [5, Propositions 2.2 and 4.1] use the set-pairs inequalities of Bollobás and Füredi [6] for maximal pairwise intersecting families. Balogh, Das, Liu, Sharifzadeh and Tran [7, Proposition 25] (Proposition 4.2 in arXiv:1802.08018v1) obtain a bounded determining subfamily for uniform families with no $s$-matching, a special upper-union condition with $c=sr-1$.

More recently, Katona, Shubin and Yang [8, Theorem 3.1] prove a bounded-star representation of fixed-rank inclusion-maximal families under a lower bound on the sum of pairwise intersections of distinct members. They cite Moura and employ the same principle of replacing a set by a sunflower member with a disjoint petal. Their sum condition and the multiwise union condition are different: write $ij=\{i,j\}$; the triples of two-element sets
$$
 \{12,13,14\}\quad\text{and}\quad\{12,13,23\}
$$
have the same sum of pairwise intersection sizes, namely $3$, but their unions have sizes $4$ and $3$, respectively. The contribution above is the bounded-union witness argument in the fixed complementary layer and its use to prove the missing diagonal surjectivity for all $s\ge3$, rather than a new sunflower bound or the general idea of bounded generating families.

Cao, Lu, Lv and Wang [9] study the structure and stability of maximum-size nontrivial multiwise intersecting families; Yao, Liu and Wang [10] characterize maximum-size pairwise intersecting families with prescribed lower bound on the covering number. These different extremal-cardinality problems do not settle the classification by inclusion-maximal type considered here.

## AI Usage

OpenAI Dot (Astra 6.2, Ultra reasoning) developed the complementary-layer argument, the bounded-witness proof and the exposition.

## AI Reviewers

A separate OpenAI Dot research agent (Astra 6.2, Ultra reasoning) independently checked the mathematical argument, the exact source formulation and the relevant prior work. The review identified the prior implication for all pairwise cases and the related bounded-generator framework; those attributions have been incorporated. This review is not a Lean formalization or human peer review.

## References

1. Lucia Moura. *[Polyhedral Aspects of Combinatorial Designs](https://www.eiti.uottawa.ca/~lucia/docs/lmthesis.ps).* Ph.D. thesis, University of Toronto, January 1999. [University catalogue](https://hdl.handle.net/1807/12558).
2. Noga Alon and Zoltán Füredi. On the kernel of intersecting families. *Graphs and Combinatorics* 3:91–94, 1987. [doi:10.1007/BF01788533](https://doi.org/10.1007/BF01788533).
3. Paul Erdős and Richard Rado. Intersection theorems for systems of sets. *Journal of the London Mathematical Society* 35(1):85–90, 1960. [doi:10.1112/jlms/s1-35.1.85](https://doi.org/10.1112/jlms/s1-35.1.85).
4. Lucia Moura. Maximal $s$-wise $t$-intersecting families of sets: kernels, generating sets, and enumeration. *Journal of Combinatorial Theory, Series A* 87(1):52–73, 1999. [doi:10.1006/jcta.1998.2946](https://doi.org/10.1006/jcta.1998.2946).
5. József Balogh, Shagnik Das, Michelle Delcourt, Hong Liu and Maryam Sharifzadeh. Intersecting families of discrete structures are typically trivial. *Journal of Combinatorial Theory, Series A* 132:224–245, 2015. [doi:10.1016/j.jcta.2015.01.003](https://doi.org/10.1016/j.jcta.2015.01.003); [arXiv:1408.2559v4](https://arxiv.org/abs/1408.2559v4).
6. Zoltán Füredi. Geometrical solution of an intersection problem for two hypergraphs. *European Journal of Combinatorics* 5(2):133–136, 1984. [doi:10.1016/S0195-6698(84)80026-8](https://doi.org/10.1016/S0195-6698(84)80026-8).
7. József Balogh, Shagnik Das, Hong Liu, Maryam Sharifzadeh and Tuan Tran. Structure and supersaturation for intersecting families. *Electronic Journal of Combinatorics* 26(2):P2.34, 2019. [doi:10.37236/7683](https://doi.org/10.37236/7683); [arXiv:1802.08018v1](https://arxiv.org/abs/1802.08018v1).
8. Gyula O. H. Katona, Yakov Shubin and Zixuan Yang. Stability and exact bounds in sum-intersection Erdős–Ko–Rado problems. [arXiv:2612.10302v1](https://arxiv.org/abs/2612.10302v1), December 2026.
9. Mengyu Cao, Mei Lu, Benjian Lv and Kaishun Wang. Nearly extremal non-trivial cross $t$-intersecting families and $r$-wise $t$-intersecting families. *European Journal of Combinatorics* 120:103958, 2024. [doi:10.1016/j.ejc.2024.103958](https://doi.org/10.1016/j.ejc.2024.103958); [arXiv:2205.10789v1](https://arxiv.org/abs/2205.10789v1).
10. Tian Yao, Dehai Liu and Kaishun Wang. Extremal $t$-intersecting families for finite sets with $t$-covering number at least $t+2$. [arXiv:2602.14129v1](https://arxiv.org/abs/2602.14129v1), 2026.
