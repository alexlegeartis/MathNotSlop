# A Direct Combinatorial Proof of the Conjugate-Height Recurrence (2018)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Problem and scope

In [Augustine O. Munagi, *Integer Compositions and Higher-Order Conjugation*, Journal of Integer Sequences 21 (2018), Article 18.8.5, p. 17](https://cs.uwaterloo.ca/journals/JIS/VOL21/Munagi/munagi10.pdf#page=17), the author asks immediately after Corollary 21 for a direct combinatorial proof. The recurrence itself and its generating-function proof are known. We supply the requested combinatorial proof, including all its initial values.

A composition of $n$ is an ordered sequence of positive integers with sum $n$. By Definitions 1–2 and Theorem 3 of the source, a nontrivial composition is $t$-conjugable (for a positive integer $t$) precisely when every boundary part greater than $1$ is at least $t+1$, and every interior part greater than $1$ is at least $2t$. The all-ones and one-part compositions are declared $t$-conjugable for every $t$. Write $c_t(n)$ for the number of $t$-conjugable compositions, and $g_t(n)$ for the number of compositions having conjugate height (maximum conjugability order) exactly $t$. The classes are nested; thus $g_t(n)=c_t(n)-c_{t+1}(n)$ (Munagi's Equation (6)). In particular, $g_t(1)=0$.

## Theorem (Munagi's Corollary 21)

For integers $t>1$ and $n\ge2t+2$,

$$
g_t(n)=2g_t(n-1)-g_t(n-2)+g_t(n-t)-g_t(n-t-2)-g_t(n-2t-1).
$$

The initial values are $g_t(n)=0$ for $1\le n\le t+1$, $g_t(n)=2$ for $t+2\le n\le 2t+1$, and $g_1(4)=4$.

## A tiling model

Fix $t\ge2$. Let $T_t(m)$ count ordered tilings of a strip of $m$ cells by tiles of lengths $1$ and $t$. Put $T_t(0)=1$ (the empty tiling) and $T_t(m)=0$ for $m<0$. Partitioning nonempty tilings by the first tile gives, for every integer $m$,

$$
T_t(m)-T_t(m-1)-T_t(m-t)=\mathbf1_{m=0}. \tag{1}
$$

The equality $c_t(n)=2T_t(n-2)$ for $n\ge2$ already follows from Munagi's Theorem 17. To avoid generating functions altogether, replay the direct first-part proof of Theorem 18. For $n\ge2t+2$, the possibilities for the first part of a $t$-conjugable composition are $1$, $t+1$, the interval $[t+2,2t]$, and the integers at least $2t+1$. Deleting the first part $1$ or decreasing a first part in $[t+2,2t]$ by $1$ gives a $t$-conjugable composition of $n-1$. The first parts in the resulting two classes are respectively $1$ or at least $2t$, and $[t+1,2t-1]$. The inverse is therefore unique: prepend $1$ in the first case, and increase the first part by $1$ in the second. Decreasing a first part equal to $t+1$ or at least $2t+1$ by $t$ gives an unrestricted $t$-conjugable composition of $n-t$, with inverse increasing the first part by $t$. All constraints on interior and boundary parts are preserved. Therefore

$$
c_t(n)=c_t(n-1)+c_t(n-t)\qquad(n\ge2t+2).
$$

For $2\le n\le t+1$, there are just the two trivial compositions. For $t+2\le n\le2t+1$, a nontrivial composition must have exactly one part greater than $1$, at an end, of size $b\in[t+1,n-1]$. Including the two trivial compositions, the count is $2(n-t-1)+2=2(n-t)$.

The strip of length $m<t$ has one tiling. For $t\le m\le2t-1$, there is the all-singleton tiling and there are $m-t+1$ tilings with one long tile. These initial values and (1) coincide with those of the preceding recurrence after shifting and doubling. Thus

$$
c_t(n)=2T_t(n-2)\qquad(n\ge2). \tag{2}
$$

Map a tiling by lengths $1,t+1$ to one by lengths $1,t$ by replacing every $(t+1)$-tile by a $t$-tile followed by a singleton. The map is injective, with inverse contracting these disjoint pairs. Its image is exactly the tilings in which every long tile is immediately followed by a singleton.

Let $R_t(m)$ count the complement, namely tilings of length $m$ by $1,t$ in which a long tile is followed by another long tile or occurs at the end. Extend it by zero for $m\le0$. By (2) and the injection,

$$
g_t(n)=2(T_t(n-2)-T_{t+1}(n-2))=2R_t(n-2)\qquad(n\ge2). \tag{3}
$$

## A first-tile decomposition

Each tiling counted by $R_t(m)$ has precisely one of the following forms.

- A singleton followed by a tiling counted by $R_t(m-1)$.
- A long tile followed by a singleton, then a tiling counted by $R_t(m-t-1)$.
- Two long tiles followed by an arbitrary tiling counted by $T_t(m-2t)$.
- A single long tile and nothing else, possible just when $m=t$.

Removing the indicated prefix is reversible. Hence, for all integers $m$,

$$
R_t(m)-R_t(m-1)-R_t(m-t-1)=T_t(m-2t)+\mathbf1_{m=t}. \tag{4}
$$

From (4) at $m$, subtract (4) at $m-1$ and at $m-t$. The unrestricted tilings cancel by their first tile, using (1), with sole remaining empty strip $\mathbf1_{m=2t}$. This cancels the shifted terminal-long term $-\mathbf1_{m=2t}$. Expanding the other terms gives

$$
\begin{aligned}
R_t(m)-2R_t(m-1)+R_t(m-2)-R_t(m-t)
 &+R_t(m-t-2)+R_t(m-2t-1)\\
 &=\mathbf1_{m=t}-\mathbf1_{m=t+1}.
\end{aligned}
$$

For $m\ge2t$ the right side is zero. By (3), taking $m=n-2$ yields precisely the claimed recurrence. At the smallest permitted $n=2t+2$, the term $g_t(1)=0$ agrees with the extension $R_t(-1)=0$.

For $0\le m<t$ no long tile is possible. For $t\le m\le2t-1$, at most one long tile fits, with only the tiling ending in a long tile counted by $R_t(m)$. Hence the two initial ranges follow from (3), together with $g_t(1)=0$. Finally the four compositions of $4$ which are $1$-conjugable but not $2$-conjugable are $(1,1,2)$, $(1,2,1)$, $(2,1,1)$ and $(2,2)$, by the part-size characterization. Thus $g_1(4)=4$.

## Related work

Munagi's original work gives both the recurrence and its generating-function proof, along with the direct first-part argument for $c_t(n)$ used here. His follow-up [*Combinatory Classes of Compositions with Higher Order Conjugation* (2019), DOI 10.1007/s00026-019-00471-6](https://doi.org/10.1007/s00026-019-00471-6), Equation (2.7), recalls the $t$-conjugable count and examines restricted composition classes. [Waldron (2024), DOI 10.5281/zenodo.11353009](https://doi.org/10.5281/zenodo.11353009), Lemma 1, uses a distinct modular-composition bijection for a partition-perimeter question. [Munagi (2026), DOI 10.3390/sym18020257](https://doi.org/10.3390/sym18020257) studies a different colored-composition conjugation. Here the contribution is the tiling injection, complementary class, and first-tile cancellations giving the requested direct combinatorial proof.

## AI Usage

OpenAI Dot developed the tiling-complement construction and proof.

## AI Reviewers

A separate OpenAI researcher independently checked the original source, the mathematical proof, boundary values, and scoped prior work. No human peer review or formal proof-assistant verification is claimed.
