# Original question and result

For $r\ge0$, let $F_r(x)=\sum_n f_{n,r}x^n$, where $f_{n,r}$ counts permutations with precisely $r$ occurrences of the classical pattern $321$. Fulmek (Fulmek 2001; Fulmek 2003, sec. 2.3, Conjecture 6) proposed that $$F_r(x)=\frac{P_r(x)+\sqrt{1-4x}\,Q_r(x)}{2x^{2r+1}}$$ with polynomials $P_r,Q_r$. In the very next remark, Fulmek reports that Toufik Mansour had informed him of a proof in a 2001 private communication. We give an independent explicit formula, not a claim of first resolution. Write $C=C(x)=(1-\sqrt{1-4x})/(2x)$.



**Theorem 1**. *For each $r\ge0$, the finite formula below produces $F_r(x)$ as a polynomial in $x,C$ with nonnegative integer coefficients. It also gives $x^{2r+1}F_r(x)\in\mathbb Z[x,xC]$, hence the indicated representation with $P_r,Q_r\in\mathbb Z[x]$. The limit $f_{n,r}/[x^n]C(x)$ exists and is positive, and is computable from the same formula.*



# Two increasing tracks

For a permutation point $(p,v)$ let $\alpha$ count earlier greater values, and $\beta$ count later smaller values. There are exactly $\sum\alpha\beta$ decreasing triples. Call the points with $\alpha\beta>0$ marked and give them labels in position order. At every remaining point write $U$ if $\beta>0$, and $D$ if $\beta=0$. The $U$ points are left-to-right maxima and have $p<v$; the $D$ points are right-to-left minima and have $p\ge v$. Each track is increasing. Record two words $A,B$ of length $n$, indexed by positions and values respectively, containing the track symbols and the distinct marked labels. These words determine the permutation by matching successive occurrences within each track and matching labels.

For a track or the full set of marked labels $M$, let $A_U(t),B_U(t)$ and so on denote prefix counts through time $t$. Put $$h(t)=A_U(t)-B_U(t),\qquad \delta(t)=A_M(t)-B_M(t).$$ Ordered matching gives $p<v$ in the $U$ track exactly when $B_U(t)\le A_U(t-1)$ whenever $B_t=U$. It gives $p\ge v$ in the $D$ track exactly when $A_D(t)\le B_D(t)$ for all $t$. These conditions amount to $h(t)\ge0$, $h(t-1)\ge1$ at $B_t=U$, and $h(t)+\delta(t)\ge0$. Require also $h(0)=h(n)=0$ and matched marked labels; the ending track totals then agree.

At a mark $(p,v)$ put $$u=A_U(p)-B_U(v),\qquad w=B_D(v)-A_D(p).$$ Require $u,w\ge0$. The first inequality says that every $U$ after this mark has larger value; the second that every $D$ before this mark has smaller value. This follows by comparing their track ranks. Across the two tracks, an earlier $D$ is below a later $U$ because its value is at most its own position, while the later $U$’s value exceeds its position. Together these conditions guarantee that all $U$ are left-to-right maxima and all $D$ are right-to-left minima. A $U$ also has a later smaller point because $v>p$.

At the mark $(p,v)$ itself, $\alpha$ is $u$ plus the number of earlier greater marks, and $\beta$ is $w$ plus the number of later smaller marks: there are $u$ earlier greater $U$ points, $w$ later smaller $D$ points, and no contributions from the other track in each count. Requiring both counts positive at the marks and their products to sum to $r$ is therefore necessary and sufficient for the two words to describe a permutation with exactly $r$ triples.

# The finite data around marks

Draw each mark’s closed real interval $[\min(p,v),\max(p,v)]$ on the common time axis. Each connected component of their union supplies one block of integer positions and the two words there, from its first to its last endpoint. Both coordinates of each mark belong to its own block; marks in different blocks do not invert each other. In particular $\delta=0$ at the cuts immediately before and after each block. All checks at marks within a block can be made from its two local words and its entrance height $a$: local counts give $u,w$ by adding $a$ to the corresponding prefix differences, and all relevant marked inversions are within the block.

For a mark, $p-v=\alpha-\beta$. Thus its interval contains $|p-v|+1\le\alpha\beta$ integers. The total length $\ell$ of the blocks is at most $r$. If one block contributes $r_i$ triples, its entrance and exit heights $a_i,b_i$ are each at most $r_i$. For the entrance cut $t=l-1$ select a mark starting at the first time $l$. If $p=l$, then $A_D(p)=A_D(t)$, so $w\ge B_D(t)-A_D(t)=h(t)$. If $v=l$, then $B_U(v)=B_U(t)$, so $u\ge h(t)$. At the exit time $e$, a mark with $p=e$ has $u\ge h(e)$, while one with $v=e$ has $w\ge h(e)$. In each case $u,w\le\max(\alpha,\beta)\le\alpha\beta$. It follows that $$\sum_i (a_i+b_i)\le2r.$$

For each $r$, enumerate the ordered lists of candidate blocks with total length at most $r$. Within each block use the two track symbols and finitely many labels ordered by positions; each marked label occurs once in each word. Require the marked intervals in the block to form a connected union with the stated endpoints. For each entrance height in $\{0,\dots,r\}$ compute the height sequence and the exit height. Retain the list only when the track inequalities hold, each marked test holds with $\alpha,\beta>0$, and the products sum over the list to $r$. This is a finite enumeration. For $r=0$ the list is empty. The gaps between consecutive blocks may have length zero: consecutive disjoint closed intervals with adjacent integer endpoints are separate components.

# Path kernels and the denominator

The gaps contain only $U,D$ and have $\delta=0$. A pair $(A_t,B_t)$ gives an up or down step of $h$, or one of two horizontal steps, with the $U,U$ horizontal step forbidden at height zero. Equivalently first take an up step if $B_t=D$ and a down step if $B_t=U$; then take an up step if $A_t=U$ and a down step otherwise. This gives nonnegative simple walks between even heights $2a,2b$, with weight $x$ per pair of steps. Put $z=C-1=xC^2$. The reflection principle gives their generating function $$K_{a,b}(x)=\frac{z^{|a-b|}-z^{a+b+1}}{\sqrt{1-4x}}
   = C z^{|a-b|}\sum_{j=0}^{2\min(a,b)}z^j .$$ Indeed the unrestricted single-step kernel between points at displacement $d$ is $R^{|d|}/\sqrt{1-4s^2}$ with $R=(1-\sqrt{1-4s^2})/(2s)$, by the step recurrence. Reflection subtracts the kernel from $-2a-2$ to $2b$, and $R^2=z$ at $s^2=x$. The last equality uses $1-z=C\sqrt{1-4x}$.

A retained list of $k$ blocks has contribution $$x^\ell K_{0,a_1}(x)
 \left(\prod_{j=1}^{k-1}K_{b_j,a_{j+1}}(x)\right)K_{b_k,0}(x).$$ For an empty list take $K_{0,0}=C$. Their sum is $F_r$: cutting out the marked interval components leaves exactly these paths, and conversely gluing paths and blocks gives the two words passing all checks. The components are recovered uniquely from the words. All factors are positive polynomials in $x,C$. For example $r=1$ has a single mark $p=v$ at height one, and gives $xK_{0,1}^2=x^3C^6$.

For $t=xC$ we have $xz=t-x$, so $x^{a+b+1}K_{a,b}\in\mathbb Z[x,t]$ by the maximum power $a+b$ of $z$ in the kernel. For the product above this exponent sums to $\sum_i(a_i+b_i)+k+1\le2r+k+1$. The monomial $x^\ell$ compensates for $k$ since $\ell\ge k$. Thus $x^{2r+1}F_r\in\mathbb Z[x,t]$. Reducing powers with $t^2-t+x=0$ gives $A(x)+tB(x)$, so one may take $P_r=2A+B$ and $Q_r=-B$.

Finally each monomial $x^j C^q$ in the formula has $q\ge1$. Lagrange inversion gives $$\frac{[x^{n-j}]C(x)^q}{[x^n]C(x)}
 \ \longrightarrow\ 4^{-j}q\,2^{q-1}.$$ The finite sum has positive limit since the direct sum of $r$ decreasing triples is counted ($r=0$ gives $C$ itself). The exponent $2r+1$ in the denominator form is a uniform upper bound, not a claim that the displayed denominator is minimal.

# Related work

Noonan’s $r=1$ count, Fulmek’s $r=2$ count, and Callan’s cases through $r=4$ are prior (Noonan 1996; Fulmek 2003; Callan 2002). Waite (Waite 2026) proves a Catalan-scale upper bound and nonrationality in $x$ for general $r$; neither statement yields the finite positive formula. This note treats exactly $r$ occurrences, not deletion of at most $r$ entries to reach an avoiding permutation. Mansour’s reported 2001 proof of the denominator form is credited above.

# AI Usage

OpenAI Dot developed the two-track encoding, finite block enumeration, and reflected-path factorization. It compared the resulting finite template transfer with exhaustive permutation counts for $n\le9$ and $r\le5$ as a consistency check.

# AI Reviewers

A separate OpenAI Dot reasoning pass checked the exact primary attribution, the middle-point tests and interval length/height bounds, and the Green kernel and denominator calculation.





Callan, David. 2002. “A Recursive Bijective Approach to Counting Permutations Containing 3-Letter Patterns.” <https://arxiv.org/abs/math/0211380>.





Fulmek, Markus. 2001. “Enumeration of Permutations Containing a Prescribed Number of Occurrences of a Pattern of Length Three.” <https://arxiv.org/pdf/math/0112092v1>.





———. 2003. “Enumeration of Permutations Containing a Prescribed Number of Occurrences of a Pattern of Length Three.” *Advances in Applied Mathematics* 30 (4): 607–32. <https://doi.org/10.1016/S0196-8858(02)00501-8>.





Noonan, John. 1996. “The Number of Permutations Containing Exactly One Increasing Subsequence of Length Three.” *Discrete Mathematics* 152: 307–13.





Waite, Michael. 2026. “Permutations with a Fixed Number of Occurrences of a Monotone Pattern.” <https://arxiv.org/html/2506.05712v3>.




