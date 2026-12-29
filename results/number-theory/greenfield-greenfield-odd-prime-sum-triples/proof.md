# Prime-sum triples in every sufficiently long odd-integer prefix (1998)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every sufficiently large positive integer $k$, the first $3k$ positive odd integers can be partitioned into $k$ disjoint triples, each of prime sum. This proves Greenfield and Greenfield's 1998 conjecture on the eventual third-order combinatorial Bertrand property. The proof uses two arrangements of intervals of odd lengths, reducing the partition to simultaneous primality of a fixed system of affine-linear forms of complexity one.

## The question

In Definition 3 of their 1998 article [Greenfield and Greenfield (1998)](https://cs.uwaterloo.ca/journals/JIS/green.html), Greenfield and Greenfield introduce the third-order combinatorial Bertrand property: a sequence has this property if its first $3k$ entries can be partitioned into $k$ triples of prime sum for every positive integer $k$. Conjecture 3 asks whether the sequence $1,3,5,\ldots$ has this property eventually, meaning for every sufficiently large $k$.

**Theorem.** For every sufficiently large positive integer $k$, the set $\{1,3,\ldots,6k-1\}$ can be partitioned into $k$ triples of prime sum.

## Triples with constant sums

Index the positive odd integers by $j\geq1$, so the entry of index $j$ is $2j-1$. Fix an odd width $w=2h+1$, $h\geq0$. Consider three disjoint intervals of $w$ consecutive indices, starting at $S_1+1,S_2+1,S_3+1$.

For $i=0,\ldots,2h$, set $J_i=(i+h)\bmod (2h+1)$, taking the least nonnegative residue. The sums $i+J_i$ run through $h,h+2,\ldots,3h$ when $0\leq i\leq h$, and through $h+1,h+3,\ldots,3h-1$ when $h+1\leq i\leq2h$. Hence $i$, $J_i$, and $3h-i-J_i$ are each permutations of $0,\ldots,2h$. The triples of indices
$$
 (S_1+1+i,\ S_2+1+J_i,\ S_3+1+3h-i-J_i)
$$
partition the three intervals. All corresponding triples of odd integers have the same sum,
$$
 2(S_1+S_2+S_3)+3w. \tag{1}
$$

## Arranging the intervals

Let $r=3$ for odd $k$, and $r=4$ for even $k$. Choose positive odd widths $w_1,\ldots,w_r$ summing to $k$. We will determine these widths below. Partition the first $3k$ indices into consecutive intervals, with each width used exactly three times, according to the following words:
$$
 \mathrm{ACABCACBB}\quad(r=3),\qquad
 \mathrm{BDCABCDDCAAB}\quad(r=4).
$$
Here the labels $A,B,C,D$ stand for widths $w_1,w_2,w_3,w_4$, respectively. For instance, the odd-$k$ arrangement begins with intervals of widths $w_1,w_3,w_1$ and ends with two intervals of width $w_2$. Apply (1) to the three intervals of each label. Their $w_i$ triples have a common odd-integer sum $P_i$; the whole partition is into prime-sum triples if all $P_i$ are prime.

Let $w=(w_1,\ldots,w_r)^\mathsf{T}$. Formula (1) gives $P=M_rw$, where
$$
 M_3=\begin{pmatrix}9&2&6\\16&9&14\\12&4&9\end{pmatrix},
 \qquad
 M_4=\begin{pmatrix}
 9&10&14&14\\
 8&9&8&8\\
 4&10&9&10\\
 4&10&8&9
 \end{pmatrix}. \tag{2}
$$
Indeed, each diagonal entry is $3+2(0+1+2)=9$; the off-diagonal entry in row $i$, column $j$, is twice the number of ordered pairs of occurrences of labels $j,i$ in the word where the $j$-occurrence comes first.

On eliminating $w_r=k-\sum_{j<r}w_j$, the coefficients of the remaining widths form the matrices
$$
 V_3=\begin{pmatrix}3&-4\\2&-5\\3&-5\end{pmatrix},
 \qquad
 V_4=\begin{pmatrix}-5&-4&0\\0&1&0\\-6&0&-1\\-5&1&-1\end{pmatrix}. \tag{3}
$$
Each row of each matrix is primitive, meaning its entries have greatest common divisor $1$, and no two rows are proportional. In the first matrix the three determinants of row pairs are $-7,-3,5$. In the second matrix the determinants of the triples of rows obtained by deleting rows $1,2,3,4$ in turn are $-1,-1,5,5$. Both matrices have rank $r-1$.

## Simultaneous primality

Write $d=r-1$, set $w_j=2u_j+1$ for $j\leq d$, and define $w_r=k-d-2\sum_{j\leq d}u_j$. As $r$ has the same parity as $k$, the last width is odd. The prime candidates are
$$
 \psi_i(u)=(M_r)_{ir}k+\sum_{j=1}^d(V_r)_{ij}(2u_j+1). \tag{4}
$$
Let $K_k=[k/(4r),k/(3r)]^d$, a convex box of volume $(k/(12r))^d$ contained in $[-k,k]^d$. For all sufficiently large $k$, every width is positive on the box: each of the first $d$ is between $k/(2r)+1$ and $2k/(3r)+1$, while the last is at least $k-(r-1)(2k/(3r)+1)\geq k/4$. Since every entry of $M_r$ is positive and the widths sum to $k$, all the forms (4) are bounded above and below by positive constant multiples of $k$.

We use Green and Tao's theorem on linear equations in primes [Lemma 1.6 and Corollary 1.7](https://arxiv.org/pdf/math/0606088v2). In both cases the nonproportionality and rank in (3) give complexity at most $r-\operatorname{rank}V_r=1$. This case is unconditional and is already accessible to the classical Hardy–Littlewood circle method, as Green and Tao explain on p. 9 of the arXiv version. The uniformity convention in their Section 3 (arXiv p. 16) explicitly permits systems varying with the scale, with fixed bounds on the number, dimension, complexity, and normalized size of the forms. In (4) the homogeneous coefficients are fixed and the affine constants are $O(k)$; the scale is $N=k$, separately for each parity class.

Consequently, using $\Lambda$ for the von Mangoldt function,
$$
 \sum_{u\in K_k\cap\mathbb Z^d}\prod_{i=1}^r\Lambda(\psi_i(u))
 =\operatorname{vol}(K_k)\prod_p\beta_p(k)+o(k^d), \tag{5}
$$
where
$$
 \beta_p(k)=\frac{(1-1/p)^{-r}}{p^d}
 \#\{u\in(\mathbb Z/p\mathbb Z)^d:\ \psi_i(u)\ne0
                  \text{ for every }i\}.
$$
We prove the product of local factors in (5) is bounded away from zero independently of $k$.

At $p=2$ all widths are odd, and the matrices in (2) have odd diagonal and even off-diagonal entries, so every $P_i$ is odd. At $p=3$, the change of variables from $u$ to the first $d$ widths is an invertible affine map modulo 3. Thus any width residues summing to $k$ are admissible choices of $u$. The following table exhibits width residues and the resulting $P=M_rw$ modulo 3 for all three classes of $k$:
$$
\begin{array}{c|c|c|c}
r & k\bmod 3 & (w_1,\ldots,w_r)\bmod 3 & P\bmod 3\\\hline
3&0&(0,1,2)&(2,1,1)\\
3&1&(1,1,2)&(2,2,1)\\
3&2&(0,1,1)&(2,2,1)\\
4&0&(2,1,1,2)&(1,1,2,2)\\
4&1&(2,0,0,2)&(1,2,1,2)\\
4&2&(1,0,0,1)&(2,1,2,1)
\end{array}
$$
Every displayed output has all entries nonzero. For $p\geq5$, each row of $2V_r$ is nonzero modulo $p$, by primitivity. Hence each equation $\psi_i(u)=0$ cuts out $p^{d-1}$ residue vectors. At most $r p^{d-1}<p^d$ vectors are in their union, so all local factors are positive.

Except for the finitely many primes dividing a chosen nonzero two-by-two minor of a pair of rows of $2V_r$, the pairwise intersections of these hyperplanes have size $p^{d-2}$. The exceptional set is independent of $k$. It follows from the first two inclusion--exclusion bounds that the proportion outside the union is $1-r/p+O(p^{-2})$, uniformly in $k$, at all nonexceptional $p\geq5$. Thus $\beta_p(k)=1+O(p^{-2})$ there. At each remaining prime the positive count is at least one, giving a uniform positive lower bound for its factor. The product in (5) is therefore bounded below by a positive constant on each parity class.

The sum in (5) is now bounded below by a positive constant times $k^d$. For each $i$, there are $O(k^{1/2}\log k)$ possible values of $\psi_i$ that are prime powers of exponent at least two. Each such value has $O(k^{d-1})$ preimages in $K_k\cap\mathbb Z^d$: fix the other $d-1$ coordinates and determine a coordinate with nonzero coefficient. Each summand is $O((\log k)^r)$. Removing points at which any prime power of exponent at least two occurs therefore costs at most
$$
 O(k^{d-1/2}(\log k)^{r+1})=o(k^d).
$$
The remaining positive sum yields a point with all $\psi_i(u)$ ordinary primes. For those widths the interval construction produces the required $k$ prime-sum triples. This proves the theorem for every sufficiently large $k$ of each parity. $\square$

## Related results

Conjecture 3 is different from the first two pairing conjectures in [Greenfield and Greenfield (1998)](https://cs.uwaterloo.ca/journals/JIS/green.html). Ma and Zhang [(2026)](https://doi.org/10.5281/zenodo.25664657) give a counterexample to Conjecture 1 on prime-sum pairings of polynomial sequences. Prime-sum Hamilton cycles [Chen–Fu–Guo (2018)](https://arxiv.org/abs/1804.07104v1) also concern pairs rather than triples. The prime-distribution result used above is classical in the complexity-one case; the contribution here is the choice of odd-width interval arrangements and the verification of their local compatibility. No effective threshold or conclusion for every positive $k$ is asserted.

## AI Usage
OpenAI Dot developed the interval construction and proof.

## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, interval arrangements, prime-distribution argument, local factors, and related literature.

## References
- Lawrence E. Greenfield and Stephen J. Greenfield. Some Problems of Combinatorial Number Theory Related to Bertrand's Postulate. *Journal of Integer Sequences* 1 (1998), Article 98.1.2. [Source](https://cs.uwaterloo.ca/journals/JIS/green.html).
- Ben Green and Terence Tao. Linear equations in primes. *Annals of Mathematics* 171 (2010), 1753–1850. [DOI](https://doi.org/10.4007/annals.2010.171.1753); [arXiv:math/0606088v2](https://arxiv.org/abs/math/0606088v2).
- Haobo Ma and Wenlin Zhang. Counterexamples to Greenfield and Greenfield's Conjecture 1 on prime-sum pairings. Zenodo (2026). [DOI](https://doi.org/10.5281/zenodo.25664657).
- Hong-Bin Chen, Hung-Lin Fu and Jun-Yi Guo. From a Consequence of Bertrand's Postulate to Hamilton Cycles. [arXiv:1804.07104v1](https://arxiv.org/abs/1804.07104v1), 2018.
