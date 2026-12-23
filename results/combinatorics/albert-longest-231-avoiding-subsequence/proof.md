# Original question

A subsequence avoids $231$ if it has no three terms in that relative order. The LXS problem for a permutation class asks for a longest subsequence whose relative order belongs to the class, given an arbitrary input permutation. After recalling the $O(n^5)$ dynamic program, the 2007 problem list records:

> Give a faster algorithm for the $X=\operatorname{Av}(231)$ case of the LXS problem. *Albert, Problem 8, 2007 workshop list (Vatter 2007); Problem 5.1, p. 343, in the printed version (Vatter 2010).*



**Theorem 1**. *A longest $231$-avoiding subsequence of an arbitrary input permutation of length $n$ can be found by a deterministic $O(n^{4.63})$ algorithm. An elementary word-RAM algorithm takes $O(n^5/\log n)$ time. Both bounds include returning one longest subsequence.*



# The rectangle recurrence

For positions $[l,r]$ and permitted values $[a,b]$, let $F_b(l,r,a)$ denote the optimum length. Set it to zero for an empty position or value interval. Let $p=\pi^{-1}(b)$. If $p\notin[l,r]$, the state equals $F_{b-1}(l,r,a)$. Otherwise the recurrence is $$F_b(l,r,a)=\max\left\{ F_{b-1}(l,r,a),\
 1+\max_{a-1\le c<b}
 \big[F_c(l,p-1,a)+F_{b-1}(p+1,r,c+1)\big]\right\}.
\label{eq:rec}$$ Indeed, if value $b$ is used, every retained value to its left must be smaller than every retained value to its right. Otherwise the two values and $b$ form a $231$. Conversely, this separation and avoidance within each side exclude every $231$: a triple containing $b$ would need it in the middle, while a triple crossing the split without $b$ has a last term larger than some earlier term. This gives the split at $c$, including either empty side. We evaluate <a href="#eq:rec" data-reference-type="eqref" data-reference="eq:rec">[eq:rec]</a> in increasing order of $b$.

The answer length is $F_n(1,n,1)$. To return a witness, descend from this state: if the skip option attains the optimum, decrease the cap, and otherwise find a maximizing $c$ and recurse on its two subintervals, inserting $b$ between the answers. There are at most $n$ selected caps and at most $2n+1$ skip-only chains, each of length at most $n$. Searching split points therefore adds only $O(n^2)$ time. The length table has $O(n^4)$ entries; this does not count the matrix-product workspace.

# Batching the upper-value layer

Fix $b$ and its position $p$. Index rows by $(l,a)$ with $l\le p$ and $1\le a\le b$, inner coordinates by $0\le c<b$, and columns by $p\le r\le n$. Consider the max-plus product whose two entries at a cut are $$L_{(l,a),c}=
 \begin{cases} F_c(l,p-1,a),&c\ge a-1,\\ -2n,&c<a-1,\end{cases}
 \qquad
 R_{c,r}=F_{b-1}(p+1,r,c+1).$$ It gives the inner maximum in <a href="#eq:rec" data-reference-type="eqref" data-reference="eq:rec">[eq:rec]</a> simultaneously for every state at this cap containing $p$. The invalid penalty cannot attain the maximum, since at least one valid term is nonnegative, whereas $R_{c,r}\le n$.

Take the min-plus product of $-L$ and $n+1-R$ and reverse the columns of the second factor. Every row of the second factor is then nondecreasing: extending the permitted position interval cannot decrease its optimum. These entries are in $[1,n+1]$. The product recovers the required max-plus values by subtracting from $n+1$ and restoring the column order. With $N=n+1$, pad to $N^2\times N$ by $N\times N$ with penalized extra inner cuts and constant extra right rows; extend a right row through padding by repeating its last value. Forming the matrices, checking skip options, and writing the result cost $O(n^3)$ per cap.

For an $N^a\times N^b$ by $N^b\times N^c$ row-monotone min-plus product with right entries in $[1,N^\mu]$, Jin, Park, Saha and Xu (Jin et al. 2026, Theorem 1) give deterministic time $$N^{o(1)}\left(N^{a+c}+N^{b+c}
       +N^{(a+b+\mu+\omega(a,b,c))/2}\right),$$ where $\omega(a,b,c)$ is the rectangular matrix-multiplication exponent. Here $(a,b,c,\mu)=(2,1,1,1)$, yielding $O(n^4)+n^{3+\omega(2,1,1)/2+o(1)}$ time across all caps. Cyclic symmetry of the matrix-multiplication tensor gives $\omega(2,1,1)=\omega(1,2,1)<3.250385$ by (Vassilevska Williams et al. 2024, Table 1). This proves the claimed $O(n^{4.63})$ bound.

# A bit-table implementation

For the second bound, omit the penalty during preprocessing and keep the cut cutoff $c\ge a-1$ separately. Along the cut index, each left row has increments in $\{0,1\}$, since a single value enters the allowed interval. Each right column has decrements in $\{0,1\}$, since a single value leaves it. In either case deleting that entry from a subsequence proves the one-unit bound.

Divide the cut domain for each cap into blocks of $w=\max(1,\lfloor(\log_2 n)/2\rfloor)$ cuts. For each left row or right column and each block, save its first entry and the bit mask of its changes within the block. Preparing them by reading the entries in order takes $O(n^3)$ time per cap. Within a considered block, the valid cuts form a suffix. With the two difference masks available, its maximum sum is the sum of the initial entries plus the maximum of the difference between the two cumulative bit counts over that suffix. One lookup table handles all pairs of masks, block lengths, and starts of admissible suffixes, in $O(4^w w^3)=O(nw^3)$ preprocessing and polynomial space. Skip blocks containing no valid cut. Each row-column pair takes $O(1+n/w)$ operations, so the complete algorithm takes $O(n^5/\log n)$ time.

# Related work and scope

The rectangle dynamic program and its $O(n^5)$ implementation are due to Albert et al. (Albert et al. 2003). Tiskin’s faster algorithms in (Tiskin 2007, sec. 8.3) concern different length-three avoidance classes. Neou, Rizzi and Vialette (Neou, Rizzi, and Vialette 2017) treat simultaneous avoidance of $213$ and $231$, not the single-pattern class here. The faster bound uses the deterministic min-plus theorem of (Jin et al. 2026) as a black box. We do not claim a new min-plus algorithm or an optimal running-time exponent.

# AI Usage

OpenAI Dot identified the upper-cap rectangular batching, derived the monotone min-plus reduction and the bit-table alternative, and drafted the proof. A small exhaustive check compared recurrence values with direct subsequence search for permutations of lengths one through seven; it is not needed for either theorem.

# AI Reviewers

An independent review in the parent Dot thread verified the recurrence, the row monotonicity and dimensions of the product, the use of the deterministic exponent, the bit-table implementation, and the witness reconstruction.





Albert, Michael H., R. E. L. Aldred, Michael D. Atkinson, Hans P. van Ditmarsch, B. D. Handley, C. C. Handley, and Jaroslav Opatrny. 2003. “Longest Subsequences in Permutations.” *Australasian Journal of Combinatorics* 28: 225–38. <https://www.cs.otago.ac.nz/staffpriv/mike/Papers/LongestSubsequence/Recognition.pdf>.





Jin, Ce, Jaewoo Park, Barna Saha, and Yinzhan Xu. 2026. “Deterministic Monotone Min-Plus Product and Convolution.” In *53rd International Colloquium on Automata, Languages, and Programming*, 374:119:1–23. LIPIcs. <https://doi.org/10.4230/LIPIcs.ICALP.2026.119>.





Neou, Both, Romeo Rizzi, and Stéphane Vialette. 2017. “Permutation Pattern Matching in (213, 231)-Avoiding Permutations.” *Discrete Mathematics and Theoretical Computer Science* 18 (2). <https://doi.org/10.46298/dmtcs.1329>.





Tiskin, Alexander. 2007. “Semi-Local String Comparison: Algorithmic Techniques and Applications.” <https://arxiv.org/abs/0707.3619>.





Vassilevska Williams, Virginia, Yinzhan Xu, Zixuan Xu, and Renfei Zhou. 2024. “New Bounds for Matrix Multiplication: From Alpha to Omega.” In *Proceedings of the 2024 Annual ACM-SIAM Symposium on Discrete Algorithms*. <https://doi.org/10.1137/1.9781611977912.134>.





Vatter, Vincent. 2007. “Problems and Conjectures Presented at the Fifth International Conference on Permutation Patterns.” <https://citeseerx.ist.psu.edu/document?doi=d9facc66ae9cfee611bea779ac0c6996c40bb6a7&repid=rep1&type=pdf>.





———. 2010. “Problems and Conjectures.” In *Permutation Patterns*, edited by Steve Linton, Nik Ruškuc, and Vincent Vatter, 339–45. Cambridge University Press. <https://doi.org/10.1017/CBO9780511902499.017>.




