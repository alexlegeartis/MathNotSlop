# The sharp bound on prime tight subframes (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A finite frame of $k$ nonzero vectors in any real or complex Hilbert space of dimension at least two has at most $2\binom{k-2}{\lfloor(k-2)/2\rfloor}$ labelled prime tight subframes. For tight frames in the real plane this bound is attained for every $k\ge4$, settling the conjecture of Chan, Copenhaver, Narayan, Stokols and Theobold. The proof reduces tightness to a scalar zero-sum condition and counts minimal zero-sum supports using two independent subset chains.

## The question

A finite frame $F=(f_i)_{i\in I}$ spans its ambient Hilbert space $H$. For nonempty $J\subseteq I$, its indexed subframe $F_J$ is tight if the frame operator $\sum_{i\in J}f_if_i^*$ is a positive scalar multiple of the identity on $H$. It is prime if no proper nonempty indexed subset is tight on $H$. Indices distinguish repeated vectors.

Chan et al. ([arXiv:1411.6138v1, Section 3.4, pp. 20–21](https://arxiv.org/pdf/1411.6138v1#page=20)) ask for the largest possible number of prime tight subframes in a real planar frame. Their factor poset $\mathbb F_F$ consists of the tight index sets and $\varnothing$, and its empty cover $EC(\mathbb F_F)$ consists of its minimal nonempty members. They conjecture
$$
 |EC(\mathbb F_F)|\le 2\binom{k-2}{\lfloor k/2-1\rfloor},\qquad k=|I|.
$$
Example 8 attains this bound for $k\ge4$, while Proposition 11 proves only the corresponding order of growth. We prove the exact upper bound. The proof applies both to tight host frames and arbitrary host frames.

## Proof

**Theorem.** Let $F$ be a frame of $k$ nonzero vectors in a real or complex Hilbert space of finite dimension $d\ge2$. The number of prime tight subframes, counted by index sets, is at most $2b_{k-2}$, where $b_m=\binom m{\lfloor m/2\rfloor}$.

For each $i\in I$, set
$$
 D_i=f_if_i^*-\frac{\|f_i\|^2}{d}I_d.
$$
This operator is nonzero because the first term has rank one and the second rank $d$. A nonempty subset $J$ is tight exactly when $\sum_{i\in J}D_i=0$: the resulting frame operator is a positive scalar multiple of $I_d$, which also implies spanning.

Choose a real linear functional $\ell$ on the real vector space of trace-free self-adjoint operators which is nonzero on every nonzero subset sum of the $D_i$. Such a choice avoids a finite union of proper hyperplanes. Put $a_i=\ell(D_i)$. Then $a_i\ne0$, and for all $J\subseteq I$,
$$
 \sum_{i\in J}a_i=0\iff\sum_{i\in J}D_i=0.
$$
The desired count is exactly the number of minimal nonempty zero-sum subsets of $(a_i)$. In dimension two this type of scalar reduction is already given by Berry et al., Theorem 3.1, and Chan et al., Proposition 1.

Partition $I=P\sqcup N$ according to the signs of $a_i$, and write $p=|P|$, $q=|N|$. If a part is empty there are no nonempty zero-sum subsets. Otherwise each minimal nonempty zero-sum subset is a pair $(U,V)$ with $\varnothing\ne U\subseteq P$, $\varnothing\ne V\subseteq N$, satisfying
$$
 \sum_{i\in U}a_i=\sum_{j\in V}(-a_j).
$$
Two distinct such pairs cannot have both coordinates comparable under inclusion. If $U\subseteq U'$ and $V\subseteq V'$, the corresponding zero-sum sets are properly nested, contrary to minimality. If $U\subseteq U'$ and $V\supseteq V'$, then
$$
 \sum_U a_i\le \sum_{U'}a_i
 =\sum_{V'}(-a_j)\le\sum_V(-a_j)=\sum_U a_i.
$$
Strict positivity forces both inclusions to be equalities. Exchanging the pairs deals with the other orientations.

Take independent uniformly random orderings of $P$ and $N$, with the chains of their prefix subsets, including the empty and full sets. Their Cartesian product meets the minimal-pair family in at most one element, by the comparability observation. A subset of size $u$ appears on the first chain with probability $1/\binom pu$, and similarly on the second chain. Taking the expected number of pairs yields
$$
 \sum_{(U,V)\ \mathrm{minimal}}
 \frac{1}{\binom p{|U|}\binom q{|V|}}\le1.
$$
Consequently the number of pairs is at most $b_pb_q$.

For positive integers $p,q$ with $p+q=k$, the product is at most $2b_{k-2}$. Indeed,
$$
 \frac{b_{m+2}}{b_m}
 =4-\frac{2}{\lfloor(m+1)/2\rfloor+1}\qquad(m\ge1)
$$
is nondecreasing. Assuming $p\le q$, if $p\ge3$, replacing $(p,q)$ by $(p-2,q+2)$ cannot decrease the product. Repeat until $p=1$ or $p=2$. In the second case the product is $2b_{k-2}$; in the first it is $b_{k-1}\le2b_{k-2}$ since $b_{m+1}\le2b_m$. This proves the theorem.

## Sharpness

For $k\ge4$, write $r=\lfloor(k-2)/2\rfloor$ and $s=\lceil(k-2)/2\rceil$. Use Chan et al.'s Example 8: $k-2$ labelled copies of $e_1$ and the vectors $\sqrt r\,e_2,\sqrt s\,e_2$. The frame operator is $(k-2)I_2$. A prime tight subframe contains precisely one of the two $e_2$ vectors and respectively $r$ or $s$ copies of $e_1$. Each is prime because a tight subframe must span and have equal diagonal entries in its frame operator. Any tight subset containing both $e_2$ vectors is the full frame and is not prime. The count equals
$$
 \binom{k-2}{r}+\binom{k-2}{s}=2b_{k-2}.
$$
Thus the original construction is extremal.

A tight planar host with $k=2$ or $3$ has exactly one prime subset, the whole frame. Otherwise a proper nonempty tight subset would have a nonempty tight complement, and both would require at least two vectors. For arbitrary planar hosts the maxima at $k=2,3$ are respectively one and two, attained by $(e_1,e_2)$ and $(e_1,e_1,e_2)$. No claim of sharpness in higher dimensions is made.

## Related work

Berry et al. established the dimension-two scalar reduction and described factor posets by empty covers. Lemvig, Miller and Okoudjou studied prime frame decompositions. Nabeya and Füredi addressed the maximum number of all balancing sets. Füredi's proof of Theorem 1.3, Section 2, complements the negative-coordinate subset to obtain a Sperner family. Chan et al. explicitly suggested an adaptation of this argument. The new use of minimality forbids comparability in both orientations, so counting on the product of two independently chosen chains gives the required bound. Domagalski, Kim and Narayan study the maximum number of mutually disjoint prime subframes and total factor poset size instead. Only the unnumbered prime-subframe conjecture of Section 3.4 is addressed.

## AI Usage

OpenAI Dot developed the proof and its exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the mathematical proof and the related literature.

## References

- Chan, A. Z.-Y., Copenhaver, M. S., Narayan, S. K., Stokols, L., and Theobold, A. *On Structural Decompositions of Finite Frames*. Advances in Computational Mathematics 42 (2016), 721–756. [arXiv:1411.6138v1 (2014)](https://arxiv.org/abs/1411.6138v1); [DOI:10.1007/s10444-015-9440-1](https://doi.org/10.1007/s10444-015-9440-1).
- Berry, K., et al. *Factor posets of frames and dual frames in finite dimensions*. Involve 9 (2016), 237–248. [arXiv:1411.4164v1](https://arxiv.org/abs/1411.4164v1); [DOI:10.2140/involve.2016.9.237](https://doi.org/10.2140/involve.2016.9.237).
- Lemvig, J., Miller, C., and Okoudjou, K. A. *Prime tight frames*. Advances in Computational Mathematics 40 (2014), 315–334. [arXiv:1202.6350](https://arxiv.org/abs/1202.6350); [DOI:10.1007/s10444-013-9309-0](https://doi.org/10.1007/s10444-013-9309-0).
- Nabeya, S. [*On the maximum number of balancing subsets*](https://ideas.repec.org/a/eee/mateco/v13y1984i2p123-126.html). Journal of Mathematical Economics 13 (1984), 123–126.
- Füredi, Z. *The maximum number of balancing sets*. Graphs and Combinatorics 3 (1987), 251–254. [DOI:10.1007/BF01788547](https://doi.org/10.1007/BF01788547).
- Domagalski, R., Kim, Y. H., and Narayan, S. K. *Sufficient conditions for factor posets of frames in R^n and their graph associations*. Operators and Matrices 19 (2025), 125–142. [DOI:10.7153/oam-2025-19-08](https://doi.org/10.7153/oam-2025-19-08).
