# Two-term logarithmic asymptotics for recursively self-conjugate partitions (2011)

**Alexey Kravatskiy**  
29 December 2026

Research led by OpenAI Dot; independently reviewed.

## Question

William J. Keith, [*Recursively Self-Conjugate Partitions*, INTEGERS 11A (2011), Article 12, p. 5, question 4](https://math.colgate.edu/~integers/a10int2009/a10int2009.pdf#page=5), asks:

> What is the asymptotic behavior of the counting function?

A recursively self-conjugate partition is a self-conjugate Ferrers diagram for which the portions to the right of and below the Durfee square (the largest square in the upper-left corner) are themselves recursively self-conjugate. The empty partition is included. Let $R(n)$ be the number of such partitions of total weight $n$ (the total number of cells).

**Theorem.** With natural logarithms, as $n$ tends to infinity through all integers,
$$
\log R(n)=\frac{(\log n)^2}{8\log 2}-\frac{\log n\,\log\log n}{2\log 2}+O(\log n).
$$
Hence $R(n)$ grows faster than every power of $n$ and slower than $\exp(n^\varepsilon)$ for every fixed $\varepsilon>0$. This gives two terms of the logarithmic asymptotic, with multiplicative uncertainty in $R(n)$ bounded above and below by powers of $n$; it does not assert an asymptotic equivalent for $R(n)$ itself. Positivity for $n>545$ is already due to Keith's Theorem 13.

## Proof

### 1. Recursive square description and side bound

A recursively self-conjugate partition (RSC partition) is a self-conjugate partition with the property that the partition to the right of its Durfee square is also RSC, as is therefore its identical transpose below the square. The empty partition is included. Let s(P) be the largest part (side length of the containing square) of an RSC partition P.

If the Durfee square of a nonempty RSC partition P has side j, the two identical RSC arm partitions Q each have side k≤j, weight m, and s(P)=j+k, |P|=j²+2m. Conversely, every RSC partition Q of side k≤j can be attached identically to the right and below a square of side j to produce a unique RSC partition of weight j²+2|Q|, whose Durfee square is exactly j. The arms each fit in a j×j square and do not enter the bottom-right quadrant, so this construction is valid even when k=j.

For every RSC partition P,
$$
  2|P|\ge s(P)^2. \tag{1}
$$
Indeed, induction on the number of recursive Durfee squares, with the empty case immediate, gives
$ |P|=j^2+2|Q|\ge j^2+k^2\ge(j+k)^2/2 $.
This is a slightly weaker version sufficient here of Keith's staircase bound (Lemma 12, pp.6–7).

Let $j_0,j_1,\ldots,j_r$ be the successive positive Durfee sides of a nonempty RSC partition (from the outer square inwards). They satisfy
$$
 j_i\ge\sum_{h>i}j_h,\qquad
 s(P)=\sum_{i=0}^r j_i.
$$
Conversely, any finite sequence of positive integers satisfying this inequality defines a unique RSC partition by the preceding construction. Set $s_i=\sum_{h=i}^r j_h$, $s_{r+1}=0$, and $e_i=j_i-s_{i+1}$. Then $e_i\ge0$, $e_r>0$, $s_i=e_i+2s_{i+1}$, and
$$
 s(P)=s_0=\sum_{i=0}^r 2^i e_i.
$$
This construction is reversible, by starting with the last nonzero e_i and recovering all j_i. It identifies RSC partitions of side s with binary partitions of s, i.e. partitions into powers of two, including the empty partition for s=0. This side-count correspondence was established by Keith, Theorem 11 (p.6); the excess variables are his own construction in §4 (p.9).

### 2. Upper bound via binary partitions

Let B(K) be the number of binary partitions of all nonnegative integers at most K, including zero. From (1) and the side-count bijection,
$$
 R(n)\le B(K),\qquad K=\lfloor\sqrt{2n}\rfloor.
$$
For $t>0$, the binary partition product gives
$$
 B(K)\le e^{tK}\prod_{i\ge0}(1-e^{-t2^i})^{-1}.
$$
Indeed, the sum of weights $e^{-t s}$ over all binary partitions of all s is the product, and each summand with s≤K is at least $e^{-tK}$. No coefficient asymptotic is presumed.

For $0<t<1$, put $L_t=\log(1/t)$, $J=\lfloor L_t/\log2\rfloor$. For i≤J, $0<t2^i\le1$ and $1-e^{-t2^i}\ge t2^i/2$. The sum of the negative logarithms for i≤J is therefore at most
$$
  (J+1)L_t-\tfrac12 J(J+1)\log 2+(J+1)\log 2
  =\frac{L_t^2}{2\log2}+O(L_t+1).
$$
For i=J+r with r≥1, $t2^i>2^{r-1}$, and since $-\log(1-e^{-u})\le e^{-u}/(1-e^{-1})$ for u≥1, the infinite remaining sum is bounded by an absolute convergent constant. Taking logarithms gives
$$
 \log B(K)\le tK+\frac{\log^2(1/t)}{2\log2}
                   +O(\log(1/t)+1).
$$
When K is large, use $t=(\log K)/K$; then $tK=\log K$ and $\log(1/t)=\log K-\log\log K$. Since $(\log\log K)^2=O(\log K)$,
$$
 \log B(K)\le
 \frac{(\log K)^2}{2\log2}
 -\frac{\log K\,\log\log K}{\log2}
 +O(\log K).
$$
For $K=\lfloor\sqrt{2n}\rfloor$ we have $\log K=\frac12\log n+O(1)$. Substituting yields the desired upper bound
$$
 \log R(n)\le
 \frac{(\log n)^2}{8\log2}
 -\frac{\log n\,\log\log n}{2\log2}
 +O(\log n). \tag{2}
$$
Note that this upper bound is obtained by counting a larger set of partitions with bounded side, not by treating R(n) as a monotone sequence.

### 3. Uniform pointwise recurrence for the lower bound

Let $L=\log n$. For large n consider the integers j with $j\equiv n\bmod2$ and
$$
 \sqrt{n/2}\le j\le \sqrt{\frac n2\left(1+\frac1L\right)}.
$$
For each such j, the integer $m=(n-j^2)/2$ satisfies
$$
 \frac n4\left(1-\frac1L\right)\le m\le\frac n4. \tag{3}
$$
For these j, $2m\le j^2$. Therefore every RSC partition Q of m satisfies $s(Q)\le\sqrt{2m}\le j$ by (1), and attaching two copies to an outer Durfee square of side j gives a valid RSC partition of n. Different j yield different Durfee side, and distinct Q for the same j yield distinct outer partitions. Thus
$$
 R(n)\ge \sum_{j} R((n-j^2)/2). \tag{4}
$$
The j interval has length
$$
 \sqrt{n/2}\frac{1/L}{\sqrt{1+1/L}+1}
 \ge \frac{\sqrt n}{4L}
$$
for L≥1, as $\sqrt2(\sqrt2+1)<4$. It contains at least its length divided by 2 minus 1 integers of the prescribed parity. Hence for all sufficiently large n the number of admissible j is at least $c\sqrt n/L$, for example c=1/16.

Let $D=\log4$, $a=1/(4D)=1/(8\log2)$, $b=1/D=1/(2\log2)$, and $G(u)=a u^2-bu\log u$ for u>0. We prove that, for some absolute C≥0 and every integer n≥546,
$$
 R(n)\ge \exp(G(\log n)-C\log n). \tag{5}
$$
Use Keith's Theorem 13 (p.7), which proves R(n)>0 for n>545. For sufficiently large n, all m in (3) exceed 545 and are strictly smaller than n.

For $M=\log m$, (3) implies $M=L-h$ with
$$
 D\le h\le D+2/L
$$
when L≥2, by the elementary inequality $-\log(1-z)\le2z$ for $0\le z\le1/2$. Uniformly over these h,
$$
 G(L-h)\ge G(L)-L/2+\log L-C_0 \tag{6}
$$
for a constant C_0 independent of n. To verify (6), the square term changes by $-2ahL+ah^2=-L/2+O(1)$, since $2aD=1/2$ and $h-D=O(1/L)$. By the mean value theorem,
$$
 L\log L-(L-h)\log(L-h)
 =h(\log \xi+1)
 =D\log L+O(1)
$$
for some $L-h<\xi<L$, using bounded h, $h-D=O(1/L)$, and large L. Multiplying by b yields $\log L+O(1)$ since bD=1. This proves (6).

Now assume (5) for all integers between 546 and n−1. For each admissible m,
$$
 \log R(m)\ge G(L-h)-C(L-h)
 \ge G(L)-CL-L/2+\log L-C_0+CD.
$$
Inserting this inequality into (4) and using the lower bound on the number of terms,
$$
 \begin{aligned}
 \log R(n)
 &\ge\log(c\sqrt n/L)+G(L)-CL-L/2+\log L-C_0+CD\\
 &=G(L)-CL+\log c-C_0+CD.
 \end{aligned}
$$
Choose C≥0 so that $CD\ge C_0-\log c$. Enlarge it further to ensure (5) on the finite interval of n≥546 below the large threshold where (3), (4) and (6) apply; this is possible by positivity and $\log n>0$. Strong induction proves (5) for every n≥546. Crucially, a larger C only strengthens the inductive inequality because $M=L-h<L$; no threshold depends on C.

Equation (5) gives the matching lower bound $ \log R(n)\ge aL^2-bL\log L-O(L) $. Together with (2) it proves the theorem. $\square$

## Related work

Keith's Theorem 11, Lemma 12, Theorem 13 and Section 4 establish the side-count correspondence, staircase bound, positivity and a recurrence with specified side. The classical binary-partition asymptotics are much more precise than the auxiliary bound used here: see [N. G. de Bruijn, *On Mahler's partition problem* (1948)](https://pure.tue.nl/ws/files/4342300/597482.pdf). [Hirschhorn and Sellers (2004)](https://ajc.maths.uq.edu.au/pdf/30/ajc_v30_p193.pdf) give the non-squashing interpretation of $m$-ary partitions, and [Folsom, Homma, Ryu and Tong (2016)](https://doi.org/10.1016/j.disc.2015.12.019) treat generalized non-squashing partition functions and asymptotics. These count partitions with a given linear sum of parts, not the quadratic weight $\sum_{i=0}^r2^ij_i^2$ of the original recursively self-conjugate diagram. The new estimate concerns the latter counting function and holds at every sufficiently large integer. No earlier estimate of these two terms was identified in the literature examined. The separate questions about surjectivity, other statistics and parity are not claimed.

## References

1. W. J. Keith, [Recursively Self-Conjugate Partitions](https://doi.org/10.1515/integ.2011.032), INTEGERS 11A (2011), Article 12.
2. N. G. de Bruijn, [On Mahler's partition problem](https://pure.tue.nl/ws/files/4342300/597482.pdf), Proc. Koninklijke Nederlandse Akademie van Wetenschappen 51 (1948), 659–669.
3. M. D. Hirschhorn and J. A. Sellers, [A different view of $m$-ary partitions](https://ajc.maths.uq.edu.au/pdf/30/ajc_v30_p193.pdf), Australasian J. Combin. 30 (2004), 193–196.
4. A. Folsom, Y. Homma, J. H. Ryu and B. Tong, [On a general class of non-squashing partitions](https://doi.org/10.1016/j.disc.2015.12.019), Discrete Mathematics 339 (2016), 1482–1506.

## AI Usage

OpenAI Dot developed the asymptotic argument, checked the original problem and related literature, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot instance independently verified the original question, recursive construction and injectivity, upper and lower bounds, uniform induction, and scoped priority.
