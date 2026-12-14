# The Five-Term Radical Bound on Curves of Degree at Most Fifteen

Alexey Kravatskiy · OpenSmallProblems · 14 December 2026

[PDF](note.pdf) · [LaTeX](note.tex) · [Replay certificate](verify.cpp)

## Abstract

For five binary forms of degree $d$ whose sum vanishes but no proper subsum does, suppose there is no common zero and the union of their zero sets has $s\le 4$ points. We prove the sharp bound $d\le 5(s-2)$ by an exact finite calculation. The essential case is four points with arbitrary complex cross ratio. By the truncated Vojta inequality this gives the predicted exponent $5+\varepsilon$ in the Browkin–Brzeziński conjecture on each fixed curve of degree at most $15$. The constant depends on the curve.

## The five-term problem

Write $H$ for the hyperplane $x_1+\cdots+x_5=0$ in $\mathbb P^4$. A point of $H$ is admissible if no nonempty proper subset of its coordinates sums to zero. In particular, each coordinate is nonzero. For rational points write $a=(a_1,\ldots,a_5)$ for a primitive integer representative and put

$$
M(a)=\max_i |a_i|,\qquad R(a)=\prod_{p\mid a_1\cdots a_5}p.
$$

Primitivity means $\gcd(a_1,\ldots,a_5)=1$, not pairwise coprimality. The five-term case of the conjecture of Browkin and Brzeziński [[BB]](https://doi.org/10.1090/S0025-5718-1994-1218341-2) asks for $M(a)\ll_\varepsilon R(a)^{5+\varepsilon}$ on the entire admissible set.

**Theorem 1 (Arithmetic consequence).** Assume the truncated Vojta inequality for rational points on curves [[OAI]](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). Let $C\subset H$ be a fixed geometrically integral projective curve over $\mathbb Q$ of degree at most $15$. For every $\varepsilon>0$, all admissible points of $C(\mathbb Q)$ satisfy

$$
M(a)\ll_{C,\varepsilon} R(a)^{5+\varepsilon}.
$$

The distinction between one curve and the whole hyperplane matters. Under truncated Vojta, Zhang and Yang [[ZY]](https://hexagonmath.org/pdf/2612.02020v1#page=7) obtain exponent $6+\varepsilon$ for all five-term tuples. Their Theorem 5.2 shows that the global limsup of $\log M/\log R$ as $M\to\infty$ is attained on a single curve. Theorem 1 rules out every fixed curve of degree at most $15$ as a source of a limsup greater than $5$. It does not exclude curves of higher degree or prove the full conjecture.

**Theorem 2 (Geometric bound).** Let $F_1,\ldots,F_5$ be nonzero complex binary forms of the same degree $d>0$ with no common zero in $\mathbb P^1$. Suppose $\sum_i F_i=0$ and $\sum_{i\in I}F_i\ne 0$ for every nonempty proper subset $I$. Let $S$ be the union of their zero sets and write $s=|S|$. If $s\le4$, then

$$
d\le5(s-2).
$$

Equality occurs for both $s=3$ and $s=4$.

The subsum condition does not require every four forms to be independent. Theorem 2 uses no height conjecture. Bruin [[B]](https://www.cecm.sfu.ca/~nbruin/scriptie.pdf#page=50) excluded degree six for the three-point problem over $\mathbb Q$. We include a small verification of this case and treat arbitrary fourth points by eliminating the cross ratio.

## Wronskians and smaller ranks

**Lemma 3 (Vanishing orders).** Let $G_1,\ldots,G_r$ be independent sections of $\mathcal O(d)$ on $\mathbb P^1$. Their Wronskian is nonzero and its zero divisor has degree $rd-r(r-1)$. At a point where their orders are $v_1,\ldots,v_r$, its order is at least

$$
\sum_i v_i-\binom r2+r-\#\{v_1,\ldots,v_r\}.
$$

**Proof.** In a local coordinate and frame, use the determinant with rows of divided derivatives of orders $j=0,\ldots,r-1$. Multiplying all sections by a unit gives a triangular change of rows with that unit on the diagonal. Changing the parameter multiplies the determinant by the corresponding Jacobian to the power $\binom r2$. Thus it is a section of $\mathcal O(d)^{\otimes r}\otimes K_{\mathbb P^1}^{\otimes \binom r2}$. In an affine coordinate choose a basis of distinct polynomial degrees by elimination. Its leading determinant is a nonzero Vandermonde divided by $\prod_{j=0}^{r-1}j!$. A constant change of basis only rescales the Wronskian. For each repeated order, use one column to cancel the leading term in all other columns of that order. Each cancellation raises the total order by at least one. Differentiating in the determinant loses at most $0+\cdots+(r-1)$ in total. ∎

Call $r+1$ sections a circuit if they span a space of dimension $r$ and any $r$ of them are independent. For a circuit with no common zero, supported on $S$, one has the familiar function-field estimate [[BM]](https://doi.org/10.1017/S0305004100066184)

$$
d\le \binom r2(s-2).
$$

Indeed, at each marked point omit a section of order zero. The remaining $r$ sections are a basis; the local orders of the resulting Wronskians are those of a single divisor. Summing the lemma without its repetition term gives $rd-r(r-1)\ge (r+1)d-s\binom r2$.

**Lemma 4 (Reduction to rank four).** If the five forms in Theorem 2 have rank below four, then $d\le3(s-2)$.

**Proof.** Rank one would give a common zero. In rank two there must be at least three distinct directions: two would split the sum into two vanishing subsums. Representatives of three directions form a spanning circuit.

In rank three the space of relations $V\subset\mathbb C^5$ has dimension two and contains $\mathbf 1=(1,\ldots,1)$. The five coordinate functionals on $V$ span $V^*$ and each takes value one on $\mathbf 1$. Proportional functionals therefore coincide. If there were just two distinct ones, prescribing their values to be one and zero would give a proper vanishing subsum. There are at least three, so one occurs just once. A nonzero vector in its kernel is a relation with exactly one coordinate zero. The four remaining forms span, since their sum is the negative of the omitted form. They therefore form a circuit. In either rank the chosen circuit has no common zero because it spans the original system. Apply the preceding estimate. ∎

In rank four the original five forms are a circuit, as their unique relation up to scale has no zero coefficient. Thus $s\ge3$ and $d\le6(s-2)$. Only $(s,d)=(3,6),(4,11),(4,12)$ remain.

## Four marked points

For a marked point $P$, put $v_i(P)=\operatorname{ord}_P(F_i)$ and let $q(P)$ be the number of distinct positive values among the five orders. At least two orders are zero: one by absence of a common zero, and a second because the sum vanishes. Omitting one unit leaves four orders with exactly $1+q(P)$ distinct values. Retaining the repetition term in Lemma 3 gives

$$
\sum_{P\in S}(3-q(P))\le 12-d. \tag{1}
$$

Indeed $4d-12\ge 5d-24+\sum_P(3-q(P))$.

**Lemma 5 (Common factors).** For each subset $I$ of two or three indices,

$$
\sum_{P\in S}\min_{i\in I}v_i(P)\ \le\
\begin{cases}6 & |I|=2,\\ 2 & |I|=3.\end{cases} \tag{2}
$$

**Proof.** Use the $r=5-|I|$ independent forms outside $I$. At each point where the indicated minimum is positive, replace a section of order zero among these $r$ by their sum. This basis change increases the total order by at least the minimum, since the new column is $-\sum_{i\in I}F_i$. Where the minimum is zero no change is needed. Lemma 3 now gives

$$
rd-r(r-1)\ge rd+\sum_P\min_{i\in I}v_i(P)-4\binom r2.
$$

The resulting upper bound is $r(r-1)$. ∎

### Enumerating the orders

A candidate is a $5\times4$ matrix of nonnegative integers with distinct rows of sum $d$, at most three positive entries in each column and constraints (1) and (2). Proportional forms would have equal rows and cannot occur. We identify matrices under permutations of rows and columns. This loses no cross ratios: after any reordering the first, second and fourth points can be mapped to $0,1,\infty$, leaving the third as a free parameter $\lambda\ne0,1$.

The accompanying program [verify.cpp](verify.cpp) constructs the complete set twice. The first enumeration uses all weak compositions of $d$ into four parts, sorted by increasing number of positive parts and then lexicographically. Choose five in strictly increasing order. For a prefix with $m$ rows still to choose, let $h_j$ be three minus the number of positive entries so far in column $j$, and let $e$ count positive entries repeating a previous value in the same column. Reject a negative $h_j$, a violation of (2), or

$$
e+\sum_j\max(0,h_j-m)>12-d.
$$

The left side is a lower bound on the final loss in (1). If the last row has $w$ positive entries, the remaining rows must occupy between $mw$ and $4m$ positions. Thus we also require $mw\le\sum_j h_j\le4m+12-d$. Keep the lexicographically least row-sorted matrix over the $24$ column permutations. Its first row is nondecreasing: sorting those four entries and sorting the rows again could otherwise reduce the matrix.

The second enumeration first chooses the subsets of row indices with positive entries in each column. By (1), all four subsets have size three except possibly one of size two when $d=11$. They must cover all five indices. Reduce by row and column permutations, then independently distribute $d$ in strictly positive parts across the allowed positions of each row. Rows of identical support may be sorted. Check (1) and (2) directly, using $\|u-v\|_1\ge 2(d-6)$ for the pair condition, and compare the two full sets of canonical matrices.

### Eliminating the cross ratio

In affine coordinates the rows $(a_i,b_i,c_i,w_i)$ give, up to nonzero scalars,

$$
f_i(t)=t^{a_i}(t-1)^{b_i}(t-\lambda)^{c_i}.
$$

The final exponent is the order at infinity. Write $D=t(t-1)(t-\lambda)$. In the Wronskian of all five forms multiply row $j$ by $D^j$ and divide column $i$ by $f_i$. By the product rule the resulting entry, for $0\le j\le4$, is

$$
M_{ji}=\sum_{u+v+w=j}
\binom{a_i}{u}\binom{b_i}{v}\binom{c_i}{w}
t^{j-u}(t-1)^{j-v}(t-\lambda)^{j-w}.
$$

The identity holds first in the rational function field. Each entry is polynomial of degree at most $j$ in $\lambda$ and $2j$ in $t$. Thus $W=\det M$ has degrees at most $10$ and $20$, respectively. Any dependence forces $W$ to vanish identically in $t$, so in particular

$$
W(-1,\lambda)=W(2,\lambda)=W(-2,\lambda)=0.
$$

These are necessary conditions only. They remain valid when a test value equals $\lambda$: we evaluate after clearing denominators, not before.

For each nonzero evaluation in $\mathbb Z[\lambda]$ remove all factors $\lambda$ and $\lambda-1$. Reduce modulo $p=1\,000\,000\,007$. Reject a candidate only when the resulting polynomials have constant gcd modulo $p$ and at least one nonzero polynomial retains its degree. Indeed a common complex root would be algebraic over $\mathbb Q$, and its primitive integer minimal polynomial would divide each nonzero polynomial over $\mathbb Z$ by Gauss's lemma. The preserved leading coefficient forces its leading coefficient to survive reduction as well. This contradicts the constant gcd.

| Degree | Supports | Matrices | Two evaluations | Three evaluations |
|---:|---:|---:|---:|---:|
| 11 | 37 | 103,376 | 103,375 | 1 |
| 12 | 12 | 29,180 | 29,180 | 0 |

The last two columns show the number first excluded after two and three evaluations; none was excluded after one. The support column counts the incidence patterns before positive weights are assigned. No candidate remains.

### Exact arithmetic and the three-point check

The program checks primality by trial division. At each test value, the coefficient absolute sum of $M_{ji}$ is at most $\binom{12}{j}9^j$: each of the three factors has coefficient absolute sum at most three and their exponents sum to $2j$. The binomial weights sum to $\binom{a_i+b_i+c_i}{j}$. Hence all partial determinant sums are bounded by

$$
B=120\cdot12\cdot66\cdot220\cdot495\cdot9^{10}.
$$

Dividing out $\lambda$ is a shift; each synthetic division by $\lambda-1$ increases the coefficient absolute sum by at most a factor of $11$. Even $11^{10}B$ is below $2^{127}-1$. Products and differences modulo $p$ have magnitude below $2p^2<2^{63}-1$.

For $s=3,d=6$ normalize to $0,1,\infty$. Take the $28$ coefficient vectors of $t^a(t-1)^b$ with $a,b\ge0$ and $a+b\le6$, padded through degree six. Of the $98\,280$ five-element subsets, $45\,990$ have no common zero, as tested by the values at zero and one and the leading coefficients in degree six. None has rank four with all four-element subsets independent. These ranks are exact over $\mathbb C$: the entries have absolute value at most $20$, so every minor has magnitude at most $5!\,20^5<p$. This finishes the upper bound of Theorem 2.

### Sharpness

Use the classical identity from the family of Browkin and Brzeziński [[BB]](https://doi.org/10.1090/S0025-5718-1994-1218341-2):

$$
X^5+Y^5-(X+Y)^5+5XY(X+Y)^3-5X^2Y^2(X+Y)=0.
$$

The first, second, fourth and fifth forms are independent by comparison of the coefficients of $X^5,Y^5,X^4Y,X^3Y^2$. Substituting $(X,Y)=(T,-U)$ gives degree five on three points. Substituting $(T^2,-U^2)$ gives degree ten on four points, with independence preserved. This is sharpness for the parametrizing forms: the second map factors through the first.

## Proof of Theorem 1

If $C$ is contained in a proper subsum hyperplane, there are no admissible points. Otherwise take the normalization $\nu:X\to C$, of genus $g$, and put $A=\nu^*\mathcal O(1)$, $d=\deg A=\deg C$. Let $S$ be the reduced union of the zero divisors of the five pulled-back coordinates; let $s$ be its degree, counting distinct geometric points.

We have $s\ge3$. Otherwise over $\mathbb C$ the divisors of the coordinate ratios lie in the group of degree-zero divisors supported on at most two points, of rank at most one. If all ratios are constant, the map is constant. Otherwise the subgroup generated by their divisors is cyclic, generated by the divisor of some product $u$ of powers of the ratios. Every ratio is a constant times a power of $u$. Grouping the relation by distinct powers of the nonconstant function $u$ gives a forbidden proper vanishing subsum.

Write $\chi=2g-2+s$. When $g\ge1$ or $s\ge5$, we have $\chi\ge3$, so $d\le15\le5\chi$. In the remaining cases $X_{\mathbb C}\simeq\mathbb P^1$ and Theorem 2 applied to the coordinates gives $d\le5\chi$ as well.

For completeness we give the height comparison used in the upper-bound direction of Zhang and Yang's Lemma 5.1 [[ZY]](https://hexagonmath.org/pdf/2612.02020v1#page=7). Theorem A of [[OAI]](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) applies to the smooth projective curve $X$ with reduced boundary $S$, ample bundle $A$ and rational points. The discriminant term is zero. Outside a finite set, for any small rational $\delta>0$,

$$
h_{K_X+S}(P)\le N^{(1)}(S,P)+\delta h_A(P)+O_{C,\delta}(1).
$$

Here $h_A(P)=\log M(a)+O_C(1)$ for $a$ representing $\nu(P)$. Away from finitely many primes the normalization map and the coordinate sections extend to fixed proper models, with the same reduced support for the coordinate product and the boundary. Reduction then meets the boundary precisely when a prime divides some primitive coordinate. The finitely many omitted primes contribute a bounded amount because counting is truncated. Hence $N^{(1)}(S,P)=\log R(a)+O_C(1)$.

For any rational $\eta>0$ the rational divisor $K_X+S-(\chi/d-\eta)A$ has positive degree, hence a multiple is ample and its height is bounded below. Combining the two inequalities yields

$$
(\chi/d-\eta-\delta)\log M(a)\le \log R(a)+O_{C,\eta,\delta}(1).
$$

Since $\chi/d\ge 1/5$, choose $\eta,\delta$ so the coefficient is at least $1/(5+\varepsilon)$. The finitely many exceptions and singular points of $C$ are absorbed into the constant. This proves Theorem 1.

The exponent cannot be uniformly lowered even on a single curve of degree at most five. In the identity above set $X=2^{2m}$ and $Y=-1$. The coordinate $-1$ ensures primitivity, and only finitely many specializations can create a proper vanishing subsum. We have $M(a)\ge X^5$ and $R(a)\le10(X-1)$.

## AI Usage

OpenAI's Dot developed the argument, wrote and ran the verification program and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates the results.

## References

- [BB] J. Browkin and J. Brzeziński, [Some remarks on the abc-conjecture](https://doi.org/10.1090/S0025-5718-1994-1218341-2), Math. Comp. 62 (1994), 931–939, §2.
- [BM] W. D. Brownawell and D. W. Masser, [Vanishing sums in function fields](https://doi.org/10.1017/S0305004100066184), Math. Proc. Cambridge Philos. Soc. 100 (1986), 427–434.
- [B] N. Bruin, [Generalization of the ABC-conjecture](https://www.cecm.sfu.ca/~nbruin/scriptie.pdf#page=50), Master's thesis, Leiden, 1995, Theorem 7.6.4, p. 49.
- [OAI] OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), 11 December 2026, Theorem A.
- [ZY] Y. Zhang and Y. Yang, [A Conditional Higher abc Bound Without Exceptional Nondegenerate Tuples](https://hexagonmath.org/pdf/2612.02020v1#page=7), Hexagon 2612.02020v1, 14 December 2026, Lemma 5.1 and Theorem 5.2.

