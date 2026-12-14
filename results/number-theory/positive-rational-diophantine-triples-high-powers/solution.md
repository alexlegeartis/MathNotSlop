# Positive Rational Diophantine Triples in High Powers

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 14 December 2026

## Abstract

Bugeaud and Dujella asked whether three distinct positive integers can have all three pairwise products plus one perfect $k$-th powers. We give a negative answer for all sufficiently large $k$, even for positive rational entries and different large exponents. The proof applies OpenAI's Theorem B to a double cover of a torus. We use the signs of the three coordinates to exclude the geometric exceptional locus. With a positive integer shift $N$ in place of one, the smallest exponent is $O(\log(2N))$. For a common exponent and any rational shift other than zero or $\pm1$, the same height bound holds without a sign restriction on the entries.

**Theorem 1.** Assume Theorem B of OpenAI [OAI]. There exists an integer $k_0$ such that, for all $p,q,r\ge k_0$, no three pairwise distinct positive rational numbers $a,b,c$ satisfy

$$
ab+1=u^p,\quad ac+1=v^q,\quad bc+1=w^r,\qquad u,v,w\in\mathbb Q.
$$

In particular, for each sufficiently large common exponent $k$, the maximum size of a positive rational or positive integral $k$-th power Diophantine tuple is two: the pair $1,2^k-1$ attains this bound. The proof gives no numerical threshold and does not decide the case $k=5$.

Bugeaud and Dujella [BD, p. 1] asked about triples of positive integers with $ab+1,ac+1,bc+1$ all $k$-th powers, giving examples for $k=3,4$. Fuchs and Schönauer [FS] consider triples with a prescribed form of the smallest entry. With signs allowed and zero counted as a power, there are infinitely many rational triples for every $k$ [BST, Theorem 2.1]. The positivity restriction is therefore important. Positive rational triples exist in infinite families for $k=4$ [A, Theorem 1].

## 1. A double cover of a torus

Let $T=\mathbb G_m^3$ with coordinates $x_1,x_2,x_3$ and set

$$
V=\{(x_1,x_2,x_3,s)\in T\times\mathbb A^1:
 s^2=(x_1-1)(x_2-1)(x_3-1)\}.
$$

The projection $\pi:V\to T$ is finite since its equation is monic in $s$. We retain the branch divisors $x_i=1$ in $V$. The right side is not a square, and $V$ is normal: it is a hypersurface whose singular locus, where at least two $x_i$ equal $1$ and $s=0$, has codimension two. Let $X$ be the normalization of $(\mathbb P^1)^3$ in the function field of $V$. The finite map $\pi$ extends to $X$, and the inverse image of $T$ is $V$. Put $\Delta=X\setminus V$ and $H=\pi^*\mathcal O(1,1,1)$, which is ample.

For this pair, $E(X,\Delta)$ is the union of $\Delta$ and all positive-dimensional subvarieties meeting $V$ that fail to be of log general type relative to $\Delta$. On a log resolution $f:Z\to Y$ of such a subvariety, the criterion for log general type is that $K_Z+(f^{-1}\Delta)_{\rm red}$ be big.

**Lemma 2.** Suppose $P\in V(\mathbb C)$ has pairwise distinct real coordinates $x_i(P)>1$. Then $P\notin E(X,\Delta)$ in the notation of [OAI, §1.3].

*Proof.* We first record why a subvariety of the cover that fails to be of logarithmic general type forces an identity on a one-dimensional torus. Let $Y\subset X_{\mathbb C}$ be an irreducible closed subvariety of positive dimension through $P$. The normalization $W$ of $Y\cap V$ maps finitely to $T$. If $Y$ is not of log general type relative to $\Delta$, the logarithmic Kodaira dimension of $W$ is less than $\dim W$. Here the boundary on a log resolution is precisely the inverse image of $\Delta$ with its reduced structure.

Use Kawamata's theorem [K, Theorem 27] in the form proved by Fujino [F, Lemma 10.3, Step 1]. As $W$ has a finite map to $T$, its logarithmic Kodaira dimension is nonnegative by that theorem. In its log Iitaka fibration, a sufficiently general fibre maps onto a translate of a fixed positive-dimensional subtorus $B\subset T$. The Stein factor of this map is a finite étale cover of that translate, hence itself a torus after choosing an origin. The fibre is taken on a proper birational modification of $W$, and the regular function $s$ on $W$ pulls back to the fibre and descends to its Stein factor by the defining direct-image property. This uses the algebraic description in Step 1, not an assumption that an analytic trivialization is algebraic.

Choose a nonzero integer vector $v=(v_1,v_2,v_3)$ such that $t\mapsto(t^{v_1},t^{v_2},t^{v_3})$ is a cocharacter of $B$. After multiplying $v$ by some positive integer $e$, it lifts through the isogeny on the fibre. Translating the lifted cocharacter through a point above $Q$ and restricting $s$ to it shows that, for a Zariski-dense set of $Q\in Y\cap V$, with $b_i=x_i(Q)$,

$$
\prod_{i=1}^3 (b_i t^{e v_i}-1)
$$

is a square in $\mathbb C(t)$. The integer $e$ may depend on the fibre. The power map is étale on $\mathbb C^\times$, so each nonzero root of $\prod_i (b_i t^{v_i}-1)$ has even multiplicity unless the product vanishes identically. In either case $\prod_i (b_i t^{2v_i}-1)$ is a square Laurent polynomial: doubling the exponents also removes any parity obstruction at zero and infinity.

This last condition holds at every point of $Y\cap V$, including special points. Indeed, multiply by a fixed even power of $t$ large enough to clear all negative exponents. In the vector space of polynomials of degree at most $2M$ for sufficiently large $M$, squares form a closed cone, since the map $[Q]\mapsto[Q^2]$ from projective polynomials of degree at most $M$ has closed image. The cone includes the zero polynomial. Its inverse image under our coefficient map is closed and contains a dense subset.

Set $b_i=x_i(P)>1$. Each nonconstant binomial $b_it^{2v_i}-1$ has simple nonzero roots and exactly one positive real root. A square cannot have an odd total multiplicity of positive real roots, so exactly two of the three binomials must be nonconstant. Their sets of complex roots must coincide. The number of roots gives $|v_i|=|v_j|$, and equality of the sets then forces $b_i=b_j$ or $b_i b_j=1$. Neither is possible. Thus no such $Y$ fails logarithmic general type. This argument applies also to $Y=X$, so the pair itself is of log general type. $\square$

## 2. A height bound for three powers

*Proof of Theorem 1.* Put $(x_1,x_2,x_3)=(ab+1,ac+1,bc+1)$ and $s=abc$. The identity $(ab)(ac)(bc)=(abc)^2$ places this rational point on $V$, with distinct $x_i>1$. Write $h$ for the absolute logarithmic height. By Lemma 2, [OAI, Theorem B] with degree bound one gives, for some fixed $\lambda>0$ and $C$,

$$
\lambda\sum_{i=1}^3 h(x_i)\le N^{(1)}_{\mathbb Q}(\Delta,P)+C.
$$

The boundary is the inverse image of the coordinate zeros and poles. Thus away from finitely many fixed primes the truncated count records precisely the union of the prime divisors of the numerators and denominators of the three $x_i$. Equivalently, embed the graph of $\pi$ by Segre and use as a support test the inverse image of the coordinate boundary. A prime of contact contributes $\log p$ once, even when several coordinates have nonzero valuation. In particular the count involves the coordinates $x_i$, not $x_i-1$. For the powers in the statement, the count is at most $2(h(u)+h(v)+h(w))+O(1)$, since taking a power does not change the support. Letting $m=\min(p,q,r)$ and $L=\sum_i h(x_i)$ gives

$$
\lambda L\le 2L/m+O(1).
$$

But $L\ge m\log 2$ since at least one rational root has absolute value exceeding one. This is impossible for sufficiently large $m$. $\square$

## 3. A variable positive shift

**Corollary 3.** Assume [OAI, Theorem B]. Let $N$ be a positive rational number. If distinct positive rationals $a,b,c$ satisfy

$$
ab+N=u_1^{k_1},\qquad ac+N=u_2^{k_2},\qquad bc+N=u_3^{k_3}
$$

with rational $u_i$ and positive integer exponents, then $\min_i k_i\ll 1+h(N)$ with an absolute implied constant. In particular, the bound is $O(\log(2N))$ for positive integers $N$.

*Proof.* Put $x_i=u_i^{k_i}/N$ and $s=abc/N^{3/2}$. These coordinates define a point on the same cover $V$, with distinct $x_i>1$. Write $N=A/B$ in lowest terms. The field $F$ of this point is $\mathbb Q(\sqrt{AB})$, possibly $\mathbb Q$, so $[F:\mathbb Q]\le2$ and

$$
\frac{\log|\operatorname{Disc}F|}{[F:\mathbb Q]}
\le \tfrac12\log(4AB)\le h(N)+\log 2.
$$

The normalized count over $F$ above a rational prime $\ell$ is at most $\log\ell$. Outside a fixed finite set, a prime of contact divides $AB$ or a numerator or denominator of some $u_i$. Thus, writing $R=\sum_i h(u_i)$ and $L=\sum_i h(x_i)$, Theorem B with degree bound two gives

$$
\lambda L\le 2R+3h(N)+O(1)
$$

for a fixed $\lambda>0$, by Lemma 2 and $\log(AB)\le2h(N)$. On the other hand, $m=\min_i k_i$ satisfies $mR\le L+3h(N)$ because $u_i^{k_i}=Nx_i$. Hence

$$
(\lambda m-2)R\le (3+3\lambda)h(N)+O(1).
$$

The shifted products are positive and distinct, so at most one equals $1$. Consequently $R\ge\log 2$, which proves the bound. $\square$

## 4. Signed triples with a general rational shift

**Corollary 4.** Assume [OAI, Theorem B]. Let $N\in\mathbb Q\setminus\{0,1,-1\}$. If $a,b,c$ are distinct nonzero rationals and $ab+N,ac+N,bc+N$ are all $k$-th powers in $\mathbb Q$, then $k\ll 1+h(N)$, with one absolute implied constant. The common exponent $k$ need not be even. This does not assert the same bound for distinct exponents.

*Proof.* Let $r\in\{2,3\}$ be the number of nonzero shifted products; they are distinct. Divide each by $N$, obtaining $b_1,\ldots,b_r\in\mathbb Q^\times\setminus\{1\}$. With $s=abc/N^{3/2}$, the point belongs to the fixed cover
$$
s^2=(-1)^{3-r}\prod_{i=1}^r(b_i-1)
$$
of the $r$-dimensional torus. The point is defined over $\mathbb Q(\sqrt N)$, allowing an imaginary quadratic field. In each of the two cases compactify by normalization over $(\mathbb P^1)^r$ with boundary above the torus boundary, as in Section 1. The algebraic argument of Lemma 2, including the closed cone of squares, applies to either cover: a point in the geometric exceptional locus off the boundary must satisfy
$$
\prod_{i=1}^r (b_i t^{2v_i}-1)\in\mathbb C[t,t^{-1}]^2
$$
for some nonzero $v\in\mathbb Z^r$. Here the constant sign can be absorbed into a square over $\mathbb C$. Both pairs are of log general type: choose distinct $b_i>1$ and apply the positive-root argument of Lemma 2 to the pair itself.

Outside the exceptional locus, the proof of Corollary 3 goes through with absolute numerator in the discriminant estimate and sums over the $r$ nonzero labels. At least one of the roots of these nonzero distinct shifted products has height at least $\log 2$: for odd $k$ the only possible exception would be $r=2$ and the two nonzero shifted products $1,-1$. In that exception $\sum_i h(b_i)=2h(N)$ gives no bound on $k$, so we treat it directly. In all other cases the height bound yields $k\ll 1+h(N)$.

For a point in the exceptional locus, omit the nonzero constant factors and put $d_i=b_i^{\operatorname{sgn}(v_i)}$ for the remaining factors. Their root sets are cosets of $\mu_{2|v_i|}$ with equations $t^{2|v_i|}=1/d_i$. Each root is simple in each factor and must occur exactly twice. If there are two factors, their root sets coincide, so the two labels are equal or reciprocal. Equality is excluded. For three factors, the largest coset is partitioned by its two intersections with the others. Each intersection is nonempty: otherwise the largest coset is contained in one other coset of no larger size, and the remaining coset has no possible partner. Each is a coset of a proper subgroup of the largest group, hence each has half its size. Their sizes are the greatest common divisors of the corresponding group orders, so the two smaller groups each have half the order of the largest and their cosets partition it. Squaring the equations of the two smaller cosets shows that $d_3=d_1^2$ after labeling the largest coset by 3.

Take a prime $p$ with $v_p(N)\ne0$. The relation $b_i b_j=1$ in the two-factor case forces $k\mid 2v_p(N)$. The relation $b_3^{\pm1}=b_1^{\pm2}$ in the three-factor case forces $k$ to divide a nonzero multiple of $v_p(N)$ of absolute value at most $3|v_p(N)|$. Thus in either case $k\le 3h(N)/\log 2$.

Finally, the omitted possibility of shifted products $0,1,-1$ cannot arise for rational $N$ with $|N|\ne1$. Indeed it would give $(abc)^2=(-N)(1-N)(-1-N)=N(1-N^2)$. The rational curve test here is the elliptic curve $y^2=x^3-x$ with $x=-N$. A nonzero $y$ gives a rational right triangle of area $1$, with legs $|(x^2-1)/y|$ and $|2x/y|$ and hypotenuse $|(x^2+1)/y|$. [Fermat's right-triangle theorem](https://kconrad.math.uconn.edu/ross2007/congnumber.pdf#page=3) excludes this. $\square$

## 5. Dependence on the number field

For the original shift $N=1$, Theorem 1 remains true over any *fixed* real number field $K$. Apply Theorem B over $K$ with degree bound one, absorbing the fixed discriminant into the constant and normalizing the truncated count by $[K:\mathbb Q]$. Northcott’s theorem gives a positive lower bound for the height of an element of $K$ of absolute value greater than one at the chosen embedding. Degree alone cannot replace the field in this assertion. For instance, given any $k$, take $x_1=2^k,x_2=3^k,x_3=5^k$ and $s=\sqrt{\prod_i(x_i-1)}$. Then $a=s/(x_3-1), b=s/(x_2-1), c=s/(x_1-1)$ are pairwise distinct positive numbers in a real field of degree at most two. Their shifted pair products are exactly the three $x_i$. Here the point includes $s$, while the small roots $2,3,5$ alone do not generate its field in general.

## Related results

Corvaja and Zannier [CZ, Theorem 1.3] classify triples of nonzero complex polynomials, not all constant, with exponents at least $864$. Their theorem concerns a function field and does not apply to triples of rational numbers. For comparison, Corollary 7.4 of the withdrawn preprint [Al] gives a conditional size bound $U_k+s_k$ for tuples with a fixed exponent and variable shift. Its Lemma 8.3 bounds the second smallest of five positive integers under large-exponent hypotheses. Neither statement excludes three positive rational entries in the range of Corollary 3.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identified the problem in the literature, developed the reduction and drafted this note. Alexey Kravatskiy directs the project and curates the results.

## References

* [BD] Y. Bugeaud and A. Dujella, [On a problem of Diophantus for higher powers](https://web.math.pmf.unizg.hr/~duje/pdf/budu.pdf), *Math. Proc. Cambridge Philos. Soc.* **135** (2003), introduction and Theorem 1.
* [BST] G. Batta, M. Szikszai and S. Tengely, [Higher power rational Diophantine tuples](https://doi.org/10.1007/s11139-025-01209-0), *Ramanujan J.* **68** (2025), 63.
* [A] A. Andrašek, [On Regular Higher Power Rational Diophantine Triples](https://arxiv.org/abs/2604.17018), April 2026.
* [FS] C. Fuchs and M. Schönauer, [On $k$-th power Diophantine triples of the form $\{a^k,b,c\}$](https://arxiv.org/abs/2604.24650), April 2026. Theorem 1.1 treats a prescribed form of the smallest entry for every $k\ge3$.
* [CZ] P. Corvaja and U. Zannier, [An $abcd$ theorem over function fields and applications](https://www.numdam.org/item/BSMF_2011__139_4_437_0.pdf#page=7), *Bull. Soc. Math. France* **139** (2011), 437–454.
* [Al] F. Alderliefste, [withdrawn preprint 2612.00882v1](https://hexagonmath.org/2612.00882v1), 9 December 2026. See the [original version, Corollary 7.4 and Lemma 8.3](https://hexagonmath.org/pdf/2612.00882v1#page=20).
* [K] Y. Kawamata, [Characterization of abelian varieties](https://www.numdam.org/article/CM_1981__43_2_253_0.pdf#page=21), *Compositio Math.* **43** (1981), Theorem 27.
* [F] O. Fujino, [On quasi-Albanese maps](https://www.math.kyoto-u.ac.jp/~fujino/quasi-albanese.pdf#page=36), Lemma 10.3 and Step 1 of its proof, pp. 36–37. This gives a proof of [K, Theorem 27].
* [OAI] OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), December 2026, Theorems A and B and definition of the geometric exceptional locus at pp. 3–4.
