# Radicals of Products of Disjoint Blocks of Consecutive Integers

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Fix the number $r\ge2$ of disjoint blocks of consecutive positive integers and their individual lengths $k_i\ge3$. We deduce from the truncated Vojta inequality a lower bound for the radical of their product $P$. Its exponent strictly exceeds the reciprocal of $\sum_i k_i/(k_i-1)$. In particular, if every length is at least $r+1$, only finitely many products are perfect powers of exponent at least $r+1$, even when the exponent varies. The strict improvement comes from comparing the residues of two rational differentials on exceptional curves.

## Statement and scope

For positive integer starts $x_i$ and fixed integer lengths $k_i\ge3$, write

$$
I_i=\{x_i,\ldots,x_i+k_i-1\},\qquad
 P_i=\prod_{a\in I_i}a,\qquad P=\prod_{i=1}^r P_i,\qquad
 \operatorname{rad}(P)=\prod_{p\mid P,\ p\ \mathrm{prime}}p.
$$

**Theorem 1.** Assume the truncated Vojta inequality of [4, Theorem A]. For every integer $r\ge2$ and every choice of $k_1,\ldots,k_r\ge3$ there are constants $\delta>0$ and $P_0$ depending only on these lengths such that whenever the $I_i$ are pairwise disjoint and $P>P_0$,

$$
\operatorname{rad}(P)>P^{\rho_r+\delta},
 \qquad \rho_r=\left(\sum_{i=1}^r\frac{k_i}{k_i-1}\right)^{-1}.
$$

**Corollary 2.** Under the same assumption, if all $k_i\ge r+1$, only finitely many admissible tuples of starts give $P=z^e$ for integers $z>1$ and $e\ge r+1$. This remains true if every prime divisor of $P$ is merely required to occur with exponent at least $r+1$.

**Proof.** We have $\sum_i k_i/(k_i-1)\le r+1$. Thus $\rho_r\ge1/(r+1)$, whereas the multiplicity requirement gives $\operatorname{rad}(P)^{r+1}\le P$. Bounded $P$ allows only finitely many starts.

Erdős and Graham [1, p. 337] asked when products of disjoint blocks can be squares or higher powers. Skałba [3, Theorem 2] constructs powers for a fixed common length and prime exponent, allowing the number of blocks to vary. For squares he also treats any fixed number of blocks of length three [3, Theorem 1]. Bauer and Bennett [2, Theorem 2.1] give infinite square families for two blocks of length three and discuss finiteness for two lengths at least four. Our result concerns higher powers. It gives no numerical cutoff or uniformity as the lengths or $r$ vary.

## The exceptional curves

We first prove Theorem 1 for $r=2$. Denote the lengths by $k\le l$, the starts by $x,y$, and the exponent $\rho_2$ by $\rho$. If the assertion fails, choose a sequence of admissible pairs with $P\to\infty$ and

$$
\limsup\frac{\log\operatorname{rad}(P)}{\log P}\le\rho<\tfrac12.
$$

We use [4, Theorem A] only for rational points on a smooth projective integral variety $W$ over $\mathbf Q$. For a reduced divisor $D$ with geometric normal crossings, an ample line bundle $A$ and rational $\epsilon>0$, it gives

$$
h_{K_W+D}(u)\le N^{(1)}(D,u)+\epsilon h_A(u)+O(1)
$$

outside a proper closed set. Heights are logarithmic. In the truncated count each prime of contact with $D$ outside a fixed finite set contributes $\log p$ just once, even at a crossing.

Put $U=x+k-1$, $V=y+l-1$ and $F_j(T)=\prod_{a=0}^{j-1}(T-a)$. Thus $P=F_k(U)F_l(V)$ and $\log P=k h(U)+l h(V)+O(1)$. On $\mathbf P^1\times\mathbf P^1$ take the vertical and horizontal fibers at the respective roots and infinity. They have simple normal crossings and $K_W+D$ has bidegree $(k-1,l-1)$. Integrality excludes contact with infinity, and all other contacts lie over primes dividing $P$. Taking $A=\mathcal O(1,1)$ and $\epsilon=1/4$ gives, off the exceptional set,

$$
\log\operatorname{rad}(P)\ge(k-5/4)h(U)+(l-5/4)h(V)-O(1)
 \ge (7/12)\log P-O(1).
$$

Since $\rho<1/2$, a subsequence lies on a single curve in the exceptional set. Discard the finitely many isolated points, singularities and intersections of distinct geometric components. A geometric component containing infinitely many rational points is Galois stable, so we take the curve geometrically irreducible over $\mathbf Q$.

Siegel's theorem on integral points gives genus zero and at most two geometric points at infinity on the smooth projective normalization. Indeed, the same conclusion follows from [4, Theorem A]: with the reduced union of the poles as boundary, integral values exclude all contacts outside a fixed finite set, since the coordinate maps extend to morphisms of models after omitting finitely many primes. Positive log canonical degree would then bound height. A smooth rational point identifies the normalization with $\mathbf P^1$. Write

$$
U=X(t),\quad V=Y(t),\qquad m=\deg X,\quad n=\deg Y,
$$

where $m,n$ are not both zero and a constant has degree zero.

**Lemma 3.** Let $D$ now be the reduced union of the poles of $X,Y$ and the zeros of $F_k(X),F_l(Y)$, without cancelling common zeros against poles of the other factor. Write $d$ for its geometric cardinality. Then

$$
\rho(km+ln) \ \ge\ d-2\ \ge\ \max\{(k-1)m,(l-1)n\}.
$$

**Proof.** Use homogeneous presentations of $X,Y$ having good reduction away from finitely many primes. A parameter giving integral values cannot reduce to a pole; any remaining boundary contact gives a prime dividing $P$. Hence $N^{(1)}(D,t)\le\log\operatorname{rad}(P)+O(1)$. Functoriality gives $\log P=(km+ln)h(t)+O(1)$. Apply the input on $\mathbf P^1$ with this $D$. The exceptional set is finite for every $\epsilon$; divide by $h(t)$, use the assumed upper bound for the radical and let $\epsilon\downarrow0$.

If $m>0$, write $s_X$ for the number of poles of $X$. Of its total ramification $2m-2$, exactly $m-s_X$ occurs at poles. Thus at least $(k-1)m+2-s_X$ distinct points lie over the $k$ roots. Adding the $s_X$ poles gives $d-2\ge(k-1)m$. The same argument applies to $Y$. A constant contributes zero to the maximum.

## The two coverings at equality

Set $M=\max\{(k-1)m,(l-1)n\}$. We have

$$
km+ln\le \left(\frac{k}{k-1}+\frac{l}{l-1}\right)M=M/\rho.
$$

Lemma 3 forces equality throughout. Thus $(k-1)m=(l-1)n=M>0$. Each inverse image of the respective finite roots and infinity equals $D$, and neither map ramifies outside those fibers.

The pole sets coincide. If their union consists of two rational points, move them to zero and infinity by a rational change of parameter. Both maps are Laurent polynomials. For a map with a pole at infinity, clearing denominators in its equation with an integral value gives an integer polynomial in $t$ with fixed nonzero leading coefficient. The rational root theorem bounds the denominator of $t$. A map with a pole at zero similarly bounds the denominator of $1/t$, leaving only finitely many parameters.

Thus there is one pole or a conjugate pair. Write $s$ for their number. Each map is nonconstant and defined over $\mathbf Q$, so each has all $s$ poles, of orders $m/s$ for $X$ and $n/s$ for $Y$. A subsequence of real parameters approaches a real pole by compactness and unboundedness, ruling out a nonreal pair. Along a real half-arc approaching that pole both coordinates tend to positive infinity.

For unramified coverings of these punctured spheres with the stated pole conditions, Venkat [5, Proposition D.1] bounds the degree of the joint plane image by two. His question concerns equality of prime supports. Here we use the positive real branch and compare differentials directly, without invoking the classification of conics.

**Lemma 4.** For $j\ge3$ put

$$
\lambda_j=\frac{(j-1)(j-1)!}{2^{j-1}}\frac{dT}{F_j(T)},
 \qquad b_{j,i}=\frac{j-1}{2^{j-1}}\binom{j-1}{i}\quad(0\le i<j).
$$

Then $X^*\lambda_k=Y^*\lambda_l$.

**Proof.** The residue of $\lambda_j$ at $i$ is $(-1)^{j-1-i}b_{j,i}$. The pullbacks have identical divisors. At each point of $D$ other than the common poles, each form has a simple pole, with residue multiplied by the local degree. At each common pole each form vanishes to order $M/s-1$, and there are no other zeros since there is no other ramification. Their ratio is a nonzero constant.

For every $i$, the absolute residues over the whole fiber $X=i$ sum to $mb_{k,i}$ since the local degrees sum to $m$. The total is $m\sum_i b_{k,i}=m(k-1)=M$, and likewise for $Y$. Thus the ratio has modulus one. For $u>0$ a real local parameter on the chosen half-arc, write $X\sim A u^{-m/s}$ and $Y\sim B u^{-n/s}$ with $A,B>0$. Both pullbacks have negative real leading coefficients in $u$, so their ratio is one.

If $k=l$, integrate $\lambda_k$ from infinity to $b>k-1$. This gives a strictly increasing function $J(b)$. By Lemma 4, $J(X)-J(Y)$ is constant along the half-arc and tends to zero at the pole. Hence $X=Y$, contrary to disjointness.

## Unequal lengths

Suppose $k<l$. The smallest residue modulus $b_{j,0}=b_{j,j-1}=(j-1)/2^{j-1}$ decreases strictly for $j\ge3$. At any point over $Y=0$ or $Y=l-1$, the shared puncture and pole sets imply $X=i$ for some $0\le i<k$. With local degrees $e_X,e_Y$, Lemma 4 gives

$$
e_Y b_{l,0}=e_X b_{k,i}\ge b_{k,0}>b_{l,0}.
$$

Hence both endpoint fibers of $Y$ consist entirely of ramified points. Each uses at least $n/2$ of the ramification: it has at most $n/2$ distinct points with local degrees summing to $n$. The total ramification away from poles is $2n-2-(n-s)=n+s-2\le n$. This forces $s=2$ and all endpoint indices $e_Y=2$. In particular

$$
\frac{2(l-1)}{(k-1)2^{l-k}}=\frac{2 b_{l,0}}{b_{k,0}}
        =e_X\binom{k-1}{i}
$$

is a positive integer. For $l=k+1$ the left side is $k/(k-1)$, strictly between one and two. For $l=k+2$ it is $(k+1)/(2(k-1))\le1$, with equality only at $k=3$. It decreases strictly as $l$ increases. Only $(k,l)=(3,5)$ remains.

Write $A=X-1$ and $B=Y-2$. Then

$$
X^*\lambda_3=\tfrac12\,d\log\frac{A^2-1}{A^2},\qquad
 Y^*\lambda_5=\tfrac14\,d\log\frac{(B^2-4)B^6}{(B^2-1)^4}.
$$

Indeed, before scaling, the logarithmic differentials on the target lines have residues $1,-2,1$ and $1,-4,6,-4,1$ at the successive finite roots. Both are regular at infinity. After scaling, the residues agree with those of the respective $\lambda_j$, and the projective line has no nonzero regular differential. By Lemma 4,

$$
(1-A^{-2})^2=\frac{(B^2-4)B^6}{(B^2-1)^4};
$$

the ratio is constant and tends to one at a common pole. Thus the rational function

$$
S=(1-A^{-2})\frac{(B^2-1)^2}{B^3}
    \qquad\text{satisfies}\qquad S^2=B^2-4.
$$

At every pole of $B$, the function $A$ also has a pole, so $S/B=(1-A^{-2})(1-B^{-2})^2$ tends to one. Consequently $B+S$ has a pole there. Elsewhere $S$ is regular by its square identity, and $(B+S)(B-S)=4$ excludes any zero of $B+S$. This contradicts the equality of the degrees of the pole and zero divisors of a rational function on the projective line. The two-block case is proved.

## Any fixed number of blocks

Suppose Theorem 1 fails for fixed lengths $k_1,\ldots,k_r$ with $r>2$. Take a sequence with $P\to\infty$ and

$$
\limsup\frac{\log\operatorname{rad}(P)}{\log P}\le \rho_r.
$$

For each $i$ set $U_i=x_i+k_i-1$, so $P_i=F_{k_i}(U_i)$. Apply [4, Theorem A] to the projective line with the $k_i$ roots of $F_{k_i}$ and infinity. At integral endpoints all contacts outside a fixed bad set are over primes dividing $P_i$. Thus for every rational $\epsilon>0$,

$$
(k_i-1-\epsilon)h(U_i)\le \log\operatorname{rad}(P_i)+O_\epsilon(1)
                   \le\log\operatorname{rad}(P)+O_\epsilon(1),
$$

where the finitely many exceptional coordinate values are absorbed into the constant. Dividing by $\log P$ and then letting $\epsilon$ decrease to zero gives

$$
\limsup a_i\le\rho_r,\qquad a_i=\frac{(k_i-1)h(U_i)}{\log P}.
$$

On the other hand, $\log P_i=k_i h(U_i)+O(1)$ gives

$$
\sum_i\frac{k_i}{k_i-1} a_i=1+o(1)
          =\rho_r\sum_i\frac{k_i}{k_i-1}+o(1).
$$

All weights are positive and there are finitely many indices, so every $a_i$ tends to $\rho_r$. A fixed deficit in one coordinate could not be compensated by the others.

Choose distinct $i,j$ and put $\rho_{ij}=(k_i/(k_i-1)+k_j/(k_j-1))^{-1}$. Then

$$
\frac{\log(P_iP_j)}{\log P}\longrightarrow\frac{\rho_r}{\rho_{ij}}>0.
$$

Since $\operatorname{rad}(P_iP_j)\le\operatorname{rad}(P)$, it follows that

$$
\limsup\frac{\log\operatorname{rad}(P_iP_j)}{\log(P_iP_j)}\le\rho_{ij}.
$$

These two blocks are disjoint and their product tends to infinity. This contradicts the strict two-block bound, proving Theorem 1.

## Acknowledgment
OpenAI Dot developed the argument and assisted with checking and writing this note.

## References

1. P. Erdős and R. L. Graham. [*On products of factorials*](https://users.renyi.hu/~p_erdos/1976-25.pdf#page=1). Bull. Inst. Math. Acad. Sinica 4 (1976), 337–355.

2. M. Bauer and M. A. Bennett. [*On a question of Erdős and Graham*](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf). L'Enseignement Mathématique (2) 53 (2007), 259–264.

3. M. Skałba. [*Products of disjoint blocks of consecutive integers which are powers*](https://doi.org/10.4064/cm98-1-1). Colloq. Math. 98 (2003), 1–3.

4. OpenAI. [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269). Preprint, 11 December 2026, Theorem A, commit 0a7d702.

5. S. Venkat. [*Equal prime divisors in disjoint blocks of consecutive integers*](https://hexagonmath.org/pdf/2611.00599v1#page=33). Hexagon preprint 2611.00599v1 (2026), Appendix D.
