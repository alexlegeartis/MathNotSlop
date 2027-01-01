# Sharp integrability assumptions for Carlson product inequalities (2003)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027.

## Abstract

We prove that the simplex conjectured by Larsson in 2003 is exactly the universal parameter region for his Carlson product inequality, including positive exponents below one and the infinite exponent. The obstruction comes from a lattice hyperplane on which both endpoint weights equal one. For a fixed triple of weights we also characterize validity by a weak norm after a change of measure when the endpoint exponents differ, and by strong norms on dyadic shells when they coincide.

Let $(Z,\mu)$ be a measure space, let $0<\theta<1$, and let $p,p_0,p_1\in(0,\infty]$. Throughout, put
$$
 d=1/p,\qquad d_0=1/p_0,\qquad d_1=1/p_1,
 \qquad e=1/q=d-\theta d_0-(1-\theta)d_1\ge0,
$$
using $1/\infty=0$. For finite measurable weights $w\ge0$, $w_0,w_1>0$, we ask whether there exists a finite constant $A$ such that
$$
 \|wf\|_p\le A\|w_0f\|_{p_0}^{\theta}\|w_1f\|_{p_1}^{1-\theta}.
 \tag{1}
$$
It suffices to consider nonnegative measurable $f$, since all three norms depend only on $|f|$. We test on functions with both endpoint norms finite. Equivalently, if $H_0,H_1>0$ are arbitrary finite upper bounds for the endpoint norms, then the left-hand side is at most $A H_0^\theta H_1^{1-\theta}$. This formulation includes zero endpoint norms by decreasing the positive upper bounds to the actual norms.

Larsson [1, Theorem 5, pp. 61–62] established sufficiency of a simplex of coordinate integrability exponents for the product version of (1). In Remark 8 he conjectures that the simplex (17) is

> the largest possible parameter region in which we can prove the Carlson type inequality (18).
>
> [Larsson (2003), p. 78, Remark 8](https://files.ele-math.com/articles/mia-06-06.pdf#page=24).

Remark 7 gives part of the obstruction for two factors and equal endpoint powers. Remark 9 asks for necessary and sufficient conditions on general fixed weights. We settle the universal product question, and give exact fixed-weight criteria in the reciprocal-exponent range specified above. The lattice obstruction makes the two endpoint weights cancel on a large set, allowing its cardinality to compete with coordinate decay.

## The universal product region

Write $Z=\prod_{i=1}^{n}Z_i$, where the factors are $\sigma$-finite, and give it the product measure. Let
$$
 w=\prod_i w_i,\qquad w_j=\prod_i w_{ji}\quad (j=0,1),
 \qquad B_i=\frac{w_i}{w_{0i}^{\theta}w_{1i}^{1-\theta}}.
$$
For $1\le i\le k\le n$, suppose $B_i\in L^{s_i}$ and that the shells
$$
 E_{im}=\{2^m\le w_{0i}/w_{1i}<2^{m+1}\},\qquad m\in\mathbb Z,
$$
have uniformly bounded measures as $m$ varies. Require $B_i\in L^q$ for the remaining factors.

**Theorem 1.** For every fixed $0\le k\le n$ these hypotheses guarantee (1) for every admissible choice of spaces and weights if and only if
$$
 s_i\ge q\quad(1\le i\le k),\qquad
 \sum_{i=1}^k\frac1{s_i}\ge\frac{k-1}{q}.
 \tag{2}
$$

**Proof.** Sufficiency is Larsson's Theorem 5 [1, pp. 61–62, (17)–(18)], with the $\sigma$-finiteness assumption preceding Theorem 3 on p. 59. If $n=0$ the empty product is a single point of mass one and (1) holds with $A=1$.

For necessity, begin with a bad coordinate, say $s_i<q$. Choose
$$
 e<b<1/s_i.
$$
Give the nonnegative integers the masses $\mu\{j\}=2^{-j}$, take both endpoint weights equal to one, and take the target weight $2^{bj}$. The measure is finite, so the shell condition holds; the target weight is in $L^{s_i}$ because
$$
 \sum_{j\ge0}2^{-j}2^{bs_i j}<\infty.
$$
All other factors may be single points of mass one with weights one. Testing the indicator of the atom $j$ gives a ratio in (1) equal to $2^{(b-e)j}$, which tends to infinity. This also covers $q=\infty$.

It remains to consider failure of the sum condition. This requires $k\ge2$ and $q<\infty$. Choose
$$
 a_i=\frac1{s_i}+\delta,\qquad
 \delta=\frac{(k-1)/q-\sum_i1/s_i}{2k}>0.
$$
Thus $a_i>1/s_i$ and $D=\sum_i a_i<(k-1)/q$. Give each active factor the integers with counting measure and set
$$
 w_{0i}(j)=2^{(1-\theta)j},\qquad
 w_{1i}(j)=2^{-\theta j},\qquad
 w_i(j)=(1+|j|)^{-a_i}.
$$
Their endpoint ratio is $2^j$, hence each shell is a singleton. The endpoint geometric mean is one, so $B_i=w_i\in L^{s_i}$ by the choice of $a_i$ (or boundedness when $s_i=\infty$).

For $N\ge0$ take the test function to be the indicator of
$$
 F_N=\left\{ (j_1,\ldots,j_k):
   0\le j_i\le N\ (2\le i\le k),\quad
   j_1=-\sum_{i=2}^{k}j_i\right\}.
$$
This is the key choice: the sum of all coordinates vanishes, and hence both product endpoint weights equal one on $F_N$. Independently choosing the last $k-1$ coordinates gives exactly $(N+1)^{k-1}$ points. Each coordinate has absolute value at most $(k-1)N$, so the product target weight is at least $[k(N+1)]^{-D}$ on the whole set. Consequently the ratio in (1) is at least
$$
 k^{-D}(N+1)^{(k-1)/q-D}\longrightarrow\infty.
$$
This invalidates (1) for these fixed weights. When $n>k$, the additional factors are singletons of mass one, equivalently atoms at zero in integer coordinates, with all weights one. They leave the measure and all three norms unchanged. Thus the counterexamples work in each fixed product dimension. With $k=0$ the two inequalities in (2) are automatic, so no additional obstruction is needed. ∎

## Testing a fixed triple

Set $B=w/(w_0^\theta w_1^{1-\theta})$ without a product assumption. We first assume that $\mu$ is $\sigma$-finite.

**Theorem 2.** If $p_0\ne p_1$, define
$$
 D=(w_0/w_1)^{1/(d_0-d_1)},\qquad
 d\nu=D\,d\mu,\qquad b=BD^{-e}.
$$
Then (1) holds if and only if $b\in L^{q,\infty}(\nu)$, interpreted as $L^\infty$ when $q=\infty$.

If $p_0=p_1=r$, put $R=w_0/w_1$ and $E_m=\{2^m\le R<2^{m+1}\}$. Then (1) holds if and only if
$$
 M=\sup_{m\in\mathbb Z}\|B\mathbf 1_{E_m}\|_{L^q(\mu)}<\infty.
 \tag{3}
$$

For an arbitrary measure with at least one finite endpoint, the corresponding tests must hold with one common bound on all $\sigma$-finite measurable restrictions (using the restricted measure in each test, and the same weights and densities). With both endpoints infinite, (3) remains the global test on the original measure.

**Proof.** First suppose $d_0\ne d_1$. Positivity and finiteness of $D$ imply that $\nu$ is $\sigma$-finite and that its null sets and those of $\mu$ agree. Set
$$
 h=fw_0D^{-d_0}=fw_1D^{-d_1}.
$$
The two expressions agree by the definition of $D$. This is an invertible positive rescaling of the measurable functions. A change of measure gives
$$
 \|w_if\|_{L^{p_i}(\mu)}=\|h\|_{L^{p_i}(\nu)}\quad (i=0,1),
 \qquad \|wf\|_{L^p(\mu)}=\|bh\|_{L^p(\nu)}.
 \tag{4}
$$
For a finite exponent the identities follow by raising to that exponent and substituting the density; for infinity they follow from equality of null sets. In the last identity use $d=\theta d_0+(1-\theta)d_1+e$.

Apply (1), in the form (4), to indicators of finite nonnull measurable subsets $S\subset\{b>\lambda\}$ for $\lambda>0$. The three norms on such a set give
$$
 \lambda\nu(S)^e\le A.
$$
Intersecting the level set with an increasing finite-measure exhaustion gives the full weak bound on every nonnull level
$$
 \lambda\nu\{b>\lambda\}^{e}\le A\quad(\nu\{b>\lambda\}>0).
 \tag{5}
$$
When $e=0$, the bound at every nonnull level is exactly the assertion $b\le A$ almost everywhere.

Conversely, suppose (5) holds with a constant $K$. Write $H_i>0$ for finite upper bounds of the two norms of $h$. For the decreasing rearrangement
$$
 u^*(t)=\inf\{c\ge0:\nu\{u>c\}\le t\},\qquad t>0,
$$
the indicator estimate gives $h^*(t)\le H_i t^{-d_i}$; (5) gives $b^*(t)\le K t^{-e}$. Indeed, every level $c>Kt^{-e}$ has measure at most $t$, and the analogous argument for the strong norms uses the preceding indicator bound. This includes zero weak norm and infinity.

After interchanging the endpoints and replacing $\theta$ by $1-\theta$ if necessary, let $d_0>d_1$. Set $d_*=\theta d_0+(1-\theta)d_1$, so that $d=d_*+e>0$ and $d_1<d_*<d_0$. The classical Hardy–Littlewood rearrangement inequality [4, Lemma 2.1], applied to $b^p,h^p$, gives
$$
 \|bh\|_p^p\le K^p\int_0^\infty
 t^{-pe}\min(H_0t^{-d_0},H_1t^{-d_1})^p\,dt.
 \tag{6}
$$
Here $(u^p)^*=(u^*)^p$ because a strictly increasing positive power preserves the defining generalized inverse; this remains true for extended rearrangement values. The integral is finite: the two powers are balanced at
$$
 T=(H_0/H_1)^{1/(d_0-d_1)}.
$$
On $(0,T]$ use the second bound, and on $(T,\infty)$ use the first. Since $pe+pd_1<1<pe+pd_0$, evaluating the power integrals in (6) gives
$$
 H_0^{p\theta}H_1^{p(1-\theta)}
 \left(\frac1{p(d_*-d_1)}+\frac1{p(d_0-d_*)}\right).
$$
Taking the $p$-th root proves (1), with a constant depending only on the exponents and $K$. No triangle inequality is used, so both subunit endpoint powers and $q=\infty$ are included.

Now suppose $p_0=p_1=r$. Set $h=fw_0^\theta w_1^{1-\theta}$. Then the three norms are those of $Bh$, $hR^{1-\theta}$ and $hR^{-\theta}$, respectively. On the shell $E_m$,
$$
 R^{1-\theta}\le 2^{(1-\theta)(m+1)},\qquad
 R^{-\theta}\le 2^{-\theta m}.
$$
Because the ratio is bounded above and away from zero on a shell, any finite $L^r(E_m)$ function $h$ there yields finite endpoint norms by the inverse rescaling. Applying (1) to such functions yields
$$
 \|Bh\|_{L^p(E_m)}\le A\,2^{\theta(1-\theta)}
     \|h\|_{L^r(E_m)}.
 \tag{7}
$$
The norm of a multiplication operator from $L^r$ to $L^p$, where $1/p=1/r+1/q$, equals the $L^q$ norm of its multiplier. To see the lower bound without restrictions such as $r\ge1$, when $r,q<\infty$ test $h=B^{q/r}\mathbf1_S$ on a finite-measure set $S$ on which $B$ is bounded. The quotient is exactly $\|B\mathbf1_S\|_q$ if this norm is positive. Let these sets increase to the whole space, using $\sigma$-finiteness and finiteness of $B$. When $q=\infty$, use indicators of finite nonnull subsets of level sets; when $r=\infty$, use the constant function one. The upper bound is Hölder's inequality, applied after raising to the appropriate power if necessary. Applying this fact to (7) proves (3).

For the converse, let the bound in (3) be $M$, and take positive finite upper bounds $H_0,H_1$ for the norms of $hR^{1-\theta}$ and $hR^{-\theta}$. The lower and upper bounds on $R$ give on each shell
$$
 \|Bh\|_{L^p(E_m)}\le M\min(2^{-(1-\theta)m}H_0,
      2^{\theta(m+1)}H_1).
 \tag{8}
$$
This follows from Hölder on the shell and the two bounds for $\|h\|_{L^r(E_m)}$. The shells partition the space. If $p<\infty$, set $j=\lfloor\log_2(H_0/H_1)\rfloor$. For $m\ge j$ use the first term of the minimum in (8), and for $m<j$ use the second. In either case its $p$-th power is bounded by
$$
 2^p H_0^{p\theta}H_1^{p(1-\theta)}
      2^{-p\min(\theta,1-\theta)|m-j|}.
$$
The sum of these bounds is finite, independent of $j$. Summing the disjoint shell integrals in (8) therefore proves
$$
 \|Bh\|_p\le C_{\theta,p}M H_0^\theta H_1^{1-\theta}.
$$
If $M=0$ each shell contribution vanishes, so the same conclusion holds. If $p=\infty$, then $r=q=\infty$. The shell bound in (3) becomes the global almost-everywhere bound $B\le M$, and pointwise multiplication of the endpoint bounds proves the inequality directly.

Finally consider a measure that need not be $\sigma$-finite. Necessity on every $\sigma$-finite measurable restriction follows by extending its test functions by zero. The constants above in (5) and (7) depend only on $A$ and the exponents, so the restricted tests hold uniformly. Conversely, if one endpoint exponent $p_i$ is finite and its norm is finite, the sets $\{|fw_i|>1/j\}$ have finite measure by the indicator estimate. Their countable union contains the support of $f$, because $w_i>0$. The restricted measure on that union is $\sigma$-finite. On this single restriction all three norms agree with the original norms. The proved sufficient bounds depend only on the exponents and the uniform weak or shell bound, not on the restriction, giving (1).

If both endpoints are infinite, the shell indicator itself is an admissible test on any measure space. Applying (1) and the displayed shell upper bounds yields (3) on the original measure, without any $\sigma$-finiteness assumption. The sufficient part of the shell argument used only the disjoint partition and Hölder, and therefore also holds on that measure. This proves every stated case. ∎

## Related work

The one-factor sufficient condition and the balancing of small and large endpoint ratios already appear in Larsson and Persson [3, Theorem 1 and Remark 1]; their convention exchanges the two powers of the endpoint norms. The monograph of Larsson, Maligranda, Pečarić and Persson [2, Theorem 6.4 and Remark 6.7, p. 128] repeats the maximal-region question; their §9.9 (pp. 181–182, (9.10)–(9.11)) already observes invariance under absolutely continuous changes of measure. Our choice of density in the unequal-power case applies that observation to equalize the two endpoint weights. The fixed-weight criterion above uses ordinary rearrangement in the unequal-power case and uniform control on dyadic shells in the equal-power case. It decides existence of a finite constant, not its sharp value.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/202654840438378a8e44089172e2e1ef9a41d73f/results/analysis/larsson-carlson-product-simplex/lean) verifies both theorems with the actual product measure and extended Lebesgue norms, all stated powers including infinity, and the general-measure restrictions. The two established inputs are the sufficient implication of Larsson [1, Theorem 5] for positive finite product dimension and the two-function Hardy–Littlewood rearrangement inequality on $\sigma$-finite measure spaces [4, Lemma 2.1]. The latter is applied to nonnegative measurable functions raised to the positive power $p$. Product necessity and the equal-endpoint classification, including the arbitrary-measure cases, require neither input. Related prior Lean formalizations include the [Tau Ceti inequality for Schwarz rearrangement](https://github.com/TauCetiProject/TauCeti/blob/0cd6d2dfa0234c34a906974f211ac745f8479110/TauCeti/MeasureTheory/Function/SchwarzRearrangement.lean#L648) and its use in a [formalization of the real-line version](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2204.00148/Papers/arxiv_2204_00148/ThresholdAndRearrangement.lean#L549). These are not the arbitrary-measure Carlson classification and are not imported. Nineteen modules were independently replayed and thirteen axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the proofs and Lean code under Alexey Kravatskiy’s direction.

## AI Reviewers

AI reviewers checked the question, proof, inputs and Lean coverage. No human peer review.

## Revision history

The revised proof uses a countable atomic example and a finite lattice box. It clarifies the hypotheses and local tests without changing the conclusions. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/larsson-carlson-product-simplex/note.pdf).

## References

[1] Leo Larsson. A new Carlson type inequality. *Mathematical Inequalities and Applications*, 6(1):55–79, 2003. [doi:10.7153/mia-06-06](https://doi.org/10.7153/mia-06-06).

[2] Leo Larsson, Lech Maligranda, Josip Pečarić, and Lars-Erik Persson. *Multiplicative Inequalities of Carlson Type and Interpolation*. World Scientific, 2006. [doi:10.1142/6063](https://doi.org/10.1142/6063).

[3] Leo Larsson and Lars-Erik Persson. Carlson's inequality and interpolation. *Proceedings of the Estonian Academy of Sciences. Physics. Mathematics*, 55(3):182–188, 2006. [doi:10.3176/phys.math.2006.3.09](https://doi.org/10.3176/phys.math.2006.3.09).

[4] Xudong Nie and Dunyan Yan. Sharp constant of Hardy operators corresponding to general positive measures. *Journal of Inequalities and Applications*, 2018:78, 2018. [doi:10.1186/s13660-018-1660-8](https://doi.org/10.1186/s13660-018-1660-8).
