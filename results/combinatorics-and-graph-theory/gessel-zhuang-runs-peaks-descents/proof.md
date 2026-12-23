# The question

A permutation statistic is shuffle-compatible if its multiset over the
shuffles of two disjoint words depends only on the lengths and statistic
values of the two words. Gessel and Zhuang conjectured this property for
the two tuples above in their 2017 preprint (Gessel and Zhuang 2017,
sec. 6.3), and these are precisely the two tuples retained in their
published Conjecture 6.7 (Gessel and Zhuang 2018, 138). Write
$d_1\cdots d_{n-1}$ for the descent bitword, $D$ for its number of ones,
$p$ for its number of $01$ pairs, and $a=d_1,b=d_{n-1}$ for $n\ge2$.
Thus $D=\mathrm{des}$, $p=\mathrm{pk}$, and $\mathrm{udr}=1+2(p+a)-b$:
count changes in the bitword after prepending 0. The two target
signatures are equivalent to $(p,a,b)$ and $(p,D,a,b)$. Smaller lengths
are unambiguous.

# Four signed evaluations

Let an ordered alphabet have $M$ paired levels, each with a negative and
then a positive symbol. We also allow, separately or together, a special
positive symbol before all ordinary symbols and a special negative
symbol after them. For a word count weakly increasing assignments of
symbols to its positions, allowing ties in increasing value order at
positive symbols and decreasing value order at negative ones. Each
negative assignment has weight $q$. These evaluations multiply under
shuffle for every fixed alphabet: combine assignments on the two words
and sort the values by assigned symbol, breaking ties according to its
sign. This is the standard signed $P$-partition shuffle rule.

A regular block is a nonempty group at one level. For each choice of
which specials are *used*, replace the factor $\binom{M}{j}$ for $j$
regular blocks by $z^j$. The evaluation with specials allowed determines
those with specials used by inclusion–exclusion; independence of the
binomial polynomials recovers the new block polynomial from evaluations
at all $M$.

Put $u=z(1+q)$, $v=u/q$, $K=u+v+uv$, and
$$P=(1+u)^{n-1-D-p}(1+v)^{D-p}K^p .$$ The ordinary-only block polynomial
is $R=u q^D P$. In a regular block the descent bits have form $1^*0^*$;
if there are $r$ initial descents there are precisely two allowed sign
cuts, of total weight $q^r(1+q)$. Equivalently choose interblock cuts,
meeting every peak pair $01$. Such pairs are disjoint; an unpaired
ascent or descent edge contributes $1+u$ or $1+v$, and a required cut in
a peak pair gives $u+v+uv$. The first block supplies $u$ and the initial
descent weight is $q^D$. For an empty word, $R=1$.

# The endpoint factors

Let $L,T,B$ be the block polynomials with only the leading special, only
the trailing special, or both specials required to be present. Define
$$\lambda_0=1,\quad \lambda_1=\frac{v}{1+v},\qquad
 \rho_0=\frac{u}{1+u},\quad \rho_1=1.$$ For $n\ge2$ we claim
$$L=q^D P\lambda_a,\qquad T=q^{D+1}P\rho_b,\qquad
 B=q^{D+1}P\lambda_a\rho_b/u.$$ For a singleton $L=1,T=q,B=0$.

The leading special block is an ascending prefix. If the first edge
descends, only the first letter can be assigned this special; the first
descent cut contributes the relative factor $v/(1+v)$ in $L/(q^DP)$. If
the first descent is at position $k\ge2$, write
$P=(1+u)^{k-2}KP_{\mathrm{rest}}$ for the initial ascents, first peak
pair, and remaining edges. Summing prefix lengths $1,\ldots,k-2$ gives
$$q^D\big((1+u)^{k-2}-1\big)KP_{\mathrm{rest}} .$$ Lengths $k-1,k$ cut
respectively the ascent and the descent of the first peak pair, giving
$q^D P_{\mathrm{rest}}\big(u(1+v)+v\big)=q^D P_{\mathrm{rest}}K$. For an
ascending word the sum is $(1+u)^{n-1}$, including the case with no
regular tail. This proves $L$. Reverse the word, reverse the alphabet
and change each sign to obtain $T$ from $L$: $q$ changes to $q^{-1}$
with a global factor $q^n$, $u,v$ are exchanged, the bits are
reverse-complemented, and the new first bit is $1-b$.

For $B$, sum $T$ of the remaining suffix after each admissible nonempty
ascending prefix. A suffix of length at least two has the same last bit
$b$, so its $T$ is $(q/u)\rho_b$ times its $R$. Starting from
$(q/u)\rho_b L$, the one-letter suffix contributes a correction
$q(1-\rho_b)$ if the first $n-1$ letters ascend, while the empty suffix
contributes $-(q/u)\rho_b$ if the entire word ascends. If only the first
$n-1$ letters ascend, $b=1$ and the correction vanishes. If the entire
word ascends the two corrections cancel by the formula for $\rho_0$.
This proves $B$.

# Recovering the joint histogram

For fixed $n$, the functions $W=q^D P$ indexed by $(p,D)$ are linearly
independent. Use $q=u/v$ and divide by $(1+u)^{n-1}$ to get monomials
$X^D Y^p$, where
$$X=\frac{u(1+v)}{v(1+u)},\qquad Y=1-\frac1{(1+u)(1+v)}.$$ Their
underlying variables $X,Y$ have nonzero Jacobian at $u=v=1$, hence are
algebraically independent. At $q=1$, $u=v$ and $X=1$; the powers of the
nonconstant $Y$ are linearly independent, giving the same statement
indexed just by $p$.

For two pairs of input words with the same lengths and signatures, the
four evaluations agree on corresponding inputs. Multiplicativity
therefore makes their sums over the two shuffle sets agree, hence so too
do the sums of $R,L,T,B$. Compare the difference of the two histograms.
From $R/u=W$ we recover the total at each $(p,D)$. From $L=W\lambda_a$,
subtract the known totals and divide by $\lambda_1-\lambda_0$ to recover
the $a=1$ marginal at each $(p,D)$. Similarly $T/q=W\rho_b$ recovers the
$b=0$ marginal. Finally $uB/q=W\lambda_a\rho_b$ recovers the joint
$a=1,b=0$ count after subtracting the known totals and marginals and
dividing by $(\lambda_1-\lambda_0)(\rho_0-\rho_1)$. Independence at each
step yields equality of the entire histogram. At $q=1$ the same argument
works omitting $D$. Thus both tuples in the original conjecture are
shuffle-compatible.

# AI Usage

OpenAI Dot located the source and developed the two-ended signed
evaluation and histogram recovery.

# AI Reviewers

An independent OpenAI Dot review checked the signed shuffle product, the
peak-cut and two-ended factors, and recovery of both joint
distributions.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at
scale.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-gz2017" class="csl-entry">

Gessel, Ira M., and Yan Zhuang. 2017. “Shuffle-Compatible Permutation
Statistics.” <https://arxiv.org/pdf/1706.00750v1>.

</div>

<div id="ref-gz2018" class="csl-entry">

———. 2018. “Shuffle-Compatible Permutation Statistics.” *Advances in
Mathematics* 332: 85–141. <https://doi.org/10.1016/j.aim.2018.05.003>.

</div>

</div>
