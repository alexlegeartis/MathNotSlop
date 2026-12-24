# Reciprocal widths

Lassak (Lassak 1993, 116) conjectured, and restated as Conjecture 1 in (Lassak 2001, 133), that if every vertex of a parallelotope $P$ is on the boundary of a convex body $C$, then $$\sum_{i=1}^n\frac1{w_i}\ge1,
 \tag{1}$$ where $w_i$ is the width of $C$ divided by the width of $P$ in the $i$th facet-normal direction of $P$.

We invoke the affine plank theorem as stated in the newly reported proof (Krachun and Balitskiy 2026, Theorem 1): if finitely many planks $\{l_i\le f_i\le u_i\}$ with nonconstant affine $f_i$ cover a compact convex body $K$, then $$\sum_i\frac{u_i-l_i}{\max_K f_i-\min_K f_i}\ge1.
\tag{2}$$ The proof of this theorem is credited to that source. Our contribution is the following reduction, and all affirmative conclusions use (2) as an input.

Relative widths are invariant under simultaneous invertible affine changes of coordinates: the facet covectors transform by composition with the inverse affine linear part, and any scalar normalization cancels in the relative width. Hence assume $P=[-1,1]^n$. Write $d_i=\max_C x_i-\min_C x_i$, so $w_i=d_i/2$.

We claim that $C$ is covered by the coordinate planks $\{|x_i|\le1\}$. Otherwise some $x\in C$ has all $|x_i|>1$. Let $v_i=\operatorname{sgn}x_i$ so $v$ is a cube vertex. For sufficiently small $t>0$, the point $y=(v-tx)/(1-t)$ lies in $\operatorname{int}P$: its signed $i$th coordinate is $1-t(|x_i|-1)/(1-t)$. Thus $v=(1-t)y+tx$ belongs to $\operatorname{int}C$, a contradiction. Applying (2) to the claimed plank cover gives $\sum_i2/d_i\ge1$, which is (1). Equality is attained by $C=\operatorname{conv}\{\pm n e_i\}$, whose widths are all $2n$ and on whose boundary all cube vertices lie.

# The endpoint conjecture and its correction

Conjecture 2 on p. 139 of (Lassak 2001) considers $Q=\operatorname{conv}\{p_i,p'_i:1\le i\le n\}$ with $p_{ii}\ge1$, $p'_{ii}\le-1$ and off-axis coordinates bounded in absolute value by $1$. We take the intended off-axis bounds on both endpoints, although the printed preamble lists only the unprimed ones. It asks whether $\sum_i(p_{ii}-p'_{ii})^{-1}<1$ puts a cube vertex in $\operatorname{int}Q$; p. 140 gives a weak version.

Write $D_i=p_{ii}-p'_{ii}$. Both printed claims are false: for $n\ge2$, take $p_i=a e_i$, $p'_i=-a e_i$ with $a=3n/4$. Then $\sum_iD_i^{-1}=2/3<1$, but the $\ell^1$ radius of $Q$ is $a<n$, so it contains no cube vertex. The paper’s asserted equivalence with its column-width problem, where $k_i=D_i/2$ is the relative width of a column section, identifies the intended hypothesis as follows.

**Theorem 1**. *Under the stated endpoint hypotheses with off-axis bounds on both endpoints, if $\sum_i2/D_i<1$ then a vertex of $[-1,1]^n$ belongs to $\operatorname{int}Q$. If the sum is $\le1$, a vertex belongs to $Q$. Both thresholds are sharp.*

*Proof.* Put $C=\operatorname{conv}(Q\cup P)$ for $P=[-1,1]^n$. Its coordinate widths are $D_i$. If the sum is $<1$, (2) implies there exists $x\in C$ outside every coordinate plank. Change coordinate signs and interchange endpoint labels as needed so $x_i>1$ for all $i$.

Let $v=(1,\ldots,1)$ and let $A$ have columns $p_i-v$. Express $x$ as a convex combination of the endpoint family and cube vertices. Every difference from $v$ except $p_i-v$ is coordinatewise nonpositive. Thus $Aw\ge x-v>0$, where $w\ge0$ consists of the coefficients assigned to the $p_i$. Since $A$ has nonpositive off-diagonal entries, each $w_i>0$ and $A_{ii}>0$.

Put $D=\operatorname{diag}(A_{ii})$ and $B=I-D^{-1}A$. Then $B\ge0$ and $Bw<w$. In the weighted maximum norm $\|z\|_w=\max_i|z_i|/w_i$, the operator norm of $B$ is strictly below one. Thus $$A^{-1}=(I-B)^{-1}D^{-1}=\sum_{k\ge0}B^k D^{-1}$$ is nonnegative, with positive diagonal. With $b=\sum_i(v-p'_i)$, each coordinate $b_i\ge2$, so $z=A^{-1}b$ has all coordinates positive. We obtain $$\sum_i z_i(p_i-v)+\sum_i(p'_i-v)=0.$$ Dividing by $\sum_i z_i+n$ expresses $v$ as a convex combination attaching strictly positive weight to every vertex candidate of $Q$. Invertibility of $A$ ensures $Q$ has full affine span since $v\in Q$. Therefore $v\in\operatorname{int}Q$; a supporting hyperplane at $v$ would otherwise contain every endpoint.

For the weak hypothesis, increase every $p_{ii}$ and decrease every $p'_{ii}$ by $\delta>0$. The strict result applies, and as $\delta\downarrow0$, a subsequence has the same chosen corner. Compactness gives this corner in the limiting $Q$. At $p_i=n e_i,p'_i=-n e_i$ the sum is exactly one and the corners are on the boundary; taking $a<n$ arbitrarily close to $n$ in the same example excludes all corners with sum arbitrarily close to one from above. ◻

In particular, the corrected theorem implies the reciprocal column-width inequality in the original notation. For an inscribed cube in $C$, take the $p_i,p_i'$ attaining the two extreme $i$th coordinates in the column $C\cap\{|x_j|\le1:j\ne i\}$; the relative column width is $k_i=D_i/2$. If $\sum_i1/k_i<1$, the theorem puts a cube corner in $\operatorname{int}Q\subset\operatorname{int}C$, impossible.

# Scope and priority

Lassak’s 2001 paper proves partial three-dimensional results; the planar case and equality in certain higher-dimensional simplex cases appear in (Nevskii 2011). The relative plank theorem for symmetric bodies is due to Ball (Ball 1991). The decisive general affine plank result has just been reported in (Krachun and Balitskiy 2026); its own AI declaration credits GPT-6.3 Astra for the proof and Claude Fable 5.2 for the exposition. We credit that antecedent in full and neither certify its proof independently nor claim its discovery. This note records the explicit reductions and normalization correction for two historical statements. No new result for the affine plank problem itself is claimed. The separate p. 117 conjectures in (Lassak 1993) on orthogonal nested boxes are different.

# AI Usage

OpenAI Dot checked the original formulations, identified the newly reported affine plank theorem as an input, derived the coordinate-plank reduction and endpoint matrix argument, and drafted the note.

# AI Reviewers

An independent OpenAI reviewer passed the source scopes, exact normalization, coordinate-plank reduction, strict endpoint implication, and weak limiting argument. This review does not constitute independent verification of the external affine plank theorem.

## References

Ball, Keith. 1991. “The Plank Problem for Symmetric Bodies.” *Inventiones Mathematicae* 104: 535–43.

Krachun, Dmitry, and Alexey Balitskiy. 2026. “Bang’s Conjecture Is True.” Hexagon 2612.01526v2. <https://hexagonmath.org/pdf/2612.01526v2>.

Lassak, Marek. 1993. “Approximation of Convex Bodies by Rectangles.” *Geometriae Dedicata* 47: 111–17. <https://doi.org/10.1007/BF01263495>.

———. 2001. “Relationships Between Widths of a Convex Body and of an Inscribed Parallelotope.” *Bulletin of the Australian Mathematical Society* 63: 133–40. <https://doi.org/10.1017/S0004972700019195>.

Nevskii, M. V. 2011. “On the Lassak Conjecture for a Convex Body.” *Modeling and Analysis of Information Systems* 18 (3): 5–11. <https://www.mathnet.ru/eng/mais181>.

