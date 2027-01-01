# Sharp regularity of separating normals for quasi-monotone functionals (2015)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 27 December 2026; revised 1 January 2027.

## Abstract

We answer two questions of Ingo Steinwart (2015) by constructing a single quasi-monotone functional on bounded probability densities whose normalized separating normals in $L^\infty$ fail norm measurability and whose levels fail weak level-set continuity (G5). Nevertheless, local normalization against a fixed lower-level point always gives a weak-star continuous family. For bounded-density domains in $L^p$ with $1<p<\infty$, the norm-one family is norm continuous and G5 holds automatically; at $p=1$ weak-star continuity can fail at only countably many levels.

Let $E$ be a real normed space, $B\subset E$ a nonempty convex set, and $\Gamma:B\to\mathbb R$ a continuous functional with convex level sets. Put $H=\operatorname{span}B$ and $I=\operatorname{int}\Gamma(B)$. Steinwart [1, Theorem 2.4, p. 5] proves that under his geometric and local nonconstancy assumptions there is a unique family of norm-one continuous linear functionals $Z(r)\in E'$ ($r\in I$) with

$$
\operatorname{sgn} Z(r)(x)=\operatorname{sgn}(\Gamma(x)-r),\qquad x\in B .
$$

His Theorem 3.1 establishes norm measurability under assumptions on the domain and a separable dual. Theorem 4.1 relates weak-star continuity to weak level-set continuity.

> Are the normalized separating representatives on bounded probability densities measurable in the norm of $L^\infty$? Does weak level-set continuity (G5) hold automatically in more general settings than finite dimension?
>
> Steinwart, [p. 7, after Corollaries 3.2 and 4.2 (2015)](https://arxiv.org/pdf/1508.05249v1#page=7), paraphrased [1].

Here (G5) means that for *each* $r\in I$ and sequence $(r_n)\subset I$ with $r_n\to r$, there is an $x\in H\setminus\operatorname{span}\{\Gamma=r\}$, which may depend on the sequence, such that

$$
d_E(x,\operatorname{span}\{\Gamma=r_n\})
\longrightarrow d_E(x,\operatorname{span}\{\Gamma=r\}).
$$

The notation $\{\Gamma=r\}$ always denotes a level in $B$. The earlier work of Steinwart, Pasin, Williamson and Zhang [2, Appendix A, PDF p. 15] identified the possibility that weak-star limits of unit normals lose norm in Lambert's proof. We realize this obstruction within the exact density and functional hypotheses, while recovering regularity by a different normalization.

## A bounded-density counterexample

**Theorem 1**. *On the domain of bounded probability densities on Lebesgue $[0,1]$ in $E=L^1[0,1]$ there is a functional satisfying the hypotheses used in both source questions. Its normalized normals have a jointly Borel representative but fail norm measurability even with respect to the Lebesgue completion of the parameter interval; they fail Bochner measurability as well. The same functional violates G5.*

*Proof.* Let $\mu$ be Lebesgue measure on $[0,1]$, $E=L^1(\mu)$, and let

$$
B=\{f\in L^\infty(\mu): f\ge 0\text{ a.e.},\ \int f\,d\mu=1\}.
$$

Define $g(t)=-1$ for $t<1/2$ and $g(t)=1$ for $t\ge1/2$, and

$$
h_r(t)=g(t)-r-\mathbf1_{t<r},\qquad A_r(f)=\int h_r(t)f(t)\,d\mu(t).
$$

The map $A_r$ is a bounded linear functional on $L^1$. For any integrable $f$, $r\mapsto A_r(f)$ is continuous: away from the single point $t=r_0$ the indicator is locally constant as a function of $r$ at $r_0$, and the kernels are uniformly bounded on a neighborhood of $r_0$, so dominated convergence applies.

For a density $f\in B$ and $r<s$,

$$
A_r(f)-A_s(f)=(s-r)+\int_{r\le t<s}f(t)\,d\mu(t)\ge s-r.
\tag{1}
$$

Moreover $A_{-1}(f)\ge0$, and $A_1(f)\le-1$, since $h_{-1}\ge0$ and $h_1\le-1$ almost everywhere. There is therefore a unique zero $\Gamma(f)\in[-1,1)$. From (1), the sign of $A_r(f)$ agrees with that of $\Gamma(f)-r$.

The density uniformly supported on $(0,1/2)$ has $A_{-1}=0$ and $A_r<0$ if $r>-1$. For every $r<1$, the density uniformly supported on $(\max\{r,1/2\},1)$ has $A_r=1-r>0$. For $-1<r<1$, a convex mixture of these two densities has $A_r=0$. Consequently $\Gamma(B)=[-1,1)$, with interior $I=(-1,1)$.

The level sets are the intersections of $B$ with the kernels of the linear forms $A_r$, and the strict upper and lower level sets are convex as well. If $r=\Gamma(f)\le s=\Gamma(f')$, then

$$
s-r\le A_r(f')=A_r(f'-f)\le 3\|f'-f\|_1,
$$

because $\|h_r\|_\infty\le2+|r|\le3$. Thus $\Gamma$ is Lipschitz. From any point of an interior level, mix a small positive amount of either of the two opposite-sign densities exhibited above. This changes the level strictly in the required direction while making the $L^\infty$ distance arbitrarily small. For example, if the two density norms are bounded by $M_1,M_2$, take a mixing coefficient smaller than both $1$ and $\varepsilon/(M_1+M_2+1)$.

These are precisely the functional assumptions G1$^{*}$ and G2 of [1]. The density domain already appears in [1, p. 3, (4)]; we record its geometry to verify the hypotheses here. The mass functional is continuous and equals one on $B$ (B1). The space $H=\operatorname{span}B$ is exactly the essentially bounded linear subspace $L^\infty$ inside $L^1$: every bounded signed function splits into nonnegative positive and negative parts, each a nonnegative multiple of a bounded probability density or zero. This also verifies B3, with a bound of one in $L^1$ (a bound of two suffices simultaneously for every finite $p\ge1$). Bounded simple functions are dense in $L^p$ for $p<\infty$ (B4). In the affine tangent space $F=\operatorname{span}(B-1)=\{w\in L^\infty:\int w=0\}$, use the sup norm, which dominates the $L^p$ norm on a probability space. Its open unit ball lies in $B-1$, since $1+w\ge0$ for $\|w\|_\infty<1$. Every bounded mass-zero direction belongs to the span because a sufficiently small positive rescaling lies in $B-1$, thereby proving the tangent-space identity. This is B2$^{*}$ with the source's stronger auxiliary norm, not the $L^1$ topology.

For G4, $B$ is the union, over integers $N\ge1$, of the closed sets of $L^1$ functions with $0\le f\le N$ almost everywhere and integral one. To see closedness, from an $L^1$-convergent sequence choose an almost-everywhere convergent subsequence and pass the inequalities to the limit; the mass functional is continuous. The preimage of $I$ under the continuous relative map $\Gamma:B\to\mathbb R$ is therefore Borel in $E$. The source also requires separability B6 for Theorem 4.1, which holds for Lebesgue $L^1[0,1]$. For Corollary 3.2 take $E_0=L^2[0,1]\hookrightarrow L^1[0,1]$. The inclusion is continuous with norm at most one by the probability-space norm inequality. The same density geometry and auxiliary sup norm work in $L^2$; the $L^1$ continuity implies $L^2$ continuity, the Borel level-domain condition pulls back through the inclusion. Since the densities are bounded, the same set of densities is represented in both spaces, and $L^2[0,1]$ and its Hilbert dual are separable Banach spaces. These checks match the exact stated domain and auxiliary-space hypotheses.

*The two failures.*

The oriented normalized representative is

$$
Z(r)=h_r/\|h_r\|_\infty .
$$

Indeed Steinwart's Theorem 2.4 [1, p. 5] gives uniqueness; the family above has exactly the required sign and norm. More directly, a level contains a density uniformly bounded below by a positive constant: if the constant density already has pairing zero, take it; otherwise mix it with a density whose pairing has the opposite sign, at the coefficient giving zero pairing. The constant density has a strictly positive coefficient in this mixture. If $w\in H\cap\ker A_r$, subtract $(\int w)y$ from $w$, where $y$ is such a level density. The remaining direction has mass zero and zero pairing, so its sufficiently small multiple can be added to $y$ while retaining both density and level. Hence the span of the level is $H\cap\ker A_r$. In $E$, its closure is $\ker A_r$: approximate a vector of the kernel by bounded vectors and correct their scalar pairing in one fixed bounded direction outside the kernel. Every other linear normal vanishing on that level must therefore be proportional to $A_r$; the orientation selects the positive factor and norm one fixes it.

For all $r\le0$, $\|h_r\|_\infty=1-r$, and for all $r>0$, $\|h_r\|_\infty=2+r$. The upper estimates follow pointwise almost everywhere, and equality is realized on sets of strictly positive Lebesgue measure: on $(1/2,1)$ for $r\le0$, and on $(0,\min\{r,1/2\})$ for $r>0$. In particular $\|h_0\|_\infty=1$. The explicit representative of $Z$ is jointly Borel, since the kernel is jointly Borel and the scalar norm is piecewise continuous.

For $0<r<s<1/2$, the values on $(r,s)$ are $Z(s)=-1$ and $Z(r)=-(1+r)/(2+r)$. It follows that

$$
\|Z(s)-Z(r)\|_\infty\ge\frac1{2+r}>\frac25.\tag{2}
$$

The union of the norm-open balls of radius $1/5$ centered at $Z(r)$ for $r$ in an arbitrary subset $A\subset(0,1/2)$ has inverse image, relative to that interval, exactly $A$. Choose a subset that is not Lebesgue measurable (Vitali's construction [4, Proposition 12], transferred into this interval by the map $t\mapsto 1/8+t/4$). Thus $Z$ is not measurable for the norm Borel sets even with the completed Lebesgue sigma-algebra on the level variable. It is not Bochner measurable either: strong measurability almost everywhere implies measurability in the completion. Joint measurability of the representative is not norm measurability of the equivalence classes.

For $r_n=1/(n+3)\downarrow0$, the continuity of $A_r(f)$ proved above, together with the exact normalizing constants, gives for every $f\in L^1$

$$
Z(r_n)(f)\longrightarrow\tfrac12 Z(0)(f).
$$

Thus norm normalization loses a factor of two. To see the failure in the literal G5 formulation, recall the norm-one kernel distance identity [1, Lemma 8.3, pp. 21--22]. For a norm-one linear functional $z$, one has $|z(x)|\le d(x,\ker z)$ by the defining operator norm. Conversely, for any $0<c<1$ choose a vector $v$ with $|z(v)|>c\|v\|$; the vector $x-(z(x)/z(v))v$ is in the kernel and its distance from $x$ is at most $|z(x)|/c$. Let $c\uparrow1$. The case $z(x)=0$ is immediate.

Using the level-span closure above,

$$
d_{L^1}(x,\operatorname{span}\{\Gamma=r\})=|Z(r)(x)| .
$$

For every $x\in H\setminus\operatorname{span}\{\Gamma=0\}$ the right-hand side at zero is positive, while along the exhibited sequence it tends to exactly half that value. No witness allowed by G5 exists for this sequence. In particular this is a failure of G5 itself, not just of norm continuity of the chosen representatives. ∎

## Anchored continuity

For clarity, the geometric assumptions used below are B1 (a continuous linear coordinate equal to one throughout $B$), B2$^*$ (a point $x_\star\in B$ about which $B-x_\star$ contains a neighborhood of zero in $F=\operatorname{span}(B-x_\star)$ for a norm on $F$ dominating that of $E$), B3 (every $x\in H$ can be written as $x^+-x^-$ with $x^\pm\in\operatorname{cone}B$ and $\|x^+\|+\|x^-\|\le K\|x\|$ for one $K>0$), and B4 (density of $H$ in $E$). G1$^*$ is continuity in the $E$ norm and convexity of the levels. G2 requires each point of an interior level to admit arbitrarily close domain points of strictly smaller and strictly larger levels, in the stronger norm on $F$ for differences of domain points.

**Theorem 2**. *Under the source assumptions B1, B2$^*$, B3, B4, G1$^*$, G2, the family obtained by normalizing the separating normals against a fixed point of $B$ whose level is strictly below any given compact interior bracket is weak-star continuous there. On each such bracket G5 for sequences within the bracket, continuity of its anchor norms, and weak-star continuity of the norm-one family are equivalent. Globally, G5 is equivalent to weak-star continuity of $Z$ on $I$. The map $Z$ is Borel measurable for the weak-star topology, and for the norm topology if $E'$ is norm separable.*

*Proof.* Return to an arbitrary normed space with the source's B1, B2$^{*}$, B3, B4, G1$^{*}$, G2. Write $H=\operatorname{span}B$, $C=\operatorname{cone}B$, $I=\operatorname{int}\Gamma(B)$. Steinwart's Theorem 2.4 [1, p. 5] supplies the unique oriented norm-one family $Z(r)\in E'$. His Lemma 6.9 [1, p. 15] supplies the level-span identity in $H$; by density and the scalar correction just used, its closure in $E$ is the kernel. No separability assumption is needed for either the following argument or this density correction.

Choose a compact bracket $J=[a,b]\subset I$ and two fixed points $m,p\in B$ with $\Gamma(m)<a\le b<\Gamma(p)$. Put

$$
k_r=Z(r)/(-Z(r)(m)),\qquad
\ell_r=Z(r)/Z(r)(p),\qquad
\gamma(r)=k_r(p)>0.
$$

Then $k_r(m)=-1$, $\ell_r(p)=1$, and $k_r=\gamma(r)\ell_r$.

The following threshold test is the key. For $x\in B$, $u>0$, let

$$
y_u=\frac{u m+x}{1+u}\in B.
$$

Since $k_r(y_u)=(k_r(x)-u)/(1+u)$, the orientation gives

$$
(k_r(x))_+>u\iff r<\Gamma(y_u),\qquad
(k_r(x))_+<u\iff r>\Gamma(y_u).\tag{3}
$$

Here $v_+=\max(v,0)$, $v_-=\max(-v,0)$. Equation (3) shows that the positive part is nonincreasing: if it increased between two levels, a positive intermediate threshold would yield opposite inequalities at those levels. It also proves continuity on $J$. If at $r_0$ its value is positive, any positive lower bound strictly below that value and any upper bound strictly above it remain valid in a neighborhood of $r_0$, by the strict inequalities in (3). At a zero value the lower bound is automatic by nonnegativity and the same strict upper neighborhoods suffice. Applying exactly the same argument with signs and the level parameter reversed, anchored at $p$, shows that $(\ell_r(x))_-$ is nondecreasing and continuous. All these statements use the same fixed bracket and anchors, independently of the test vector.

In particular $\gamma(r)=k_r(p)=(k_r(p))_+$ is continuous and nonincreasing. Recombining the parts,

$$
k_r(x)=(k_r(x))_+-\gamma(r)(\ell_r(x))_- .
$$

Thus $k_r(x)$ is continuous for every $x\in B$, and by positive homogeneity for every $x\in C$. The monotonic bounds on the bracket give

$$
|k_r(x)|\le |k_a(x)|+\gamma(a)|\ell_b(x)|\le
(\|k_a\|+\gamma(a)\|\ell_b\|)\|x\|,\quad x\in C.
$$

By B3 any $x\in H$ is a difference of two cone elements whose total norm is bounded by a fixed constant times $\|x\|$. Linearity gives continuity in $r$ for every $x\in H$ and a single operator norm bound on $H$. By B4 and continuity of each functional, the same operator bound holds on $E$. Given $x\in E$, approximate it by $y\in H$; the common bound makes $|k_r(x)-k_r(y)|$ uniformly small, while evaluation at $y$ is continuous. Therefore $r\mapsto k_r(x)$ is continuous for every $x\in E$, i.e. the anchor-normalized family is weak-star continuous. Its operator norms are locally bounded above and bounded away from zero because $1=|k_r(m)|\le\|k_r\|\|m\|$. Every interior level is contained in the interior of a bracket with such anchors.

As $Z(r)=k_r/\|k_r\|$, the distance to the original level span is

$$
d_E(x,\operatorname{span}\{\Gamma=r\})=\frac{|k_r(x)|}{\|k_r\|}.
\tag{4}
$$

If G5 holds, for any sequence $r_n\to r_0$ in the bracket it supplies an $x\in H\setminus\operatorname{span}\{\Gamma=r_0\}$ with convergence of the distance. The denominator in the expression

$$
\|k_{r_n}\|=\frac{|k_{r_n}(x)|}{d_E(x,\operatorname{span}\{\Gamma=r_n\})}
$$

is eventually positive and converges to a positive number. The numerator converges by anchored continuity, so the scalar norms converge. Conversely norm continuity gives convergence of all the distances by (4), and a valid nonzero witness is $m$. Thus G5 is equivalent to continuity of the anchor norm. This condition gives weak-star continuity of $Z$; conversely, weak-star continuity of $Z$ implies norm continuity of $k_r$ because

$$
\|k_r\|=1/(-Z(r)(m)).
$$

These local statements assemble over the open interval $I$: a sequence converging to an interior level is eventually contained in a compact bracket about it. Equation (4) and the original definition of G5 make the equivalence global, with the witness allowed to depend on the sequence.

*Measurability.*

In fact the scalar norm of $k_r$ is Borel on each bracket without separability of $E$. For $c\ge0$ its sublevel set $\{r:\|k_r\|\le c\}$ is the intersection, over every $x\in E$, of the closed sets $\{r:|k_r(x)|\le c\|x\|\}$. For $c<0$ it is empty. Consequently $r\mapsto\|k_r\|^{-1}$ is Borel. The map $(r,t)\mapsto t k_r$ from the product of the bracket with $\mathbb R$ is continuous in the actual weak-star topology, since every scalar evaluation is continuous. Composing with $r\mapsto(r,\|k_r\|^{-1})$, a Borel map into this second-countable product, proves weak-star Borel measurability of $Z$ on the bracket, and a countable bracket cover gives it on $I$.

If $E'$ is separable in its norm topology, apply the same closed-sublevel argument to $k_r-w$ for every fixed $w\in E'$. The inverse images of open norm balls are then Borel, and each open set is a countable union of such balls. Thus $k_r$ is norm-Borel measurable. Multiplying by the Borel scalar $\|k_r\|^{-1}$ gives norm-Borel measurability of $Z$. This is compatible with the failure of norm measurability in our nonseparable dual example. ∎

The equivalence of G5 and weak-star continuity under B6 (separable Banach space) is already Steinwart's Theorem 4.1, with a preceding remark that separability is unnecessary if one works with nets. The proof above instead exhibits a weak-star continuous anchored family and isolates its scalar norm as the obstruction; it needs neither completeness nor separability of $E$. The norm-Borel conclusion under norm separability of $E'$ refines Steinwart's Theorem 3.1, and its antecedent in [2, Theorem 31, Appendix E, PDF p. 30], which use completeness and Borel measurability of the level-domain and equip the parameter with its Lebesgue completion.

## Sharp density-domain range

**Theorem 3**. *For every probability measure and the entire bounded-density domain in $L^p$ satisfying the functional hypotheses above, $1<p<\infty$ implies norm continuity of $Z$ and automatic G5. At $p=1$, the normalized normals are weak-star continuous off a countable subset of the interior interval.*

*Proof.* Now take any probability measure and the entire bounded-density domain $B\subset L^p$, $1\le p<\infty$, satisfying the source's functional conditions. Write $q$ for the conjugate exponent, with $q=\infty$ if $p=1$, and identify the dual with $L^q$ by the classical isometric integral representation [3, Theorem 1 and (10)--(12)]. The geometry B1--B4 holds as above, with cone bound 2 sufficient and bounded simple functions dense.

The scalar inequalities from (3) imply, for $r<s$,

$$
(k_s)_+\le(k_r)_+\quad\text{a.e.},\qquad
(\ell_r)_-\le(\ell_s)_-\quad\text{a.e.}\tag{5}
$$

For the first inequality, choose measurable representatives of the two $L^q$ vectors. If the inequality fails on a measurable set $A$ of positive measure, the first function $k_s$ is positive there, and $k_s-k_r>0$ there. Pair with the bounded density $\mathbf1_A/\mu(A)$; its pairing with $k_s$ is strictly positive and larger than its pairing with $k_r$. This contradicts monotonicity of the positive part of the scalar pairings. The negative part is identical after reversing signs.

For a monotone sequence of levels in a fixed bracket converging to $r_0$, (5) holds for all pairs simultaneously outside one null set. Both monotone sequences of nonnegative parts are bounded by the fixed $L^q$ endpoint vectors $(k_a)_+$ and $(\ell_b)_-$. Hence both have almost-everywhere limits in $L^q$. If $q<\infty$, dominated convergence of the $q$-th powers of their differences proves norm convergence of each part. Since $\gamma$ converges, recombination gives $k_{r_n}$ a norm limit. The continuous linear pairing against any $L^p$ vector identifies that limit with $k_{r_0}$ by the anchored weak-star continuity already proved. Every sequence of levels converging to $r_0$ has, within each subsequence, a monotone further subsequence. This proves norm convergence for the full sequence. Normalizing by the positive, now continuous norm gives norm continuity of $Z$ for $1<p<\infty$, and (4) gives G5 automatically. The conclusion extends from each compact bracket to the full interior interval.

At $q=\infty$, the same monotone limits are essentially bounded, and dominated integration against any $L^1$ function identifies their recombined almost-everywhere limit with the anchored kernel at the limiting level. This argument alone gives no norm convergence. If $p=1$, the exact endpoint norm formula is

$$
\|k_r\|_\infty=\max\{\|(k_r)_+\|_\infty,\
\gamma(r)\|(\ell_r)_-\|_\infty\}.
$$

The two unscaled norms are bounded and monotone on each bracket; their discontinuity sets are countable. Since $\gamma$ is continuous, the same is true of the exceptional set for the anchor norm. By the equivalence established above the normalized normals are weak-star continuous except on a countable local set, and again a countable bracket cover makes the exception set countable on $I$. Norm measurability can still fail on an interval, as (2) shows. ∎

The source already deduces norm continuity for uniformly convex duals when G5 holds [1, p. 7]. The essential addition here is that G5 is automatic on the indicated $L^p$ density domains, with the endpoint obstruction in Theorem 1.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a622536841289f221e6c6f18429396e18a3d8480/results/analysis/steinwart-separating-functional-regularity/lean) verifies the actual Lebesgue-density example, both negative results (including the literal sequence-dependent G5 quantifier), the source's stronger auxiliary sup-norm topology, the level-span and distance identities, the local and global anchor theorem, the Borel assertions for the actual weak-star topology, the finite-exponent norm continuity and the countability of exceptional levels. It uses explicit established inputs: the oriented normal family and the level-span identity from [1, Theorem 2.4 and Lemma 6.9], classical integral duality [3, Theorem 1], and Vitali's nonmeasurable-set theorem [4, Proposition 12]. For the concrete density example the family and level-span identity are derived directly. The standard completeness, separability and Hilbert dual facts for Lebesgue $L^1$ and $L^2$ match the auxiliary assumptions of Corollary 3.2. The endpoint almost-everywhere limit observation used in the proof is not a separate formal theorem; the countability conclusion is checked. All twenty-two modules were independently replayed and the seventeen reported axiom checks use only standard Lean axioms.

The finite-exponent norm integral formula in the code adapts the Mathlib proof [`lpNorm_eq_integral_norm_rpow_toReal`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean#L44), due to Yaël Dillies. That result is a classical input formula, not a prior formalization of the question.

## AI Usage

OpenAI Dot developed the counterexample, anchored regularity and density-domain arguments and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source hypotheses, proofs and exact scope, and independently replayed all twenty-two Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/steinwart-separating-functional-regularity/note.pdf) used the same explicit counterexample and density-domain argument. The revised proof replaces the anchor limit argument by strict threshold comparisons, makes the exact G5 quantifiers explicit, extends weak-star Borel measurability to arbitrary normed ambient spaces, and records the formal coverage.

## References

[1] Ingo Steinwart. Representation of quasi-monotone functionals by families of separating hyperplanes. *Mathematische Nachrichten*, 290(11–12):1859–1883, 2017. [doi:10.1002/mana.201500350](https://doi.org/10.1002/mana.201500350) · [arXiv:1508.05249v1](https://arxiv.org/abs/1508.05249v1)

[2] Ingo Steinwart, Chloé Pasin, Robert C. Williamson, and Siyu Zhang. [Elicitation and identification of properties](https://proceedings.mlr.press/v35/steinwart14.html). *Proceedings of the 27th Conference on Learning Theory*, PMLR 35:482–526, 2014.

[3] Terence Tao. [245B, Notes 3: $L^p$ spaces](https://terrytao.wordpress.com/2009/01/09/245b-notes-3-lp-spaces/), 2009.

[4] Terence Tao. [245A, Notes 1: Lebesgue measure](https://terrytao.wordpress.com/2010/09/09/245a-notes-1-lebesgue-measure/), 2010.
