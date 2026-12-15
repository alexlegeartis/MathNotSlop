# The geometric exceptional locus in a projective family

**Alexey Kravatskiy** · OpenSmallProblems · 15 December 2026

## Abstract

For a projective family in characteristic zero, the union in each geometric fiber of all its positive-dimensional subvarieties not of general type is the fiber of a single Zariski closed set. We compute this set, a finite stratification with flat families of witnesses, and a uniform positive lower bound for the canonical slope off it. In particular, the condition that every subvariety be of general type is Zariski open. For smooth surfaces of degree at least five in three-space, points on rational or elliptic curves form a closed incidence. Even among all quintic surfaces, the parameter locus of those containing such a curve is proper Zariski closed. With a prescribed boundary one still has constructibility and the uniform slope, but not closedness in general. The proof uses the absolute geometric exceptional-set algorithm and Takayama's lower semicontinuity of plurigenera.

## 1. Relative statement

Let $X\subset\mathbf P^N\times T$ be closed, $T$ of finite type over a field of characteristic zero, $D\subset X$ closed. We use reduced supports; no flatness, smoothness or irreducibility is assumed. All fiberwise statements refer to geometric fibers, also after extension of algebraically closed fields.

In a fiber $X_t$ call an integral positive-dimensional subvariety $Y$ not contained in $D_t$ **bad** if on a smooth projective resolution $f:V\to Y$ with $S=(f^{-1}D_t)_{\rm red}$ a simple normal crossings divisor, $K_V+S$ is not big. This depends only on the open subvariety $Y\setminus D_t$ up to choice of log resolution. In particular, with empty boundary this is the ordinary birational notion of not being of general type. Put

$$
 E_t=D_t\ \cup\!\bigcup_{Y\ {\rm bad}}Y.
$$

Write $H$ for the hyperplane class, also on each fiber.

**Theorem 1.** There is a constructible set $E\subset X$ whose geometric fibers are precisely $E_t$. More precisely:

1. There is a finite stratification of $T$ by locally closed sets, on each of which $E$ is relatively closed. After finite surjective étale covers of the strata there are finitely many closed flat families in the pulled-back $X$ with geometrically integral bad fibers, such that on each fiber their union with the boundary is exactly $E_t$. In particular the degrees and the number of these witnesses are bounded throughout the family.
2. There is a single rational $b>0$ such that whenever $Y$ as above meets $X_t\setminus E_t$, for every such resolution
$$
 K_V+S-b f^*H\quad\text{is pseudoeffective}.
 \tag{1}
$$
3. When $D=\varnothing$, $E$ is Zariski closed in $X$. In particular the locus where every positive-dimensional geometric integral subvariety of the fiber is of general type is Zariski open in $T$.

All this data, including defining equations in part 3, are computable from equations over a presented finitely generated field of characteristic zero. The bounds are not asserted small. These statements concern geometric fibers as sets; they do not specify a nonreduced scheme structure compatible with specialization.

The corresponding generization and Zariski-countable openness results for the condition in part 3 are [BJK, Theorems 1.3 and 1.7]. Abramovich and Voloch [AV, Theorem 1.6 and §3.1] obtain, assuming geometric Lang, a proper total-space set containing the exceptional loci in a family of general-type varieties. Here we determine the exact locus in every geometric fiber and give finitely many families of witnesses. It is a proof via reduction to [G, Theorem 1(1), Lemma 2] and [T]. In particular, the effective input [G] uses the geometric estimates of OpenAI's Vojta preprint as well as separate minimal-model and log-abundance results.

## 2. Spreading the tests for a single component

We recall the inputs from [G]. For a geometrically integral positive-dimensional projective pair with proper boundary, one can decide whether the log adjoint on a resolution is big. In the big case, one can compute the proper closed absolute exceptional set and a rational positive slope as in (1) for any specified very ample class, valid on all subvarieties meeting the complement and after extension of algebraically closed fields. In passing from a lower bound for the threshold to (1), use the closedness of the pseudoeffective cone.

We need the following additional observation about the decision procedure.

**Lemma 2.** For a geometrically integral projective generic fiber $W$ of positive dimension with a proper boundary, either outcome of the bigness decision spreads over a dense open of the integral base, after a finite extension of the function field if needed.

**Proof.** Work first over the algebraic closure of the function field. Choose a projective resolution $V\to W$ with reduced inverse boundary $S$ simple normal crossings. Set $L=K_V+S$, $n=\dim V$. By [G, Lemma 2] at least one of the following finite certificates exists and can be found.

* A nonzero section of $mL-J$ for a very ample $J$ and $m>0$ proves bigness.
* On a smooth projective modification $\mu:R\to V$ a negative intersection of $\mu^*L$ with $n-1$ very ample factors rules out pseudoeffectivity.
* On a common smooth projective model with birational morphisms $\mu:R\to V$, $\nu:R\to W'$ there is an isomorphism
$$
 m\mu^*L\simeq \nu^*g^*\mathcal O(1)+F,
$$
where $g:W'\to\mathbf P^q$ has image dimension $<n$, $m>0$, and $F$ is effective with all components mapping under $\nu$ into codimension at least two. This rules out bigness.

All maps, diagrams and open inverse charts, the section or intersection or isomorphism, are defined over a finite extension. Normalize the base in that extension and shrink to make the cover finite étale. Shrink further to have smooth projective fibers for the smooth models, geometrically integral fibers throughout, the indicated birational charts fiberwise dense, equality of the boundary supports, relative simple normal crossings, and the certificate on every geometric fiber. This uses generic flatness, openness of smoothness, fiber dimensions, spreading of a finite number of identities and constancy of intersection numbers on a suitable open. In the last test, retain in particular the codimension bound on the image of the full support of $F$. Normality of special $W'$ is not needed: factor $\nu$ on each fiber through the finite normalization $\widehat W'$. The codimension bound persists. The resulting birational morphism $\hat\nu$ has $\hat\nu_*\mathcal O_R(jF)=\mathcal O_{\widehat W'}$ for $j\ge0$, since the possible poles are over codimension at least two on a normal variety. Thus $h^0(V,jmL)=O(j^{\dim g(W')})$ by projection and the Hilbert polynomial for the pushforward to projective space. Each test therefore retains its force. $\square$

For effectiveness, we use the conventions of [G, §1]. Generic decompositions, inverse charts, closures and incidence tests use factorization, Gröbner bases and elimination. Smoothness and transversality are Jacobian tests. For a generically integral family one may spread a smooth projective resolution and keep $h^0(\mathcal O)=1$ on its smooth fibers by spreading graded resolutions and the finite ranks computing cohomology; the generic inverse charts and proper surjectivity then give fiberwise irreducibility of the image. Equivalently we may work with the scheme-theoretic images of these smooth models after shrinking: generic flatness and cohomology and base change for the proper maps make their scheme-theoretic images commute with fibers there. Concretely, on each affine patch of the target, compute the direct image of the structure sheaf of its projective preimage by a sufficiently long graded partial resolution over that patch (longer than the dimension of the auxiliary projective space by at least three, so the unknown tail does not affect those degrees), retaining the finite complex computing degree zero and the neighboring cohomology. Shrink the base to keep the complexes and their kernels, images and cokernels flat over it, also for the map from the coordinate ring to degree-zero cohomology. Generic freeness, or Gröbner division with fixed leading terms, effects this shrinking. The image fibers are then reduced and integral, and we may impose flatness of the image over the base. These operations are on finitely many charts. Degree bounds follow from the resulting constant Hilbert polynomials on connected strata.

## 3. Uniform control and a finite list of witnesses

**Proof of Theorem 1(1)–(2).** It suffices to work over a presented finitely generated field: any finite set of coefficients descends to one, and our tests work after arbitrary algebraically closed extension. Work on affine charts of a reduced base. Use lexicographic induction on the maximum fiber dimension and then on the base dimension. For fibers of dimension at most zero take only the boundary, with slope $1$ by convention. Treat irreducible components of the base separately, refining the stratification. For an integral base, we need only handle a dense open, since the remaining closed subset has smaller dimension.

After passing to a finite étale cover of a dense open, spread the finitely many geometric generic components as flat closed families $W$ with geometrically integral fibers of constant dimension. After shrinking, their union is the whole fiber set-theoretically, by constructibility of the image of the difference. We can take the integral covering base geometrically integral over its field of constants, enlarging the ground field by this finite extension. We may always shrink downstairs by removing the image of a proper closed subset of an integral finite dominant cover. Every integral $Y$ lies in some component. Ignore zero-dimensional components and those contained in the boundary, keeping the entire boundary in the answer. For the others we may assume the boundary proper on each fiber. Apply Lemma 2 to each. Record all families with bad fibers as witnesses. A subvariety of any recorded fiber cannot meet the desired complement.

Consider one of the remaining families $W\to B$ with good generic fiber. We explain how to replace it by a family of strictly smaller fiber dimension. This is the part where an absolute result on a single variety controls infinitely many fibers. If $B$ is a point just use the absolute result. Otherwise embed a projective completion $\bar B$ with hyperplane bundle $J$ and take the reduced Zariski closure
$$
 Z=\overline W\subset\bar B\times\mathbf P^N,\qquad \pi:Z\to\bar B .
$$
Here $Z$ is geometrically integral by the base and generic-fiber assumptions. Use on $Z$ the Segre hyperplane class. Let $D^0$ be the closure of the restricted boundary. Take a principal open $(G_0\ne0)\subset B$ in the completion.

We recall the vertical-boundary argument of [G, §7.1]. Resolve $Z$ and the inverse of $D^0\cup\pi^{-1}(G_0=0)$, obtaining a smooth projective $R$ with reduced simple normal crossings boundary $\Delta$ and projection $p:R\to\bar B$. By generic smoothness $K_R+\Delta$ restricts to a big class on the generic fiber. For a very ample $A$ on $R$, the sheaf $m(K_R+\Delta)-A$ has nonzero direct image for some $m>0$. Twisting by $mqJ$ on the base for sufficiently large $q$ gives a nonzero global section by Serre generation. For a general degree-$q$ form $G_1$, its pullback is reduced and transverse to the strata of $\Delta$, sharing no components, by basepoint-free Bertini. Hence the pair
$$
 (Z,D_Z),\qquad D_Z=D^0\cup\pi^{-1}(G_0G_1=0)
$$
is of log general type. The section and the form can be found by search. Over a point take $Z=W$ and the original restricted boundary.

Apply [G] to this total pair, giving a proper closed set $E_Z$ and a positive rational slope $b_W$. Shrink the base so the added vertical boundary is absent and $E_Z\cap W_t$ is proper in every $W_t$; this holds generically. If $Y\subset W_t$ is not contained in $E_Z$, the boundary on it is exactly the one used in the total pair, and the Segre class restricts to $H$. Thus $Y$ is good and satisfies (1) with $b_W$. For subvarieties contained in $E_Z$ recurse on
$$
 W\cap E_Z\ \longrightarrow\ B
$$
with the original boundary restricted. The maximum fiber dimension here is strictly smaller. In particular we do **not** declare the entire intersection with $E_Z$ bad: the total space could have exceptional subvarieties which are not vertical.

Combining the finite lists gives exactly $E_t$, since every bad $Y$ had to pass into one of the recursive pieces or be inside a recorded bad component. A $Y$ meeting the complement satisfies one of the slope tests, so take the minimum of the finitely many returned positive constants, using $1$ if no test occurs. Refine the finitely many strata and compose or take common refinements of the covers. On the dense open step any further exceptional closed subsets upstairs can first be removed by their finite images downstairs; the discarded base is handled by the second induction parameter. The finite morphisms send the witness families to relatively closed sets over each stratum, and the geometric description is unchanged by base extension. This proves both assertions. $\square$

## 4. A marked specialization

**Proof of Theorem 1(3).** Assume $D=\varnothing$. Since we have a constructible set defined over a finitely generated field with the asserted geometric description after extension, we may test closedness over $\mathbf C$ by faithful flat base change. Suppose that $x_0$ is a closed point of $\overline E\setminus E$. There is an integral curve through it with generic point in $E$: take an irreducible component of the closure containing the point, use the dense open in $E$ there and cut in an affine neighborhood through the point, avoiding the lower-dimensional complement. Normalizing the curve gives a smooth pointed curve $(C,0)$ mapping to $X$ with $0\mapsto x_0$. Its map to $T$ gives a marked section of $X_C$.

At the geometric generic point of this curve the mark belongs to a member of the finite witness list of §3 for the relevant stratum. The cover and the family give a choice over a finite extension of $\mathbf C(C)$, even if the map to the stratum is not dominant. Replace the curve by its normalization in this extension and choose a point over $0$. The same mark now lies on a geometrically integral bad subvariety of the generic fiber of dimension $d\ge1$. Take its reduced closure $\mathcal W$ in $X_C$. It is integral and projective over the curve. The mark lies in it also at the special point, by closedness. The family is flat at $0$ by torsion-freeness over the discrete valuation ring. Every irreducible component of its special fiber support has dimension $d$: the base parameter is a nonzero nonunit there, so the minimal primes over it have height one by the principal ideal theorem, and $\dim\mathcal W=d+1$.

Take a projective resolution $R\to\mathcal W$ with special fiber support simple normal crossings. The composite $R\to C$ has smooth total space, is projective surjective and has connected fibers by Stein factorization (the generic fiber is geometrically integral and the base normal). Over a punctured open it has smooth fibers birational to the bad fibers chosen above, by generic smoothness and spreading the inverse charts. Write the special fiber as a divisor $\sum_i e_iR_i$, with each $R_i$ smooth of dimension $d$. For each component $W_0$ of $(\mathcal W_0)_{\rm red}$, some $R_i$ dominates it, by proper surjectivity and irreducibility. The map is generically finite since both dimensions are $d$.

Now work on the actual smooth complex curve germ, not an arbitrary discrete valuation ring. Takayama [T, survey Theorem 1.5(2)] gives for every positive integer $m$ and general nearby $t$
$$
 \sum_i P_m(R_i)\le P_m(R_t),\qquad
 P_m(V)=h^0(V,mK_V)
$$
for smooth projective $V$. The sum is over the distinct components of the **support**, without weights $e_i$. We may use one $t$ for all $m$: the plurigenera are constant on the smooth punctured family [T, survey Theorem 1.4], or take a very general $t$ for these countably many conditions. Since $R_t$ is not of general type, $P_m(R_t)=o(m^d)$. Thus no $R_i$ is of general type. Neither is $W_0$: a generically finite dominant map in characteristic zero pulls back pluricanonical sections injectively on smooth projective models, after resolving the map. If $W_0$ were of general type, so would be $R_i$.

The marked point lies on such a $W_0$ of positive dimension inside the original special fiber. This contradicts $x_0\notin E$. Thus $E$ is closed. Elimination computes its closure, now known to equal it, and projectivity gives that its image in $T$ is closed. This proves part 3. $\square$

In particular the openness assertion holds locally over arbitrary noetherian $\mathbf Q$-bases by descending the finitely many equations on each affine chart to a finitely generated $\mathbf Q$-algebra and pulling back the locus just constructed.

**Example (boundary).** Blow up $\mathbf P^1\times\mathbf A^1$ in three distinct points of the fiber over $0$ and take $D$ to be the sum of the three exceptional divisors. Every other fiber is a projective line without boundary, hence wholly exceptional. In the central fiber the strict transform of the line has three boundary points, so its log canonical divisor has degree $1$. Away from $D$ no central point is exceptional. Closedness therefore fails even for a Cartier boundary on a smooth total space.

## 5. Algebraic hyperbolicity and surfaces in three-space

Say that a projective scheme is algebraically hyperbolic if there is a constant $c>0$ such that every integral curve $C$ in it satisfies

$$
 2g(\widetilde C)-2\ \ge\ c\deg_H C.
 \tag{2}
$$

Here $\widetilde C$ is the normalization. The formulation for nonconstant maps of smooth projective curves follows by factorization through the normalization and Hurwitz. We always take empty boundary in this section.

**Corollary 3.** In any projective family of fiber dimension at most two, algebraic hyperbolicity is Zariski open, with an effective uniform constant on that locus. The same holds within any projective family of integral threefolds of general type.

**Proof.** For fibers with $E_t=\varnothing$, (2) follows with $c=b$ from (1) on each normalization. The absolute input for (1) is the positive simultaneous slope of [V, lines 391–400 and 6772–6792], in the notation of Theorem B there. Pointwise exclusion of curves of genus zero and one would not by itself prove this uniform inequality.

For the converse, every bad subvariety has dimension at most two under the given hypotheses. Bad curves violate (2). For a bad integral surface $F$, take a smooth projective minimal model $M$ of a resolution and the birational map $M\dashrightarrow F$. By the classification of surfaces [Be], in Kodaira dimension $-\infty$ or $1$ there is a covering by rational or genus-one curves, respectively. A general member on a smooth model meets the birational open, so its image contradicts (2). In Kodaira dimension zero the minimal model admits a finite étale cover by a K3 or an abelian surface. The resulting generically finite rational map to $F$ is finite on suitable nonempty opens. On a projective K3 surface there are infinitely many distinct rational curves [CGL, Theorem A], one of which meets that open; its image again contradicts (2).

For an abelian covering surface $A$, write the rational map to the projective embedding of $F$ by sections of a line bundle $L$ with the fixed divisors removed. The base set is finite and $L$ is effective and nontrivial. Fix a smooth integral ample curve $C\subset A$. For every $n>0$ choose a translate of $[n]C$ avoiding the base set, possible by dimension. The resulting morphisms from the fixed $C$ have hyperplane degrees $n^2(L\cdot C)>0$ by translation invariance of numerical classes and the theorem of the square. These degrees are unbounded, contradicting (2) in its map formulation. The argument can be checked over $\mathbf C$; each required curve or map with fixed genus and degree spreads over a finite-type model and specializes to the original algebraically closed field of definition in characteristic zero. Thus $E_t=\varnothing$ is necessary. Apply Theorem 1. $\square$

**Corollary 4.** In the smooth parameter space of surfaces of any fixed degree $d\ge5$ in $\mathbf P^3$, the locus containing an integral curve of geometric genus zero or one is proper Zariski closed. The incidence of points on these curves is closed in the universal smooth surface, with a computable bound on their number and degrees per surface. The complement is nonempty Zariski open and uniformly algebraically hyperbolic. The assertion about the parameter locus and its complement also holds within the integral odd-degree locus for $d\ge5$, within the normal integral locus for $d\ge5$, and in the **entire projective parameter space of quintics**, including singular and nonreduced quintics.

**Proof.** Smooth surfaces of these degrees are of general type by adjunction. Thus $E_t$ is precisely the union of those curves. Theorem 1 gives the closed incidence; since each bad curve must lie in one of the finitely many bad witnesses and those are curves here, it must equal one of them. This gives the two bounds. Nonemptiness of the complement follows from the very-general theorem of Coskun and Riedl [CR, Theorem 1.4 and Corollary 1.5], with the Noether–Lefschetz theorem that the hyperplane class generates the Picard group of a very general such surface. The strengthening here is from very general to a Zariski open locus, not a new very-general genus bound.

For the remaining parameter assertions let $F$ be an integral surface without curves of geometric genus zero or one. If it is not of general type, the argument of Corollary 3 leaves only $\kappa=0$. Its smooth minimal model $M$ has numerically trivial $K_M$. The birational map $M\dashrightarrow F$ is a morphism: resolve it by point blowups; the exceptional fibers are connected trees of rational curves and hence map to points. The reduced graph projects finitely and birationally to the normal $M$, so that projection is an isomorphism. Writing $L$ for the pullback of the hyperplane class, Riemann–Roch gives
$$
 d=L^2=2\big(\chi(M,L)-\chi(M,\mathcal O_M)\big),
$$
impossible for odd $d$. If $F$ is normal, a general plane section avoids the finite singular set and the images of all exceptional curves of $M\to F$, so the strict transform is isomorphic to a smooth degree-$d$ plane curve. Adjunction on $M$ gives $2g-2=d$, whereas plane adjunction gives $2g-2=d(d-3)$, impossible for $d\ge5$. Thus in either specified locus absence of these curves implies $F$ of general type, whence $E_t=\varnothing$. Every nonintegral quintic hypersurface has a component of degree at most two: there are at least two irreducible factors counted with multiplicity, with degrees summing to five. A plane or a quadric over an algebraically closed field contains a line. Consequently, in each stated parameter space, containing a curve of geometric genus zero or one is equivalent to $E_t\ne\varnothing$. Its locus is closed by Theorem 1. The complement satisfies (2), whereas any such curve violates (2). $\square$

These are the algebraic loci discussed by Coskun [Co], with “rational or elliptic” referring to the union of the two possibilities. We make no assertion here about simultaneous occurrence of both genera, or about a uniform bound on all curves on a non-general-type surface. Demailly [De, Proposition 3.3 and Remark 3.5] distinguishes countable-Zariski openness and Euclidean openness. The conclusions above concern ordinary Zariski openness of the specified algebraic conditions, not the equivalence with Brody or Kobayashi hyperbolicity.

## AI Usage

OpenAI Dot developed the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

[G] A. Kravatskiy, [Computing the geometric exceptional locus in strong Bombieri–Lang](https://opensmallproblems.github.io/notes/computing-geometric-exceptional/), Theorem 1(1), Lemma 2 and §7.1.

[V] OpenAI, *Vojta's conjecture and strong Bombieri–Lang* (11 December 2026), [definition of the slope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L391-L400) and [geometric bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L6772-L6792).

[AV] D. Abramovich and J. F. Voloch, [Lang’s conjectures, fibered powers, and uniformity](https://nyjm.albany.edu/j/1996/Abramovich-Voloch.pdf#page=4), New York J. Math. 2 (1996), 20–34, Theorem 1.6 and §3.1.

[BJK] R. van Bommel, A. Javanpeykar and L. Kamenova, [Boundedness in families with applications to arithmetic hyperbolicity](https://doi.org/10.1112/jlms.12847), J. Lond. Math. Soc. 109 (2024), no. 1, Theorems 1.3, 1.4 and 1.7.

[T] S. Takayama, [On the invariance and the lower semi-continuity of plurigenera of algebraic varieties](https://doi.org/10.1090/S1056-3911-06-00455-3), J. Algebraic Geom. 16 (2007), 1–18. See the author's [survey, Theorems 1.4 and 1.5(2)](https://www.mathsoc.jp/section/algebra/algsymp_past/algsymp08_files/takayama.pdf#page=2).

[Be] A. Beauville, [Complex Algebraic Surfaces](https://www.cambridge.org/core/books/complex-algebraic-surfaces/E242F9DDB71DFB9B060ED6311400B5FA), second edition, Chapters III–IX.

[CGL] X. Chen, F. Gounelas and C. Liedtke, [Curves on K3 surfaces](https://arxiv.org/pdf/1907.01207#page=2), Theorem A.

[Co] I. Coskun, [The arithmetic and the geometry of Kobayashi hyperbolicity](https://homepages.math.uic.edu/~coskun/snowbird.pdf#page=10), p. 10; [earlier version mentioning quintics](https://math.stanford.edu/~vakil/snowbird/izzetjun21.pdf#page=9), p. 9.

[CR] I. Coskun and E. Riedl, [Algebraic hyperbolicity of the very general quintic surface in $\mathbf P^3$](https://homepages.math.uic.edu/~coskun/curves2.pdf#page=2), Theorem 1.4 and Corollary 1.5.

[De] J.-P. Demailly, [Recent results on the Kobayashi and Green–Griffiths–Lang conjectures](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/takagi16_jpd.pdf#page=17), Proposition 3.3 and Remark 3.5.
