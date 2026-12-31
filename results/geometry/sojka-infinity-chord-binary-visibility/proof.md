# Determination from interior infinity-chord data (2010)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

**Abstract.** We prove an exact countable criterion for unique determination of a convex body from consistent positive, negative, or mixed infinity-chord observations at finitely many interior sites, answering Sójka’s 2010 question without strict convexity. The criterion consists of geometric tests expressed as finite binary clauses. We also give the corresponding criterion when positive sites may lie on a competitor’s boundary, and refute both directions of Sójka’s mixed-density conjecture when the sign-site sets overlap. The criteria do not constitute a finite-time decision algorithm for arbitrary real data and do not address exterior sites.

## The question and the geometric data

Let $K$ be a convex body in $\mathbb R^n$, $n\ge1$, that is, a compact convex set with nonempty interior. For a point $p\in K$ and any nonzero vector $u\in\mathbb R^n$, write
$$
\rho_{K,p}(u)=\sup\{t\ge0:p+tu\in K\}.
$$
For a unit direction $u$ the positive infinity-chord observation is $\max(\rho_{K,p}(u),\rho_{K,p}(-u))$, and the negative observation is the corresponding minimum. They are even functions of $u$. This is Soranzo's definition [2], for a site belonging to the body. Sójka [1, Theorem 1.20] characterized uniqueness for negative observations; for strictly convex bodies, his Corollary 1.22 and Theorem 1.24 give density criteria for negative and positive observations, respectively. He then asks:

> When a convex body (not necessarily strictly convex) is determined by values of $+\infty$-chord functions at a finite number of internal points?
>
> [Sójka (2010), Problem 2.1, p. 201](https://www.degruyterbrill.com/document/doi/10.1515/dema-2010-0117/pdf?licenseType=open-access#page=15)

The following sentence asks for the mixed-sign case. In particular, the source seeks a determination criterion without already knowing the family of bodies with the given observations.

The data come from an actual convex body $K$, with finite sign-site sets $P_+,P_-\subset\operatorname{int}K$; either set may be empty. We distinguish two classes of competitors $M$ with the same observations. In the **interior class**, all sites must belong to $\operatorname{int}M$. In the **boundary-inclusive class**, the negative sites must belong to $\operatorname{int}M$ and the positive sites must belong to $M$. The first is the intended convention of the discussion following Proposition 1.23 in the source [1, p. 199]. It must be imposed explicitly: the bare equalities in Definition 1.11 [1, p. 194] do not by themselves imply that a positive site is interior to a competitor.

For example, a closed half-ball cut through the center of a ball has the same positive data at the center as the full ball. In dimension one, under the source's all-real radial definition, even $[1/2,1]$ has the same positive data at $0$ as $[-1,1]$. Thus the second class is a genuine relaxation, but neither class permits exterior positive sites. We do not claim a criterion for the unrestricted equalities with exterior-site competitors or for the separate Problem 2.2.

Let $R_p x=2p-x$. Every ray through $p\in K$ meets $K$ in the interval of radii $[0,\rho_{K,p}(u)]$: compactness attains the endpoint, and the segment to $p$ fills the interval. This also shows that the supremum is unchanged if all real radial parameters are permitted, since the nonnegative part contains zero. Thus the positive and negative observations are exactly the sets
$$
U_p=K\cup R_pK\quad(p\in P_+),\qquad I_q=K\cap R_qK\quad(q\in P_-),
$$
respectively. This symmetrization underlies Sójka's Proposition 1.3 [1, p. 190]. The $U_p$ and $I_q$, not the unknown body, are the inputs below. Write $U=\bigcap_{p\in P_+}U_p$, taking the whole space if there is no plus site. A competitor must be contained in $U$ and contain every $I_q$.

**Theorem 1.** For either competitor class, there is a countable test $C(x,H)$ constructed from the data and optional probes, a point $x$ and a closed halfspace $H$. It succeeds exactly when a competitor contains $x$ and is contained in $H$, with either condition omitted when its probe is absent. The test enumerates countably many seeds and requires, for some seed, satisfiability of every finite subsystem of explicit binary clauses.

In particular, the observations determine a unique body if and only if there are no rational point $x$ and rational closed halfspace $H$ with $x\notin H$ for which both $C(x,-)$ and $C(-,H)$ succeed. The union of the competitors is $\{x:C(x,-)\}$, and the complement of their intersection is the union of the complements of all rational halfspaces $H$ for which $C(-,H)$ succeeds.

A positive observation specifies, for every pair of reflected points in $U_p$, that at least one must belong to a realizing body. A negative observation instead specifies upper bounds by choosing signs of polar vectors. These are binary choices. The principal obstacle is that the known set $U$ need not be convex; pairwise visibility of selected points must suffice to keep their entire convex hull in $U$. The following lemma does precisely this.

**Lemma 1 (Visibility).** Let $C,D$ be closed convex sets, and suppose $[x,y]\subset C\cup D$ for all $x,y\in S$. Then $\overline{\operatorname{conv}}S\subset C\cup D$.

*Proof.* If either set is empty, the claim follows directly from convexity of the other. It suffices to show the inclusion for the convex hull, since the union is closed. Otherwise strictly separate a point $z$ of the hull outside the union from each of $C,D$, by affine functionals $a,b$ which are nonpositive on the respective sets and strictly positive at $z$. No segment between two members of $S$ maps under $(a,b)$ into the open positive quadrant. If every $a(x)\leq0$, $x\in S$, this already contradicts $a(z)>0$. Otherwise put
$$
c=\inf_{x\in S,\ a(x)>0}\frac{-b(x)}{a(x)}\geq0.
$$
The infimum is finite because the indexing set is nonempty and every such $x$ has $b(x)\leq0$. We have $ca(x)+b(x)\leq0$ when $a(x)>0$, and also when both coordinates are nonpositive. If $b(y)>0$, then $a(y)<0$: in the case $a(y)=0$, a sufficiently small positive proportion of any point with positive first coordinate would give both coordinates positive. For $a(x)>0$, the two coordinates of $(1-s)x+sy$ are simultaneously positive precisely when
$$
\frac{-b(x)}{b(y)-b(x)}<s<\frac{a(x)}{a(x)-a(y)}.
$$
There is no such $s$, so cross multiplication gives
$$
a(x)b(y)\leq (-b(x))(-a(y)),
\qquad\frac{b(y)}{-a(y)}\leq\frac{-b(x)}{a(x)}.
$$
Taking the infimum proves the required inequality at $y$ as well. The affine functional $ca+b$ is nonpositive on the hull but positive at $z$, a contradiction. $\square$

## The binary choices

Fix optional probes: a point $x$ to be contained in the competitor (or no point), and a closed halfspace $H$ to contain it (or the whole space). We first describe the interior class. Enumerate auxiliary closed balls with rational center and radii $1/(k+1)$, $k\in\mathbb N$, together with closed balls about every measurement site, using the same countable set of radii. For each such seed let $S_0$ be the union of these balls, all the known $I_q$, and the optional point. It is nonempty and compact. Its interior contains each site and the auxiliary center. Every compatible body that obeys the probes contains some such seed: its open interior contains a rational center and small balls around the finitely many prescribed sites and this center. It also contains each $I_q$.

Choose a countable dense subset of $S_0$ as mandatory points. Make the following binary choices, with fixed countable dense subsets determined from the known observations:

* For each plus site $p$ and each sampled point $z$ in $U_p$, choose the point $z$ or $R_pz$.
* For each minus site $q$, set $D_q=(I_q-q)^\circ$, where $A^\circ=\{v:\langle v,y\rangle\leq1\ \forall y\in A\}$ is the one-sided polar. Sample a countable dense subset of $\operatorname{ext}D_q$ in its relative topology. For each sampled $v$, choose the halfspace $\langle v,y-q\rangle\leq1$ or $\langle -v,y-q\rangle\leq1$.

The polar $D_q$ is compact because $I_q-q$ contains a neighborhood of the origin: if it contains the ball of radius $r>0$, a point of its polar has norm at most $1/r$. All the sampled sets have countable dense subsets in Euclidean space.

Require every mandatory and chosen point to lie in $U\cap H$; require every segment between two such points to lie in $U$; and require every such point to lie in each of the chosen halfspaces. Each check involves at most two binary slots. For example, if the positive choices at slots $i,j$ violate segment visibility when their values are $\alpha,\beta\in\{0,1\}$, forbid exactly that combination by the clause
$$
(b_i\ne\alpha)\;\lor\;(b_j\ne\beta).
$$
A check involving only one binary slot gives a unary clause (equivalently, a repeated literal). A mandatory-only check that succeeds needs no clause; one that fails is encoded by two opposite unary clauses on a dummy variable, forcing a contradiction. Thus the constraints are two-literal clauses. A finite subsystem uses finitely many Boolean variables, and its satisfiability is an ordinary finite binary-clause test.

We prove that the constraints for a fixed seed are satisfiable if and only if a realizing body contains that seed and satisfies the probes.

### Necessity

Let $M$ be such a body. For every sampled $z\in U_p=M\cup R_pM$, at least one of the opposite points belongs to $M$. At a minus site put $B=(M-q)^\circ$. Both $B$ and $-B$ are nonempty compact convex sets since $q$ is interior to $M$. Bipolarity gives
$$
D_q=\overline{\operatorname{conv}}(B\cup(-B))
    =\operatorname{conv}(B\cup(-B)).
\tag{1}
$$
Indeed the polar of the closed convex hull on the right is $(M-q)\cap(-(M-q))$; taking another polar proves the first equality. The second follows because the hull of two compact convex nonempty sets is the compact set of segments joining one point of each. Bipolarity itself follows directly from strict separation of an exterior point from a closed convex set containing the origin: the supremum of the separating linear functional on the set is nonnegative, so a strictly positive threshold between this supremum and its value at the exterior point normalizes the separating functional. Each extreme point of (1) lies in $B\cup(-B)$; otherwise it is a strict convex combination of two distinct hull generators. Choose its sign so the selected halfspace contains $M$. The three kinds of constraints now hold by convexity and the data.

### Sufficiency

Let $S$ be the selected and mandatory points, and put $M=\overline{\operatorname{conv}}S$. The points are bounded, since the seed and finitely many $U_p$ are compact, and every selected point belongs to its $U_p$. If there are no plus sites only the seed points occur. Thus $M$ is a compact convex body. Closedness gives $S_0\subset M$, so all sites are interior and $I_q\subset M$. By the visibility lemma for $K,R_pK$, $M\subset U_p$ for every $p$. This invocation only uses the consistency of the known $U_p$ as the union of two closed convex sets. The symmetry of $U_p$ gives $M\cup R_pM\subset U_p$. This union is closed and contains every sampled $z\in U_p$ by its selected sign. Density gives equality.

For a minus site, the inclusion $I_q\subset M\cap R_qM$ follows from the symmetry of $I_q$. Suppose $x\in M\cap R_qM$ and put $z=x-q$. Every chosen halfspace contains both $q+z$ and $q-z$, since it is closed and convex and contains the generating points. Thus $\langle v,z\rangle\leq1$ for each sampled extreme point $v$ of $D_q$, regardless of the choice of its sign. Density gives the same inequality at every extreme point. A nonempty compact convex set has an extreme point, for instance a maximizer of the squared norm. It is the closed convex hull of its extreme points: if not, separate an excluded point from that closed hull; maximize the separating functional on the compact set, then maximize the squared norm on its maximum face. Any expression of a point on the maximum face as a strict convex combination of two points of the set has both points on that face. Any strict convex combination on that face of two distinct points has strictly smaller squared norm than the weighted average, so this maximizer is extreme, a contradiction to separation. Therefore the inequality holds for every $v\in D_q$, giving $z\in D_q^\circ=I_q-q$ by bipolarity. All probes hold, and this proves the fixed-seed equivalence.

### Positive sites on a competitor’s boundary

The same argument permits plus sites on the boundary of a competitor: omit the closed balls about the plus sites from the seed. Equality $M\cup R_pM=U_p$ implies $p\in M$ since $p\in U_p$ and $R_pp=p$. The radial-interval argument remains valid at such a site, and the minus sites remain interior. Conversely every competitor in this version contains an enumerated seed with the auxiliary ball and the minus-site balls. The binary rules themselves are unchanged. This variant does not permit exterior sites.

## Countable tests and uniqueness

By compactness of the product of two-point spaces, a fixed seed's clauses have a common assignment if and only if every finite subsystem is satisfiable: each clause defines a closed cylinder, and the finite intersection property gives the result. Let $C(x,H)$ mean that some seed passes all its finite tests, omitting a probe when absent. We have proved
$$
C(x,H)\quad\Longleftrightarrow\quad
\text{a realizing body contains }x\text{ and is contained in }H.
$$
Consequently the family is unique exactly when no rational pair $x,H$ with $x\notin H$ has both $C(x,-)$ and $C(-,H)$. Here a rational halfspace has rational coefficients in Euclidean coordinates, and a dash denotes an absent probe. In fact, if two bodies differ, the interior of one contains a rational point not in the other: a full-dimensional closed convex body is the closure of its interior. Strictly separate that point from the other compact body. The strict inequalities persist under sufficiently small perturbations of the affine coefficients, uniformly on the compact body, so the separating halfspace can be chosen rational. Conversely two successful probes with $x\notin H$ produce different solutions. The consistency assumption supplies at least one solution.

The union of the solution bodies is exactly $\{x:C(x,-)\}$. The complement of their intersection is the union of the complements of all rational halfspaces $H$ for which $C(-,H)$ holds; strict separation from a particular missing body proves the nontrivial inclusion. All seed and clause indices and the rational probe families are countable. Failure of $C$ means a finite obstruction **for each** seed, not a single obstruction over all seeds or a terminating decision algorithm for arbitrary continuous input.

## The mixed-density conjecture

Conjecture 1.25 [1, p. 201] concerns strictly convex bodies and asks whether uniqueness from finite mixed interior data is equivalent to density in the boundary of the union of the strict-near and strict-far observed boundary parts. The sign-site sets are not required to be disjoint. Definition 1.5 [1, p. 191] compares opposite radii along $x-p$.

**Proposition 1.** In every dimension $n\ge1$, there is a strictly convex body uniquely determined by mixed infinity-chord data at a shared site but with empty union of the strict boundary parts. There is also a strictly convex body not uniquely determined by those mixed data, although the union of the strict parts is dense in its boundary. Both assertions hold for the two competitor classes in Theorem 1.

*Proof.* We take both signs at $p=0$. For a boundary point $x$ and the nonzero direction $x-p$, the radial value $\rho_{K,p}(x-p)$ is precisely one. Indeed convexity from an interior point implies that any point strictly short of the positive endpoint is interior, while the endpoint cannot be interior. Equality with the opposite radial value thus holds exactly when $R_px\in\partial K$. Consequently the union of the strict-near and strict-far sets at this same site is
$$
\partial K\setminus R_p(\partial K).
\tag{2}
$$

First take the centered closed ball $K=B(0,r)$, $r>0$. Both known sets equal $K$, so any realizing $M$ satisfies $M\cup(-M)=M\cap(-M)=K$, forcing $M=K$. But the strict parts in (2) are empty and the boundary is nonempty in positive dimension.

For the converse, choose $K=B(a,r)$ with $0<\|a\|<r$. Its reflected ball differs and shares the two observations, so uniqueness fails. On the sphere $\partial K$, membership in the reflected sphere is equivalent to $\langle x,a\rangle=0$, by subtracting the squared distances to $a$ and $-a$. The non-equatorial part is dense: at a point $x$ of this equator, $\|x\|^2=r^2-\|a\|^2>0$. The continuous meridian
$$
z(t)=ta+\sqrt{\frac{r^2-(t-1)^2\|a\|^2}{\|x\|^2}}\,x,
\qquad 0<t<1,
$$
lies on the original sphere by orthogonality and the identity $\|z(t)-a\|^2=r^2$, tends to $x$ as $t\downarrow0$, and satisfies $\langle z(t),a\rangle=t\|a\|^2>0$. Therefore (2) is dense. In dimension one the equator is empty. These are counterexamples to both directions of the literal conjecture with overlapping sign sites, not to any separately posed disjoint-site refinement. Both balls are strictly convex, and both interpretations of the plus-site interior condition coincide here because the shared site is also a minus site.

## Related work

Soranzo [2] introduced the infinity-chord observations and gave, among other results, determining pairs of suitably placed interior points for positive data (Theorem 2.3). The joint paper of Soranzo and Sójka [3] also studies mixtures with finite exponents. Sójka's pure-negative and strictly convex criteria were recalled above. Our construction provides a data-only criterion in both site classes without strict convexity. Separation, polarity, compactness and finite two-literal satisfiability are classical. No priority claim is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3d8f14492e0c04ea462e3fda2c87d31e878de5f6/results/geometry/sojka-infinity-chord-binary-visibility/lean) verifies the data-to-body equivalence for all finite sign-site families, both site conventions, the visibility lemma, the polar and extreme-point steps, the binary realization equivalence, countable rational probe tests, uniqueness and the union and intersection formulas. It also verifies the seedwise finite-obstruction condition and the two ball counterexamples in every positive dimension. The formal statements use the measured body and all competitors with their stated site constraints; both directions are proved. No additional mathematical assumptions are needed. The verified criterion concerns satisfiability of finite subsystems, not a finite-time algorithm for arbitrary real observations.

## AI Usage

OpenAI Dot developed the original visibility lemma, binary characterization and mixed-density counterexamples. A subsequent AI formalization used a slope-infimum proof of visibility, dense samples of the entire symmetrized sets and compact ball seeds, and made both site conventions and the density argument explicit.

## AI Reviewers

A separate OpenAI reviewer checked the original argument. Another independent OpenAI Dot reviewer checked the modified mathematical proof, its correspondence to the source's measurement conventions, and all 18 Lean modules by fresh compilation.

## Revision history

First published 23 December 2026; revised 31 December 2026. Compared with the [first published version](https://github.com/alexlegeartis/MathNotSlop/blob/32513177dfde342c19fb807204d0638ca5143396/results/geometry/sojka-infinity-chord-binary-visibility/note.pdf), the visibility and reconstruction arguments are simplified, and the independent formal verification is added. The interior condition, previously included through optional neighborhoods, is now imposed explicitly in the main statement; the boundary-inclusive variant is stated separately. The distinction from the bare source equations at exterior sites and the proof of the mixed-density counterexamples are made explicit. The intended interior-site result is unchanged.

## References

[1] Grzegorz Sójka. Determination of convex bodies by $-\infty$-chord functions. *Demonstratio Mathematica*, 43(1):187–202, 2010. [doi:10.1515/dema-2010-0117](https://doi.org/10.1515/dema-2010-0117)

[2] Alessandro Soranzo. [Determination of convex bodies from $\pm\infty$-chord functions](https://rendiconti.dmi.units.it/volumi/30/10.pdf). *Rendiconti dell'Istituto di Matematica dell'Università di Trieste*, 30:129–139, 1998.

[3] Alessandro Soranzo and Grzegorz Sójka. Some results about $+\infty$-, $-\infty$- and $i$-chord functions. *Demonstratio Mathematica*, 39(1):183–194, 2006. [doi:10.1515/dema-2006-0122](https://doi.org/10.1515/dema-2006-0122)
