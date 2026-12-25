# Exhaustion by polyhedral harmonics of every skeleton

Original questions: [Primary source 1](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0984-10.pdf#page=7); [Primary source 2](https://ndl.ethernet.edu.et/bitstream/123456789/13111/1/116.pdf#page=152).

## The question and the setting

Iwasaki Iwasaki (1997), p. 102, Problem 4.1, asks for a sequence of polytopes with ample symmetry approaching the unit ball, whose skeleton harmonic spaces form a nested sequence exhausting all harmonic polynomials. Problems 7.3 and 7.4 of Iwasaki (1999), p. 149, ask the same and the weaker dimension-divergence question respectively. The author gives the planar case and credits Seymour–Zaslavsky’s spherical-design result for the vertex case. We prove the stronger exhaustion for all $k$ simultaneously in every dimension $n\ge2$. The author’s solid polytopes are finite unions of bounded full-dimensional closed convex polytopes, explicitly without requiring connectedness or convexity ( Iwasaki (1997), p. 96). We adhere to that definition. Let $P(k)$ be the $k$-skeleton with Euclidean $k$-measure $\mu_k$ (counting measure for vertices). Denote by $H_{P(k)}$ the space of continuous functions on $\mathbb R^n$ satisfying $$f(x)=\frac{1}{\mu_k(P(k))}\int_{P(k)}f(x+r y)\,d\mu_k(y)$$ for every $x$ and all sufficiently small $r>0$, locally uniformly in $x$. Ample symmetry means that the full orthogonal stabilizer acts irreducibly. Iwasaki’s Theorem 1.3 gives finite-dimensional polynomial spaces $H_{P(k)}$, consisting of ordinary harmonic polynomials when $P$ has ample symmetry.

#### Lemma.

For $n\ge2$, any $D\in\mathbb N$ and $\varepsilon>0$, there is an ample-symmetry solid polytope $P\subset B^n$ at Hausdorff distance less than $\varepsilon$ from the closed unit ball. Every harmonic polynomial of degree at most $D$ belongs to $H_{P(k)}$ for every $0\le k\le n$.

<div class="proof">

*Proof.* Fix a finite irreducible subgroup $G\subset SO(n)$, for instance the orientation-preserving signed permutation matrices. In dimension two this contains a right-angle rotation; in higher dimensions the diagonal sign subgroup separates coordinate axes and the full signed permutations act transitively on them, proving irreducibility.

The compact path-connected quotient $G\backslash SO(n)$ has the full-support probability measure obtained from Haar measure. Its metric is the minimum operator-norm distance between representatives. To each matrix-entry monomial $p$ of degree at most $D$ associate the continuous quotient function $$F_p([R])=\frac1{|G|}\sum_{g\in G}p(gR).$$ In addition take continuous nonnegative bump functions supported in the balls of radius $\delta/2$ around a finite $\delta/2$-net of the quotient, positive at their centers. Apply the general equal-weight averaging theorem of Seymour and Zaslavsky Seymour and Zaslavsky (1984) to all these functions. This theorem gives a finite set of distinct nodes whose averages equal the corresponding integrals (also stated as Theorem 2.21 in Bannai and Bannai (2009)). Since each bump has positive integral, the nodes form a $\delta$-net. Lifting all nodes and all their left $G$-translates gives a finite set $\mathcal A\subset SO(n)$, a $\delta$-net, invariant under left multiplication by $G$. Distinct cosets and the free action ensure all lifts are distinct. Haar invariance gives $$\frac1{|\mathcal A|}\sum_{T\in\mathcal A}p(T)=\int_{SO(n)}p(T)\,dT$$ for every polynomial $p$ in matrix entries of degree at most $D$.

Choose a unit vector $e$ avoiding the finitely many proper linear kernels of $T-T'$ for distinct rotations. Then $Te$ are distinct and form a $\delta$-net of the sphere. At radii $r_j=j/(J+1)$ for $1\le j\le J$, the centers $r_jTe$ form a $(\delta+1/(J+1))$-net of the ball. Choose $\delta,J$ so this bound is strictly below $\varepsilon$. Take a centered closed cube $Q$ of positive circumradius smaller than half the minimum center separation and smaller than $1/(J+1)$. Put $$P=\bigcup_{j=1}^J\ \bigcup_{T\in\mathcal A} T(r_je+Q).$$ All cells are disjoint with positive gaps and contained in the ball. Their centers guarantee Hausdorff approximation. The group $G$ permutes the cells, so $P$ has ample symmetry. Its $k$-skeleton is the disjoint union of the rotated cell skeletons.

For any harmonic polynomial $f$ of degree at most $D$, the map $T\mapsto f(x+rTy)$ is a polynomial in matrix entries of degree at most $D$. Its rotation average equals $f(x)$ by the spherical mean-value theorem (including $y=0$). Consequently $$\frac1{|\mathcal A|}\sum_{T\in\mathcal A}f(x+rTy)=f(x).$$ Integrating over each base-cell skeleton and summing over the shells, using invariance and additivity of Euclidean $k$-measure, proves the asserted mean values for all $k,x,r$. ◻

</div>

#### Theorem.

There is a sequence $P_m\to B^n$ in Hausdorff distance, each with ample symmetry, such that every $H_{P_m(k)}$ is strictly contained in $H_{P_{m+1}(k)}$ and their union is the full space of harmonic polynomials, simultaneously for $0\le k\le n$.

<div class="proof">

*Proof.* Apply the lemma first with $D_1\ge1$ and $\varepsilon_1=1$. Given $P_m$, use Iwasaki’s finite-dimensionality theorem to choose $b_m$ bounding the degrees of every basis polynomial in all $n+1$ spaces. Apply the lemma with $D_{m+1}\ge\max(b_m+1,m+1)$ and $\varepsilon_{m+1}=1/(m+1)$. The previous spaces are included in the next ones by construction. Since $\operatorname{Re}(x_1+ix_2)^{b_m+1}$ exists in dimension $n\ge2$, all inclusions are strict. Since $D_m\to\infty$, every harmonic polynomial is eventually included. Every space consists of harmonic polynomials by ample symmetry. Dimensions therefore diverge, answering Problem 7.4 as well. ◻

</div>

This is an existence proof via the general averaging-set theorem. The previously known vertex and planar cases, and the weaker dimension-divergence result in dimension four discussed by Iwasaki (1999), are not new claims. The construction deliberately uses disconnected unions, which the original definition allows. It does not assert convex or connected examples, convergence of volume, or a quantitative bound on the number of cells.

## AI Usage

OpenAI Dot selected the original questions, constructed the equal-weight rotation designs on a group quotient and developed the disjoint-cell exhaustion proof.

## AI Reviewers

The root independently checked the 1997 source definition and theorem, 1999 Problems 7.3–7.4 and prior cases, the averaging-set hypotheses, group irreducibility, net construction, and mean-value and degree induction. No human peer review or formal verification is claimed.

Bibliographic details and citations are in the [TeX source](note.tex) and [references](refs.bib).
