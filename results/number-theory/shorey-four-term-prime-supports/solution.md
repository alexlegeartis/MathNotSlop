# Four-term arithmetic progressions with matching prime divisors

**Alexey Kravatskiy · 14 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

We prove a finiteness statement for Shorey's arithmetic-progression variant of the Erdős–Woods problem, using the truncated Vojta inequality of OpenAI, Theorem A. The key case is that of four terms with both common differences allowed to vary. A height argument confines all but finitely many solutions to curves. A curve supporting infinitely many solutions would give two finite coverings of the same four-punctured sphere. We rule them out by showing that its uniformizing group is nonarithmetic. In fact the product of the primes at which the supports differ grows at least as a positive power of the multiplicative height. The finite list is computable in principle; we do not determine whether it is empty.

## 1. The four-term problem

Write $\operatorname{rad}(m)=\prod_{p\mid m}p$ for a positive integer $m$. Shorey asked whether two primitive arithmetic progressions with the same prime divisors at each of sufficiently many initial terms must coincide [6, p. 256]. For three terms, the progressions $(2,3,4)$ and $(2,9,16)$ show that this fails. Balasubramanian, Langevin, Shorey and Waldschmidt [1, pp. 296–297] proved, assuming $abc$, that only finitely many distinct pairs agree for five terms. Their three-term finiteness result fixes the two common differences. They also asked whether a pair with precisely four matching terms exists.

**Theorem 1.** Assume the effective truncated Vojta inequality in [4, Theorem A]. There are only finitely many quadruples of positive integers $(x,y,d,e)$ satisfying
$$
\gcd(x,d)=\gcd(y,e)=1,\qquad (x,d)\ne(y,e),
$$
$$
\operatorname{rad}(x+id)=\operatorname{rad}(y+ie)\qquad(0\le i\le 3).
$$

In the notation of [1], the conclusion is finiteness for $K\ge 4$, including the case $K=4$. The proof neither enumerates the exceptional pairs nor rules them out. We use the height inequality on a surface and on curves; the usual rational $abc$ inequality alone is not the input.

## 2. Reduction to curves

For clarity, the degree-one case of [4, Theorem A] used here is as follows. On a smooth proper integral variety $X$ over a number field $L$, let $D$ be a reduced divisor with geometric normal crossings, possibly empty, and $A$ a big line bundle. Fix a model, a finite set $S$ of places including the archimedean ones and the bad places, and a rational $\epsilon>0$. Outside a proper closed subset containing $D$, for $P\in X(L)$ one has
$$
h_{K_X+D}(P)\le N_S^{(1)}(D,P)+\epsilon h_A(P)+O(1).
$$
Here the field discriminant is constant. Each finite place outside $S$ where $P$ meets $D$ contributes its normalized logarithmic norm once, even at an intersection of components.

**Lemma 2.** Under the hypothesis of Theorem 1, all but finitely many solutions, represented by $(u,v)=(x/d,y/e)$, lie on a fixed finite union of curves in $\mathbb P^1\times\mathbb P^1$.

**Proof.** Put $T=\{0,-1,-2,-3\}$ and take
$$
X=\mathbb P^1\times\mathbb P^1,\qquad
D=(T\times\mathbb P^1)\cup(\mathbb P^1\times T).
$$
Use the product model over $\mathbb Z[1/6]$ and $S=\{\infty,2,3\}$. The divisor has simple normal crossings and $K_X+D$ has bidegree $(2,2)$. Write $H=h(u)+h(v)$, where $h(a/b)=\log\max(|a|,|b|)$ in lowest terms.

If a prime contributes to the truncated count, it divides $x+id$ or $y+ie$ for some $i$, hence both for the same $i$. As in [1], it divides $\Delta=xe-yd$. Primitivity and distinctness imply $\Delta\ne0$. Thus
$$
N_S^{(1)}(D,(u,v))\le \log|\Delta|\le H+\log 2.
$$
Taking $L=\mathbb Q$, $A=\mathcal O(1,1)$ and $\epsilon=1/2$ gives $2H\le 3H/2+O(1)$ off a proper closed set. Bounded height gives only finitely many rational pairs, each determining the primitive progressions uniquely. The remaining positive-dimensional components are curves.
$\square$

For each geometric curve component, work over a fixed number field $L$ over which it and the finite sets below split. Ignore the finitely many singular points and intersections of distinct components. The diagonal and components of $D$ contain no solutions. On the smooth projective normalization $C$, let $f,g:C\to\mathbb P^1$ be the two projections. They are distinct, and each remaining solution on the component has a unique lift in $C(L)$ since normalization is an isomorphism over the smooth locus. Write $q$ for the genus of $C$ and define
$$
M=\{P\in C(\overline L): f(P)\ne g(P),\quad f(P)\in T\ \text{or}\ g(P)\in T\}.
$$

**Lemma 3.** If this component contains infinitely many solutions, then $2q-2+|M|\le0$.

**Proof.** The lifted points are integral away from $M$ outside a fixed finite set of places. Indeed, enlarge $S$ over $L$ so that $C$ has a smooth proper model, the maps extend, the points of $M$ give sections, and at every such section the distinct values $f(P),g(P)$ remain distinct after reduction. This removes only finitely many places. If a lift reduced to $P\in M$, one coordinate would reduce to a mark $-i$ and the other would not. For a primitive pair $x,d$, reduction of $x/d$ to $-i$ at a place above $p$ is equivalent to $p\mid x+id$. This contradicts prime support equality.

If $2q-2+|M|>0$, apply the same inequality on $C$ with the reduced divisor $M$, a line bundle $A$ of positive degree and rational $0<\epsilon<(2q-2+|M|)/\deg A$. The truncated count vanishes. The height of the positive-degree rational divisor $K_C+M-\epsilon A$ is bounded above off a finite set. After clearing denominators this is an ample height, contradicting infinitude by Northcott's theorem.
$\square$

## 3. Rigidity of the exceptional curves

**Lemma 4.** If $2q-2+|M|\le0$, both maps have the same positive degree $n$. Their inverse images of $T$ coincide as sets, say $U=f^{-1}(T)=g^{-1}(T)$, and all their ramification lies in $U$. Exactly $2n$ points of $U$ have $f(P)=g(P)$; at each of them the pullback of the diagonal has multiplicity one. The only possibilities for $(q,|M|)$ are $(1,0)$ and $(0,2)$.

**Proof.** A constant projection must lie outside $T$, forcing at least four points in $M$ from the other projection. For nonconstant maps, take $n=\deg f\ge\deg g$ after switching them if needed. Riemann–Hurwitz bounds the number of distinct preimages of the marks from below:
$$
|f^{-1}(T)|\ge 4n-(2n+2q-2)=2n+2-2q.
$$
Every such preimage outside $M$ lies on the diagonal, whose pullback has degree $\deg f+\deg g$ since $f\ne g$. Consequently
$$
2n\le 2n+2-2q-|M|\le |f^{-1}(T)\setminus M|
\le \deg f+\deg g\le 2n.
$$
Equality gives all the assertions for $f$, in particular $M\subset f^{-1}(T)$, simple intersections with the diagonal, and no ramification away from the marks. The same calculation now applies to $g$. Each inverse image consists of $M$ and the same $2n$ diagonal points.
$\square$

Let $Y=\mathbb P^1(\mathbb C)\setminus T$ and write $Y=\Gamma\backslash\mathbb H$, with $\Gamma$ a torsion-free lattice in $\mathrm{PSL}_2(\mathbb R)$.

**Lemma 5.** If $\Gamma$ is nonarithmetic and $f,g:C\setminus U\to Y$ are the two finite unramified coverings of Lemma 4, their local degrees agree at every $P\in U$ for which $f(P)=g(P)$.

**Proof.** Use $f$ to identify $C\setminus U$ with $\Lambda\backslash\mathbb H$ for a finite-index subgroup $\Lambda\subset\Gamma$. Lifting the second covering to the universal covers gives an automorphism $R$ of $\mathbb H$ such that $R\Lambda R^{-1}$ also has finite index in $\Gamma$. Thus $R$ belongs to the commensurator of $\Gamma$.

Choose a cusp lift of $P$. Its image under $R$ represents the same $\Gamma$-cusp, so we may left-multiply $R$ by an element of $\Gamma$ to fix that lift. In coordinates placing it at infinity with primitive $\Gamma$-translation $T_0:z\mapsto z+1$, let $m,m'$ be the local degrees. A positively oriented loop upstairs wraps $m$ times around the first target cusp and $m'$ times around the second. Hence
$$
R T_0^m R^{-1}=T_0^{m'}.
$$
If $m\ne m'$, the affine transformation $R$ has dilation $m'/m\ne1$. Conjugating $T_0$ by powers of $R$ or its inverse gives nontrivial translations tending to the identity. The closure of the commensurator then contains all translations. Conjugation by a lattice element moving infinity gives a second full unipotent subgroup fixing a different point. After a translation these are the upper and lower unipotent subgroups, which generate $\mathrm{PSL}_2(\mathbb R)$. This contradicts the commensurator criterion of Margulis [3; 2, Theorem 1.2].
$\square$

## 4. The four marked points

**Lemma 6.** The uniformizing lattice of $Y$ is nonarithmetic.

**Proof.** First we bound the number of conformal types of arithmetic spheres punctured at four real points. Complex conjugation acts isometrically for the complete hyperbolic metric. Its fixed arcs are geodesics. The two halves are simply connected, and a lift of either half is an ideal quadrilateral: its boundary consists of four geodesic sides, with adjacent sides limiting to the same ideal point at their common cusp. Equivalently, the lifts of the real arcs cut the upper half-plane into convex regions; the quotient on each region is one-to-one since the half is simply connected. Reflection across the sides interchanges the halves. The orientation-preserving group of even products of reflections uniformizes their double.

Normalize the ideal vertices in cyclic order to $0,1,t,\infty$ with $t>1$. The parameter $t$ describes the hyperbolic quadrilateral; we do not identify it with the cross-ratio of the four punctures in the compactified sphere. Products of adjacent reflections at infinity and at zero give, up to inversion,
$$
z\longmapsto z+2t,\qquad z\longmapsto \frac{z}{1-2z}.
$$
Indeed the sides there lie on the vertical lines through $0,t$ and the semicircle with diameter $[0,1]$. Multiplying the $k$th power of the first matrix by the second gives trace $2-4kt$ up to sign.

For an arithmetic lattice, Takeuchi's criterion [5; 2, Theorem 2.1] says that traces are algebraic integers in a number field and that any embedding nontrivial on the field of squared traces sends the trace set to a bounded set. The displayed family is unbounded under every embedding since the image of $t$ is nonzero. Thus the field of squared traces is $\mathbb Q$. From the squares for $k=1,2$ it follows that $4t$ is rational, and integrality makes it an integer. A cyclic change of vertices replaces $t$ by $t/(t-1)$, so $4t/(t-1)$ is also integral. The two positive integers
$$
4t-4,\qquad \frac{4t}{t-1}-4
$$
have product $16$ and are interchanged by this cyclic change. There are just three unordered factor pairs. Each gives at most one ideal quadrilateral up to isometry and hence at most one conformal double.

We exhibit three distinct arithmetic doubles. The first, with punctures $0,1,-1,\infty$, covers the thrice-punctured sphere by $z\mapsto z^2$. The latter is uniformized by the principal level-two subgroup of the modular group. For the other two, set
$$
\begin{aligned}
A_5&=1+12z+14z^2-12z^3+z^4,\\
B_5&=-1-18z-75z^2-75z^4+18z^5-z^6,\\
D_5&=z^5(z^2-11z-1),\\
A_6&=1+12z+30z^2+12z^3+9z^4,\\
B_6&=-1-18z-99z^2-180z^3-135z^4+54z^5+27z^6,\\
D_6&=z^6(z+1)^3(9z+1).
\end{aligned}
$$
Direct multiplication gives $A_j^3-B_j^2=1728D_j$ and $\gcd(A_j,D_j)=1$ for $j=5,6$. The rational map $J_j=A_j^3/(1728D_j)$ has degree $12$ and four poles including infinity. The ramification contributions above $0,1,\infty$ are at least $8,6,8$ respectively. Their sum is $22$, the full Riemann–Hurwitz total. The indices over $0$ and $1$ are therefore exactly $3$ and $2$, and there is no other branching away from the poles. Deleting the poles yields an orbifold cover of the modular orbifold of signature $(3,2,\infty)$. The corresponding groups have finite index in the modular group and hence are arithmetic.

The pole sets are $\{0,\infty,(11\pm5\sqrt5)/2\}$ and $\{0,-1,-1/9,\infty\}$. Together with the harmonic example, their cross-ratio orbits have representatives that are irrational, $1/9$, and $1/2$, respectively. These orbits are distinct and exhaust the real arithmetic possibilities. The orbit for $T$ is
$$
\{1/4,\,3/4,\,4,\,4/3,\,-3,\,-1/3\},
$$
which contains none of the three representatives.
$\square$

## 5. Conclusion

**Proof of Theorem 1.** If infinitely many solutions exist, Lemmas 2–4 give a curve with two coverings as in Lemma 5. By Lemmas 5 and 6, at each of the $2n$ matched points the local degrees agree. They must both be one, since otherwise the diagonal would have multiplicity at least two.

For genus one, all points over the marks are matched, leaving no ramification, whereas Riemann–Hurwitz requires $2n$. For genus zero, all $2n-2$ units of ramification for each map must lie at the two points of $M$. Each map thus has local degree $n$ at both. Their images under a given map are distinct and the corresponding fibers are exhausted by these two points. Since the other fibers are matched, both maps take $M$ to the same unordered pair of marks, in opposite orders.

Take the points of $M$ as $0,\infty$ on the source. After separate target coordinate changes each map is a nonzero multiple of $z^n$, as its zero and pole have order $n$. Thus $g=L\circ f$ for a Möbius transformation $L$ fixing two marks individually and exchanging the other two. Sending its fixed marks to $0,\infty$ makes $L$ multiplication by $-1$, forcing a harmonic quadruple. The cross-ratio orbit above excludes this. This proves finiteness.
$\square$

**Corollary 7 (separation of prime supports).** For two distinct primitive progressions as in Theorem 1, without assuming matching prime divisors, let $B$ be the product of the distinct primes that divide exactly one of $x+id,y+ie$ for at least one $i\in\{0,1,2,3\}$. Under the same hypothesis there are absolute constants $c,\delta>0$ such that
$$
B\ge c\big(\max(x,d)\max(y,e)\big)^\delta.
$$

**Proof.** In Lemma 2 each contributing prime divides $\Delta$ or $B$. Thus $N_S^{(1)}\le H+\log B+O(1)$ and $\log B\ge H/2-O(1)$ outside a fixed proper closed set. On each relevant normalized curve, the argument of Lemma 3 gives $N_S^{(1)}(M,P)\le\log B$: every contributing place lies over a prime dividing $B$, and the normalized weights above $p$ sum to at most $\log p$.

Lemmas 4–6 and the two genus cases in the proof of Theorem 1 give $t=2q-2+|M|>0$ without using any arithmetic assumption on the points of the curve. Set $A=(f,g)^*\mathcal O(1,1)$ and $\epsilon=t/(3\deg A)$. The divisor $K_C+M-2\epsilon A$ has positive degree, so its height is bounded below. Applying [4, Theorem A] on this curve gives, off finitely many points,
$$
2\epsilon H-O(1)\le h_{K_C+M}(P)\le\log B+\epsilon H+O(1).
$$
Take the minimum of $1/2$ and the finitely many positive values of $\epsilon$, and decrease $c$ to account for the remaining points.
$\square$

## 6. Effectivity

**Corollary 8.** With the algorithm in [4, Theorem A], the finite list in Theorem 1 is computable.

**Proof.** In positive dimension [4] allows any prescribed integer in place of the additive constant, at the cost of changing the computed closed subset. We use the exact height presentations specified there. On the surface take the Segre coordinates for $\mathcal O(1,1)$ and their pairwise products for $\mathcal O(2,2)$. The resulting heights are exactly $H$ and $2H$. With $r=1$, $\epsilon=1/2$ and constant $-2$, the inequality off the computed set would imply
$$
2H\le 3H/2+\log 2-2,
$$
which is impossible. Hence every solution lies in the computed proper closed subset.

Decompose it geometrically. Isolated points, singularities and intersections of distinct components give computable finite lists. Any rational point on a component not defined over $\mathbb Q$ belongs to an intersection with a distinct conjugate. Discard the diagonal and the components of $D$. For every remaining geometrically irreducible curve defined over $\mathbb Q$, compute its smooth projective normalization $C$ over $\mathbb Q$, the projections and the reduced divisor $M$ of Lemma 3. The set $M$ is Galois invariant and its points need not be individually rational.

Here is one way to compute simultaneous exclusions for the reduction argument. Use projective equations for $C$ and $M$, with their closures over a localization of $\mathbb Z$. In a splitting field of $M$ list the geometric points of $M$ as projective sections. Clear denominators on finite charts of the morphisms $f,g$ and invert the primes at which the charts might fail to cover or agree. Remove primes at which the support of the model of $M$ might differ from the union of the sections or the two values at a section might become equal. These finite exclusions can be computed by clearing denominators in the Nullstellensatz certificates on affine charts for the support equalities and the chart cover, and in the nonzero coordinate minors for the distinct images. Equivalently, eliminate the variables from the constructible failure loci over the integer ring: the projections miss the generic point and are finite. Omit all underlying rational primes, together with $2,3$. Thus a contact with the chosen model of $M$ outside this single set of places contradicts prime support equality, exactly as in Lemma 3. The truncated count on every lifted solution is zero.

Write $A=K_C+M$ in additive notation. Its degree is positive by Lemmas 4–6 and the genus cases of Theorem 1. Riemann–Roch gives a nonzero global section over $\mathbb Q$ $s\in H^0(C,A)$ since $\deg A+1-q>0$. Choose $B$ of sufficiently large degree that $B$ and $B+A$ are generated by global sections, for example a multiple of a hyperplane class of degree at least $2q+1$. Compute generators $t_i$ of $B$ and include the sections $s t_i$ in a generating list for $B+A$. Present both occurrences of $A$ by this same difference $(B+A)-B$. Off the zeros of $s$ the first list of projective coordinates contains a scaled copy of the second. Projecting onto that sublist cannot increase the absolute logarithmic height, so $h_A\ge0$ there.

Apply [4, Theorem A] over $\mathbb Q$ with divisor $M$, $r=1$, $\epsilon=1/2$ and constant $-1$. Outside the computed exceptional set and the zeros of $s$, a solution would satisfy $0\le h_A\le h_A/2-1$. Both excluded sets on $C$ are zero-dimensional or empty. Solving these finite systems, projecting back and checking the original integer conditions gives the list. This is a termination argument, not a numerical enumeration.
$\square$

## AI Usage

OpenAI Dot developed the reduction, checked its steps, and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. R. Balasubramanian, M. Langevin, T. N. Shorey and M. Waldschmidt. [On the maximal length of two sequences of integers in arithmetic progressions with the same prime divisors](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/GDL/MhMath1996.pdf). Monatsh. Math. 121 (1996), 295–307, esp. pp. 296–297.

2. S. Geninska. [On arithmetic Fuchsian groups and their characterizations](https://www.numdam.org/article/AFST_2014_6_23_5_1093_0.pdf). Ann. Fac. Sci. Toulouse Math. 23 (2014), 1093–1102, Theorems 1.2 and 2.1.

3. G. A. Margulis. Discrete Subgroups of Semisimple Lie Groups. Springer, Berlin, 1991.

4. OpenAI. [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). December 11, 2026 edition, Theorem A, Effective truncated Vojta inequality.

5. K. Takeuchi. A characterization of arithmetic Fuchsian groups. J. Math. Soc. Japan 27 (1975), 600–612.

6. M. Waldschmidt. [Open Diophantine problems](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ODP-MoscowMathJ.pdf). Mosc. Math. J. 4 (2004), 245–305, esp. p. 256.

