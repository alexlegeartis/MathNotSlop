# An eleven-gon refutes Auroux’s minimum-12 conjecture (1996)

Note 369. First published 22 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that a strictly convex equilateral eleven-gon has an angle pattern that no convex equiangular eleven-gon realizes as a side-length pattern. This refutes Auroux's 1996 conjecture, as reported by Grünbaum in 2006, that twelve is the least number of sides for which angle–side reciprocity fails. An exact rational contraction certificate gives the polygon, and a root-of-unity factorization excludes its reciprocal. We do not determine the true minimum or claim priority.

A side-length equality pattern is a cyclic word whose letters agree exactly where the side lengths agree. Define the angle pattern likewise for interior angles. Patterns are identified under cyclic shifts, reversal and renaming of letters. Reciprocity says that whenever a pair of patterns occurs as (side lengths, angles), it also occurs with its two entries exchanged. Grünbaum proved reciprocity for convex quadrangles [2]. In his manuscript of 3 July 2006 [3, Conjecture 2 and the following paragraph, p. 3], he reports Auroux's 1996 counterexample with twelve sides [1] and the further conjecture that twelve is the least possible number. 

**Theorem 1.** A strictly convex equilateral eleven-gon has the angle pattern
$\mathtt{AABACBCAABB}$, whereas no convex equiangular eleven-gon has this
side-length pattern. Thus twelve is not the least possible number. The true minimum is not determined.

**Proof.** The three angle classes give a root-of-unity obstruction to equiangular closure, but allow a unit-edge chain to close with three distinct turns. We prove the obstruction, find the turns by contraction, and establish strict convexity.
Identify the plane with the complex numbers and choose the counterclockwise orientation, which loses no generality because reversed words are allowed. An equiangular nondegenerate convex polygon has constant exterior turn.
A convex polygon with nonempty interior and positive edges has positive interior angles. If a weakly convex equiangular polygon had a straight vertex, every angle would be $\pi$, so the edges would point in the same direction and closure would fail. Thus the common exterior turn satisfies $0<t<\pi$, also in the weakly convex case. Write $z=e^{it}$. Cyclicity gives $z^{11}=1$, with $|z|=1$ and $z\ne1$.

The three sets of indices are

$$
I_A=\{0,1,3,7,8\},\quad I_B=\{2,5,9,10\},\quad I_C=\{4,6\}.
$$

Write $A(z)=1+z+z^3+z^7+z^8$, $B(z)=z^2+z^5+z^9+z^{10}$, and
$C(z)=z^4+z^6$. Their sum is zero: multiplying it by $z-1$ gives
$z^{11}-1$. Let $L_A,L_B,L_C$ denote the three distinct lengths. Since the successive unit directions are the powers of $z$
times the same nonzero initial direction, closure after division by this
initial direction would imply

$$
(L_A-L_C) A(z)+(L_B-L_C)B(z)=0.
$$

We have $\bar z=z^{10}$. Direct expansion, reducing powers modulo eleven,
gives

$$
 A(z)\overline{B(z)}-\overline{A(z)}B(z)
   =(z-1)(z^2+z^8).
$$

For explicit verification the difference between the two sides, after replacing
$\overline A=1+z^{10}+z^8+z^4+z^3$ and
$\overline B=z^9+z^6+z^2+z$, is
$(z^{11}-1)(-z^9-z^8-z^7+z^5-z^4-2z^2-z)$.
The determinant is nonzero: $z-1\ne0$, and if $z^2+z^8=0$, then
$z^6=-1$, hence
$z^{12}=1$; together with $z^{11}=1$ this gives $z=1$.
Conjugating the closure equation and eliminating a coefficient proves
$L_A=L_B=L_C$, contrary to the pattern.

This also excludes rotated or reversed words: a cyclic reindexing multiplies
each power by a common nonzero power of $z$; reversing replaces $z$ by
$\bar z$ and multiplies by a common power. Both roots satisfy the same
conditions. Renaming letters only changes the names of the three lengths.

## Existence by a local contraction

Assign the exterior turns $x,y,z_0$ to $A,B,C$, respectively.
Impose the total turn $5x+4y+2z_0=2\pi$, so use
$z_0=(2\pi-5x-4y)/2$. Index the edges by $0,\ldots,10$, and let
$t_i$ be the turn prescribed by the letter in position $i$. Start with unit
edge $e_0=1$ and define $e_{i+1}=e_i e^{it_i}$; thus $t_i$ is the
turn at the end of side $i$. If the preceding letters have counts $a,b,c'$ of $A,B,C$, then $ax+by+c'z_0$ is its phase. Substituting for $z_0$ gives coefficients $u=2a-5c'$, $v=2b-4c'$, and sign $\epsilon=(-1)^{c'}$. Hence the sum of the edges is the closure function with the following list $P$ of triples:

$$
F(x,y)=\sum_{(u,v,\epsilon)\in P}\epsilon
 \exp(i(ux+vy)/2),
$$

$$
P=\left(\begin{array}{rrrr}
(0,0,1)&(2,0,1)&(4,0,1)&(4,2,1)\\
(6,2,1)&(1,-2,-1)&(1,0,-1)&(-4,-4,1)\\
(-2,-4,1)&(0,-4,1)&(0,-2,1)
\end{array}\right).
$$

Regard $F$ as the real pair of its real and imaginary parts. Let
$c=(91502145,13217610)/10^8$,
$\rho=10^{-6}$, and $Q=\{w:\|w-c\|_\infty\le\rho\}$.
Use the matrix

$$
B=\frac1{100}\begin{pmatrix}-228&424\\286&-564\end{pmatrix}.
$$

It is invertible (determinant $7328/10^4$) and its sup-operator norm is $17/2$.
The correction map is $T(w)=w-BF(w)$. These parameters are chosen so that
the residual is much smaller than the radius and the linearized correction
is close to zero.

Here are rational enclosures used in the verification. Each sine and cosine
entry is an integer times $10^{-11}$, with absolute error at most $10^{-10}$;
the first two columns are the phase coefficients. For each phase at $c$, the
absolute value is at most 3. Taylor's formula through order 24 bounds both
remainders by $3^{25}/25!<10^{-12}$. To check the table, use

$$
\sin_{24}(s)=\sum_{j=0}^{11}(-1)^j s^{2j+1}/(2j+1)!,\qquad
\cos_{24}(s)=\sum_{j=0}^{12}(-1)^j s^{2j}/(2j)!.
$$

Evaluate at the rational phase $s=(u c_1+v c_2)/2$. The difference from
the listed approximation is at most $10^{-11}$. The extra $10^{-12}$
Taylor error fits within the stated bound. This is finite rational arithmetic,
not numerical approximation used as an existence assumption.

| $u$ | $v$ | $\epsilon$ | $10^{11}$ cos approx. | $10^{11}$ sin approx. |
|---:|---:|---:|---:|---:|
| $0$ | $0$ | $1$ | $100000000000$ | $0$ |
| $2$ | $0$ | $1$ | $60977357482$ | $79257566670$ |
| $4$ | $0$ | $1$ | $-25635237489$ | $96658339521$ |
| $4$ | $2$ | $1$ | $-38150387327$ | $92436724016$ |
| $6$ | $2$ | $1$ | $-96526196226$ | $26128402978$ |
| $1$ | $-2$ | $-1$ | $94754382466$ | $31962587560$ |
| $1$ | $0$ | $-1$ | $89715482912$ | $44171621273$ |
| $-4$ | $-4$ | $1$ | $-49999999793$ | $-86602540498$ |
| $-2$ | $-4$ | $1$ | $38150387658$ | $-92436723879$ |
| $0$ | $-4$ | $1$ | $96526196320$ | $-26128402632$ |
| $0$ | $-2$ | $1$ | $99127744935$ | $-13179157182$ |

The signed table sum is
$(182,161)10^{-11}$; each coordinate has error at most $11\cdot10^{-10}$.
This proves $\|F(c)\|_\infty\le10^{-8}$.
The derivatives at $c$ are the same sum with the sine or cosine multiplied
by $\pm u/2$ or $\pm v/2$. The respective sums of absolute coefficients
are 12 and 10; the entrywise error of the approximated derivative is thus
at most $12\cdot10^{-10}$. Substituting these finite sums in the matrix
$I-BDF(c)$ gives the nominal matrix

$$
10^{-13}\begin{pmatrix}
-156425641386&-118702409704\\
315974400843&236714328556
\end{pmatrix}.
$$

Each of its true entries differs by at most $(17/2)12\cdot10^{-10}$.
These bounds imply

$$
|(I-BDF(c))_{ij}|\le1/25.
$$

Also $\|T(c)-c\|_\infty\le (17/2)10^{-8}<10^{-7}$.

For completeness, the contraction estimate follows from the one-dimensional
mean value theorem. Let $s(w)=(u w_1+v w_2)/2$,
$R=(|u|+|v|)/2$, and $g=\sin$ or $\cos$. For $w,w'\in Q$
both $s(w)$ and $s(w')$ are within $R\rho$ of $s(c)$.
The mean value theorem expresses the secant using a derivative at a point
between the two phases. Since the derivative of either sine or cosine
is 1-Lipschitz,

$$
|g(s(w))-g(s(w'))-g'(s(c))(s(w)-s(w'))|
   \le R^2\rho\|w-w'\|_\infty.
$$

Summing the eleven estimates gives the remainder bound
$\|F(w)-F(w')-DF(c)(w-w')\|_\infty
\le (125/2)\rho\|w-w'\|_\infty$, because the sum of the $R^2$'s is $125/2$.
Consequently

$$
\|T(w)-T(w')\|_\infty
 \le (2/25+(17/2)(125/2)10^{-6})\|w-w'\|_\infty
 \le\tfrac1{10}\|w-w'\|_\infty .
$$

For any $w\in Q$, the triangle inequality gives
$\|T(w)-c\|_\infty\le\rho/10+10^{-7}<\rho$.
The closed box is complete, so Banach's contraction theorem supplies a fixed
point. Invertibility of $B$ then yields $F(w)=0$.

## Strict convexity of the closed chain

The box bounds (using $3.1415<\pi<3.1416$) imply

$$
0.13<y<0.14<0.58<z_0<0.60<0.91<x<0.92<\pi .
$$

The three turns are thus positive, less than $\pi$, and distinct.
The successive directions can be written $e_j=e^{i\theta_j}$, where
$\theta_0=0$, $\theta_{j+1}=\theta_j+\mathrm{turn}_j$.
The turns and directions repeat every eleven steps, with
$\theta_{j+11}=\theta_j+2\pi$. Define the vertices $v_j=\sum_{k<j}e_k$.
Since $F=0$, $v_{j+11}=v_j$ and $v_{j+1}-v_j=e_j$.

Fix a directed edge $e_i$. For its ten following edges the cross products
are $X_k=\operatorname{Im}(\bar e_i e_{i+1+k})$, $0\le k<10$.
These are the sines of an increasing list of angles in $(0,2\pi)$.
The first is positive, the last negative, and after the first negative
term every subsequent term is nonpositive. Closure gives
$\sum_{k=0}^9 X_k=0$. Every nonempty proper prefix has positive sum:
if all its entries are nonnegative then the positive first term suffices;
otherwise the remaining tail is nonpositive with a strictly negative last
term, so the prefix is the negative of a strictly negative tail.
For any $q=2,\ldots,10$ the cross product of $e_i$ with $v_{i+q}-v_i$
is the prefix sum of $q-1$ terms, since the omitted initial term
$\operatorname{Im}(\bar e_i e_i)$ is zero. It is positive.

Hence every vertex other than the two ends of a directed edge lies strictly
on its left. Consecutive vertices differ by a unit edge, and no nonconsecutive
vertices can coincide by the strict inequality. Thus each edge is supported
on its line with no other vertex on that line; the intersection of that line
with the convex hull is precisely the segment joining the two endpoints.
Each such segment is an exposed edge of the hull. The two adjacent exposed
edges meet at each of the eleven distinct vertices with a strictly positive
turn, so all eleven vertices are extreme; the eleven exposed edges form the
entire cyclic boundary of this hull.
This proves strict convexity. The exterior turn at the end of side $i$ is
its prescribed turn, as given by the unit-direction relation (uniqueness in
$(0,\pi)$ follows from strict decrease of cosine there). Interior angles
are $\pi$ minus these turns, so their equality pattern is the prescribed
word. All side lengths are one.
$\square$

## Related work and scope
The closest later work we located is Grünbaum's 2011 article [4]. We verified the bibliographic record but could not inspect its full contents or those of the original 1996 paper. The 1996 result and conjecture are cited through Grünbaum's explicit 2006 report. We therefore do not claim firstness or an established historical open status for the eleven-gon result; it only refutes the proposed minimum, without determining the actual minimum.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/fc406adb0521a0b7af1b35bb4a608807ed830c69/results/geometry/angle-side-reciprocity-eleven-gon/lean) proves the two assertions of the theorem with actual vertices, edge differences, lengths, unit directions, distinct turns and strict supporting-line inequalities. The supporting-line argument identifies the ordinary strictly convex polygon boundary; weakly convex equiangular comparison polygons with nonempty interior reduce to the strict case as explained above. The proof checks the rational Taylor enclosures, scalar secant estimates and contraction fixed point, the determinant and obstruction for all cyclic or reversed alignments. There are no additional mathematical theorem premises. All fourteen modules were independently replayed and the eleven Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the pattern, proof and certificate and led the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI review covered the sources, proof, formal correspondence and replay. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/angle-side-reciprocity-eleven-gon/note.pdf) used cyclotomic irreducibility and derivative-operator estimates. The revised proof retains the same pattern, center, matrix and box, uses an explicit root-of-unity factorization and scalar secants with wider rational enclosures, supplies the supporting-line details, and records the verification and prior-access limitation. The theorem is unchanged.

## References

[1] Dennis Auroux. [Nonsymmetric rigid polygons and the angle-side reciprocity conjecture](https://geombina.uccs.edu/past-issues/volume-vi). *Geombinatorics*, 6(1):6–14, 1996. (Official volume contents; the mathematical antecedent is verified through [3].)

[2] Branko Grünbaum. [The angle-side reciprocity of quadrangles](https://faculty.washington.edu/moishe/branko/BG203.Angle-side%20reciprocity.pdf). *Geombinatorics*, 4(4):115–118, 1995.

[3] Branko Grünbaum. [My favorite conjectures](https://faculty.washington.edu/moishe/branko/20%20years%20DCG/My%20favorite%20conjectures.pdf#page=3). Author manuscript, 2006.

[4] Branko Grünbaum. [Side-angle reciprocity — a survey](https://zbmath.org/1281.51017). *Geombinatorics*, 21(2):55–62, 2011.
