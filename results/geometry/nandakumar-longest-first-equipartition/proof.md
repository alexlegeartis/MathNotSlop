# The greedy question

In his question on convex equipartitions with extreme perimeter, Nandakumar considers subdivisions into a given number of equal-area convex pieces; their individual perimeters need not be equal (Nandakumar 2015). Conjecture 2 proposes first cutting off one piece of target area with the longest possible cut and then repeating on the remainder. The conjecture presents this as a possible consequence of Conjecture 1, which concerns whether maximizing cuts meet in the interior. We show that the proposed rule fails even against a competitor whose cuts meet only at a boundary vertex. We do not decide Conjecture 1 in general.



**Lemma 1**. *For a convex polygon $P$ and $0<A<\operatorname{area}(P)$, every longest chord cutting off area $A$ has an endpoint at a vertex of $P$.*





*Proof.* A longest chord exists by compactness, since a line cutting off a fixed positive fraction of area can vary continuously with its normal direction. Suppose a longest chord has endpoints in the interiors of two sides. Keep the two sides and the boundary arc specifying the cap fixed locally.

If their carrier lines meet at $O$, take $O$ as origin and write the endpoints as $su,tv$ for fixed unit vectors $u,v$ along the lines. In the shoelace formula the endpoint terms on the two carriers vanish. The only variable contribution to doubled cap area is $\det(tv,su)$, so $st=k$ is fixed. Neither endpoint can equal $O$, since the other carrier is a support line. The squared length $s^2+k^2/s^2-2k\,u\cdot v$ is strictly convex in $s$ on the resulting open local interval, so it has no maximum there.

For parallel carriers choose coordinates with endpoints $(s,0),(t,h)$, $h\neq0$. The variable contribution to doubled area is $-h(s+t)$; hence $s+t$ is fixed. Squared length $(s-t)^2+h^2$ is again strictly convex along this variation. ◻



# A quadrilateral with three pieces

Take the convex quadrilateral in counterclockwise order $$A=(-2,3),\quad B=(0,0),\quad C=(2,0),\quad D=(0,5).$$ Its area is $10$. To apply the lemma, fix each vertex in turn and move the other endpoint counterclockwise along the boundary. The cap area increases strictly between the two incident edges, and on each traversed edge it is affine in the endpoint. Thus for each starting vertex there is one candidate for cap area $10/3$ and one for $20/3$; these exhaust the vertex-pinned chords with one side of area $10/3$. The table gives their endpoints and squared lengths. $$\begin{array}{c|c|c|c|c}
\text{start}&\text{endpoint for }10/3& \ell^2&
              \text{endpoint for }20/3 &\ell^2\\ \hline
A&(40/21,5/21)&10088/441 &(20/21,55/21)&3908/441\\
B&(2/3,10/3)&104/9 &(-2/3,13/3)&173/9\\
C&(-20/21,85/21)&11069/441 &(-40/21,65/21)&10949/441\\
D&(-2/3,1)&148/9 &(2/3,0)&229/9
\end{array}$$ For example, the two chords from $C$ end along $DA$, and the enclosing triangle $CDA$ has area $7$. Taking $10/21$ and $20/21$ of the way from $D$ to $A$ gives the two endpoints. The other entries use the same shoelace area interpolation, either before or after passing another vertex. An exact replay is supplied in `verify.js`.

The unique longest first cut is $DE$, where $E=(2/3,0)$. It removes triangle $ECD$. On the remaining quadrilateral $ABED$, vertex-pinned bisectors have these exact data: $$\begin{array}{c|c|c}
\text{start}&\text{endpoint}&\ell^2\\ \hline
A&(20/51,35/17)&17188/2601\\
B&(-2/3,13/3)&173/9\\
E&(-20/17,65/17)&46861/2601\\
D&(-2/3,1)&148/9
\end{array}$$ Thus the greedy total cut length is $$\frac{\sqrt{229}+\sqrt{173}}{3}
  <\frac{142}{15}<\frac{19}{2}.$$ Instead cut along both listed chords from $C$ to $DA$. Remove the triangle bounded by the first of these chords on the $D$ side, then remove the triangle between the two chords. Both removals cut a current convex body by a straight segment. Each triangle has area $10/3$, as does the remainder. Both squared lengths exceed $(49/10)^2$, so the competing total cut length exceeds $49/5$. The sum of piece perimeters is the outside perimeter plus twice the total cut length, proving the strict improvement.

The separate Conjecture 1a, a local improvement for an interior three-fan, was proved in Lean by Uyar (Uyar 2026). Our calculation is a counterexample to the greedy conclusion of Conjecture 2, not a determination of the true global maximum or a claim about the material conditional with unrestricted Conjecture 1 as antecedent.

# AI Usage

OpenAI Dot developed the vertex-endpoint argument for fixed-area chords, found the quadrilateral witness, and prepared the exact rational area and length certificate. The proof contains the complete candidate tables; the companion script replays their arithmetic.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, endpoint reduction, exact chord calculations, and strict three-piece comparison.





Nandakumar, R. 2015. “Convex Equipartitions with Extreme Perimeter.” Open Problem Garden, Conjecture 2. <https://www.openproblemgarden.org/op/convex_equipartitions_with_extreme_perimeter>.





Uyar, Ali. 2026. “Nandakumar’s Conjecture 1a on Three-Piece Convex Equipartitions, Proved in Lean 4.” <https://aliuyar.dev/math/nandakumar-convex-equipartition-n3-lean4/>.




