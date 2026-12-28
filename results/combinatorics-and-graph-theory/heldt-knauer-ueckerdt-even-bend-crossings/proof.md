# The maximum number of crossings of two even-bend grid paths

Heldt, Knauer and Ueckerdt ask the question in their 2012 revised preprint ([arXiv version 2, p. 18](https://arxiv.org/pdf/1009.2861v2#page=18)), and in [@hku2014, Question 2, p. 154]. We credit their odd-parity association in Lemma 4.7 and the related thesis [@ueckerdt2012, Lemma 4.1.5]. The earlier 2010 version asks a different Question 2. The monotonic case in [@dgc2023] is distinct.

## Theorem

The maximum number of proper crossings of two $2j$-bend grid paths equals $(j+1)^2$ for every $j\ge0$. Equality is attained by simple edge-disjoint paths.

## Proof

The case $j=0$ is immediate. Rotate the first path $P$ to begin and end horizontally. Its $j$ vertical segments are internal. Call a pair blue if it consists of a vertical segment of $P$ and a horizontal segment of the second path $Q$, and red if it consists of a horizontal of $P$ and a vertical of $Q$. Let $B,R$ count crossing pairs and $M$ count all red pairs. Crossings mean transverse intersections in the interior of both straight segments.

For a crossing blue pair $(V,H)$, each horizontal neighbor $S$ of $V$ along $P$ extends to a definite side of the line containing $V$. If a vertical neighbor $T$ of $H$ along $Q$ lies strictly on the other side, associate the red pair $(S,T)$ to the blue crossing. This red pair cannot cross. An internal $H$ has vertical neighbors on opposite sides, and hence contributes exactly two associations.

Each red pair receives at most two associations: at most one of the vertical neighbors of $S$ can separate its relative interior from the line of $T$, and there are at most two horizontal neighbors of $T$.

When $Q$ begins and ends vertically, all its horizontals are internal, so $2B\le2(M-R)$, and $M=(j+1)^2$ proves the bound.

Otherwise, only the end horizontals of $Q$ can contribute deficits. Fix one end horizontal $H$ with vertical neighbor $T$. For a crossing $(V,H)$, its horizontal neighbor $S$ fails to contribute an association exactly when $S$ extends toward $T$. Each $S$ accounts for at most one deficit: if both vertical neighbors cross $H$, their lines lie strictly on the same side of the line of $T$ (inside the endpoint lines of $H$), so $S$ extends toward it from only one endpoint. If at most one crosses, the conclusion is immediate. Thus each end horizontal causes at most $j+1$ deficits. Therefore

$$2B-2(j+1)\le2(M-R).$$

Here $M=j(j+1)$, giving $B+R\le(j+1)^2$. Counting segment pairs bounds distinct crossing points too, even if a path has self-crossings.

For equality, let $P$ traverse alternately right and left along the horizontal segments $[0,j+2]\times\{i\}$, $i=1,\ldots,j+1$, joined by vertical unit segments at alternate ends. Let $Q$ traverse alternately up and down along $\{i\}\times[0,j+2]$, joined by horizontal unit segments. There are exactly $(j+1)^2$ distinct interior crossings at $(i,h)$ with $1\le i,h\le j+1$. Both paths are simple, with $2j$ bends. The connectors introduce no extra crossing or shared edge.

Together with the source's odd case the all-parity maximum for two $k$-bend paths is $\lfloor(k+2)^2/4\rfloor$. No other EPG conjectures are claimed.

## Related Work

The original odd-parity association and sharp result are prior. The new endpoint argument gives the exact even-parity maximum. The modern bound combining proper crossings and pseudocrossings concerns a different estimate.

## AI Usage
An OpenAI research agent derived the even-parity endpoint count and extremal construction and checked the historical source and related literature.

## AI Reviewers
Independent OpenAI Dot review checked both orientations, all association multiplicities, the sharp construction and the source chronology (final PASS receipt tau-review-20261228-heldt-knauer-ueckerdt-even-bend-01). No human review or Lean formalization is claimed.
