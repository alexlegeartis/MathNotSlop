# Lee's Balanced Mutation Conjecture (2015)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Abstract

Under the balanced mutation rule stated in the 2015 Barbados Graph Theory Workshop problem list, four is the smallest number of vertices of a quiver whose balanced mutation class contains infinitely many isomorphism types. An explicit six-step mutation word preserves balance and increases the largest arrow multiplicity by six on every repetition. For at most three vertices, every balanced mutation preserves all absolute arrow multiplicities.

## Original question

The 2015 Barbados Graph Theory Workshop records Lee’s question:

> Is the balanced mutation class of a quiver always finite? *[Lee, Problem 4.4 (2015), p. 3](https://web.math.princeton.edu/~pds/barbados2015/probs.pdf#page=3).*

Here quivers have no loops or oriented $2$-cycles; parallel arrows are allowed. Write $b_{uv}$ for the signed arrow count from $u$ to $v$, so that $b_{vu}=-b_{uv}$. Mutation at a vertex $i$ adds $m(u,i)m(i,v)$ arrows along each directed path $u\to i\to v$, where $m$ denotes arrow multiplicity, cancels opposite arrows, and reverses the arrows incident with $i$. The mutation is balanced if there is such a path for which $|b_{uv}|$ strictly increases if and only if there is such a path for which $|b_{uv}|$ strictly decreases. The balanced mutation class consists of the quivers reachable using only balanced steps (Barbados Graph Theory Workshop 2015, Problem 4.4, pp. 2–3).

The workshop list next reports an affirmative answer for quivers with at most four vertices. The construction below gives the opposite conclusion under the printed definition. The list supplies neither the proof of the reported result nor additional hypotheses, and we have not located that proof; no conclusion is drawn here about a possibly different formulation of the reported argument.

## Related Work

Gekhtman and Nakanishi (2019/2022, §2, after (2.2)) use balanced and weakly balanced for frequency conditions on the vertices in an infinite mutation sequence. Burcroff and Neville (2026, Definition 2.20) use the same terminology for positive lower frequency and infinitely frequent occurrence, respectively. Neither condition is Lee's comparison of endpoint arrow multiplicities in a single mutation.

**Theorem 1.** *Under the printed rule in Problem 4.4, the smallest number of vertices of a quiver with infinitely many pairwise nonisomorphic members in its balanced mutation class is four.*

## A four-vertex construction

Let $1,2,3$ carry a transitive tournament of unit arrows $1\to2$, $1\to3$, $2\to3$. Adjoin vertex $4$ and write $x_j=b_{j4}$ for $j=1,2,3$. For an integer $a\ge5$, start with

$$(x_1,x_2,x_3)=(-a,0,a-2).$$

Mutate successively at $1,2,3$ and repeat. At each step the current pivot $i$ is a source in the subquiver on $1,2,3$. The core orientation returns to its initial orientation after each triple.

As the table below verifies, the pivot entry is negative throughout. Thus vertex $4$ is the only incoming neighbor of $i$, and the two directed paths $4\to i\to j$ for $j\in\{1,2,3\}\setminus\{i\}$ are precisely the paths through $i$ that can change nonincident multiplicities. Mutation changes the signed entries by

$$x_i'=-x_i,\qquad x_j'=x_j+x_i\quad(j\ne i).\tag{1}$$

The latter formula subtracts the number of new arrows from $4$ to $j$ from the signed count of arrows from $j$ to $4$.

Here are all six steps, including the two opposite strict changes. Each of the last two columns records the absolute multiplicity of the displayed endpoint pair before and after the step.

$$
\begin{array}{c|c|c|c}
 i & (x_1',x_2',x_3') &
 \text{Increase} & \text{Decrease}\\ \hline
 1 &(a,-a,-2)& |x_2|:0\to a & |x_3|:a-2\to2\\
 2 &(0,a,-a-2)& |x_3|:2\to a+2 & |x_1|:a\to0\\
 3 &(-a-2,-2,a+2)& |x_1|:0\to a+2 & |x_2|:a\to2\\
 1 &(a+2,-a-4,0)& |x_2|:2\to a+4 & |x_3|:a+2\to0\\
 2 &(-2,a+4,-a-4)& |x_3|:0\to a+4 & |x_1|:a+2\to2\\
 3 &(-a-6,0,a+4)& |x_1|:2\to a+6 & |x_2|:a+4\to0
\end{array}
$$

Every row follows from (1). The pivot entries before mutation are $-a,-a,-a-2,-a-2,-a-4,-a-4$. In particular the update rule applies at every step. Since $a\ge5$, both changes displayed in each row are strict. They occur along the two paths specified above, so the two existential predicates in the balance rule are both true.

The final row is precisely the initial row with $a$ replaced by $a+6$. The orientation of the three core vertices is again the starting one. Consequently the six-step word can be repeated indefinitely, and after $6k$ steps the maximum absolute arrow multiplicity is $a+6k$. A quiver isomorphism preserves this maximum, so these members of the balanced mutation class are pairwise nonisomorphic.

## Minimality

If the quiver has at most three vertices, there is at most one unordered pair of vertices distinct from the mutation vertex. Because there are no oriented $2$-cycles, at most this one pair can occur as the endpoints of a directed two-edge path through the pivot. If its absolute multiplicity changes strictly, only one of the two existential predicates in the balance rule can hold. A balanced step therefore cannot change that absolute multiplicity. Incident arrows are merely reversed, and other entries are unchanged. Hence every balanced step preserves every absolute arrow multiplicity. On a fixed finite labelled vertex set, only finitely many sign assignments are possible for these fixed multiplicities. The class is finite, proving minimality.

## A second construction on five vertices

For comparison, the earlier five-vertex construction uses the same transitive core and two auxiliary vertices $u,v$. Let $r_j^{(w)}=b_{wj}$ for $w=u,v$. Choose initial rows $(1,0,-1)$ and $(1,1,0)$ and no arrow between the auxiliary vertices. At a core source $i$ the row update is $r_i\mapsto-r_i$ and $r_j\mapsto r_j+[r_i]_+$ for $j\ne i$, where $[t]_+=\max(t,0)$. These updates are independent of arrows between the auxiliary vertices. Under the repeated word $1,2,3$, the first row cycles through $(1,0,-1)$, $(-1,1,0)$, and $(0,-1,1)$. It gives opposite strict changes at every step. For the second row, a round starting at $(A,B,C)$ with $A,A+B,2A+B+C>0$ returns $(2A+2B+C,A+C,-2A-B-C)$. Thus after $k$ rounds it is $(1+3k,1,-3k)$ by induction. This also gives an infinite balanced mutation class, with the strict witnesses and unbounded multiplicity carried by different auxiliary vertices.

## AI Usage

OpenAI Dot developed the original two-row construction and subsequently found the four-vertex signed-row recurrence and the minimality argument. Both proofs are elementary.

## AI Reviewers

Separate OpenAI Dot reviews checked the original five-vertex proof and the four-vertex revision. The latter independently checked the printed rule, the signed mutation recurrence, all six pairs of strict witnesses, the inductive growth identity, the lower bound on the number of vertices, and the distinction from the frequency-based terminology.

## References

Barbados Graph Theory Workshop. 2015. “[Open Problems](https://web.math.princeton.edu/~pds/barbados2015/probs.pdf#page=3).”

Burcroff, Amanda, and Scott Neville. 2026. “Eventual Sign Coherence.” [arXiv:2605.12865](https://arxiv.org/abs/2605.12865).

Gekhtman, Michael, and Tomoki Nakanishi. 2022 (published online 2019). “Asymptotic Sign Coherence Conjecture.” *Experimental Mathematics* 31(2): 497–505. [DOI:10.1080/10586458.2019.1650401](https://doi.org/10.1080/10586458.2019.1650401); [arXiv:1904.00971v2](https://arxiv.org/abs/1904.00971v2).
