# An open mean on an infinite dendrite (2003)

Note 728. First published 23 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that a compact dendrite containing a Cantor set of endpoints admits an open mean, answering the question of Illanes and Simón recorded by Charatonik (2003). On a completed ternary tree, the mean averages the two addresses modulo three and keeps the lower height. It is nonexpansive for the natural tree metric and descends to an open retraction from the second symmetric product onto the singleton copy. The proof uses an explicit prefix metric and a local lifting argument.

A mean on a space $X$ is a continuous map $m:X\times X\to X$ with $m(x,y)=m(y,x)$ and $m(x,x)=x$; it is an open mean if $m$ is open. Illanes and Simón [3] studied means with additional mapping properties. Charatonik [1, §3.D, pp. 68–69] records their question about a dendrite other than a finite tree admitting an open mean, as Question 3.48 on [p. 69](https://topology.nipissingu.ca/tp/reprints/v27/tp27107.pdf#page=20). Earlier examples include simple $n$-ods and the Cantor fan (the latter is not a dendrite), and every dendrite admits a monotone mean. A dendrite is a nonempty compact, connected, locally connected metric space containing no simple closed curve.

The [Topology by Example transcription](https://topologybyexample.com/problems/tbe-op-4213.html) of Illanes [2, Problem 16, p. 282] records a second-symmetric-product formulation: a continuous open map $F_2(D)\to D$ fixing singletons on a dendrite other than a finite tree.

**Theorem 1.** The compact ternary tree with branch levels $h_n=1-2^{-n}$, $n\ge0$, completed by its infinite branches at height $1$, is a dendrite containing a Cantor set of endpoints. It admits an open mean, nonexpansive for the maximum product metric, and its second symmetric product $F_2(D)$ admits an open retraction onto the singleton copy of $D$.

**Proof.** *The metric tree.* Let $G=\{0,1,2\}^{\mathbb N}$ have the product topology and coordinatewise addition modulo $3$, with digits indexed from $0$. Points are pairs $(a,s)\in G\times[0,1]$, modulo the relation that heights agree and digits agree wherever $h_i<s$. In particular all words at height zero represent a single root, and height-one words are never identified.

For addresses $a,b$, let

$$
 L(a,b)=\inf(\{1\}\cup\{h_i:a_i\ne b_i\}).
$$

Then $r\le L(a,b)$, for $r\le1$, is equivalent to agreement of all digits with $h_i<r$. Thus $L(a,b)\ge0$, $L(a,a)=1$ and

$$
 L(a,c)\ge\min(L(a,b),L(b,c)).
$$

For $x=(a,s)$, $y=(b,t)$, put $M(x,y)=\min(s,t,L(a,b))$ and $d(x,y)=s+t-2M(x,y)$. The common-prefix inequality implies

$$
 M(x,z)\ge\min(M(x,y),M(y,z)).
$$

If, for instance, $M(x,y)\le M(y,z)$, then

$$
 d(x,z)\le s+u-2M(x,y)\le d(x,y)+d(y,z),
$$

where $u$ is the height of $z$, since $M(y,z)\le t$. The other ordering is symmetric. The distance is nonnegative, symmetric, and zero exactly on the specified equivalence relation: equality forces both heights to equal their meet, and hence agreement of the active digits. The triangle inequality ensures that it gives a metric on the quotient $D$. Write $q(a,s)$ for the corresponding point. Height is well-defined and $1$-Lipschitz. Radial paths $s\mapsto q(a,s)$ are isometries; agreement on the first $N$ digits bounds the distance of equal-height points by $2(1-h_N)$. These two estimates show that $q$ is continuous on the compact product: choose $N$ so the second estimate is smaller than a prescribed tolerance, then require agreement of the first $N$ digits and sufficiently small height change. Hence $D$ is compact, and its metric topology is the quotient topology since a continuous surjection from a compact space to a Hausdorff space is a quotient map.

For two points $x=q(a,s),y=q(b,t)$, let $p=M(x,y)$. The two radial intervals $q(a,[p,s])$ and $q(b,[p,t])$ meet at their common ancestor $q(a,p)=q(b,p)$. They give a preconnected set containing both points. If $y$ lies in a ball about $x$, every point of these intervals also lies in the same ball: the distance from $x$ along the first interval is at most $s-p$; for a point of height $v$ on the second interval, the triangle inequality through the common ancestor bounds it by $s-p+v-p\le s+t-2p$. Consequently all balls are preconnected (take the union of such intervals through their center), and $D$ is connected and locally connected.

To see there is no simple closed curve, for $z\in D$ write $A_z=\{x:M(z,x)=h(z),\ h(x)>h(z)\}$ and $B_z=\{x:M(z,x)<h(z)\}$, where $h(x)$ denotes height. These disjoint sets cover $D\setminus\{z\}$. The second is open because $M(z,x)=(h(z)+h(x)-d(z,x))/2$. The first is also open. If $x\in A_z$ and $y\notin A_z$, either $y=z$, or the common-ancestor inequality for $z,x,y$ implies $M(x,y)\le M(z,y)<h(z)$. In either case $d(x,y)\ge h(x)-h(z)>0$. Any preconnected set meeting both $A_z,B_z$ must therefore contain $z$.

Every pair $x\ne y$ is separated in this manner: at least one endpoint has height greater than $M(x,y)$. Suppose this is $x=q(a,s)$. Choose $v$ strictly between $M(x,y)$ and $s$ and put $z=q(a,v)$. Then $x\in A_z$ and $y\in B_z$, since $M(z,y)\ge v$ would force $M(x,y)\ge v$. The same holds with the pair interchanged. A simple closed curve through $x,y$ would contain $z$, but after deleting $z$ it would remain connected and still meet both sides. This contradiction proves that $D$ is a dendrite.

Every point $p=q(a,1)$ of height $1$ is an endpoint, meaning that it cannot be an interior point of an embedded arc. If it were such an interior point $e(t)$ on an embedded interval $e:[0,1]\to D$, both $M(p,e(0))$ and $M(p,e(1))$ would be strictly below $1$, as both other points differ from $p$. Choose $v<1$ larger than both values and $z=q(a,v)$. Then each connected half of the arc, from $e(0)$ to $p$ and from $p$ to $e(1)$, must contain $z$. Injectivity implies that their intersection is only $p$, whereas $z\ne p$. This proves the assertion. The map $a\mapsto q(a,1)$ is a continuous injection from compact $G$ into the metric space $D$, so its image is a copy of the ternary Cantor space. Restricting to the closed binary subproduct of words with digits $0,1$, this gives an embedded copy of the ordinary middle-thirds Cantor set via its usual homeomorphism with $\{0,1\}^{\mathbb N}$. In particular there are infinitely many endpoints. Thus $D$ is not a finite tree: indeed, every endpoint in a finite union of embedded arcs must be one of the finitely many endpoints of those arcs.

*The mean.*

Write $c=(a+b)/2$ for the coordinatewise ternary average; division by $2$ is multiplication by $2$ modulo $3$. Define

$$
 m(q(a,s),q(b,t))=q(c,\min(s,t)).
$$

At the smaller height only digits that both input points determine are needed. Hence the mean is well-defined; symmetry and the diagonal identity follow from the corresponding identities of the ternary average.

There is also a useful direct metric estimate. For four representatives $x,x',y,y'$, set $p=M(x,x')$, $r=M(y,y')$. Their averaged words agree on every digit active below $\min(p,r)$, and both output heights are at least $\min(p,r)$. Thus the output common-ancestor height is at least $\min(p,r)$. If $p\le r$, the two output heights are bounded by those of $x,x'$, so

$$
 d(m(x,y),m(x',y'))\le d(x,x').
$$

If $r\le p$, use $y,y'$ instead. In particular $m$ is $1$-Lipschitz for the maximum metric and is continuous.

For openness, fix inputs $q(a,s),q(b,t)$, with $s\le t$, and tolerance $\varepsilon>0$. Choose $N$ with two properties: all digits $i<N$ are active at $s$, and replacing the remaining digits changes the point at height $s$ by less than $\varepsilon/2$. When $s<1$ take the least $N$ with $s\le h_N$; then the change at height $s$ is zero, including the root and every branching height. When $s=1$, take $N$ so $2(1-h_N)<\varepsilon/2$. A mismatch in digit $i$ of points of heights $s,v$ forces their distance to be at least $s-h_i$: their common ancestor is at or below $h_i$, and it is also at or below $v$. Therefore one can choose $0<\delta\le\varepsilon/2$ small enough that every point $q(d,v)$ within $\delta$ of $q(c,s)$ has $d_i=c_i$ for $i<N$, and has height difference $|v-s|<\delta$. If $N=0$ the digit requirement is vacuous.

Keep $b$ fixed. Choose $a'_i=a_i$ for $i<N$ and for the other digits solve $(a'_i+b_i)/2=d_i$, which is possible because ternary averaging is bijective in either argument. Set the new input heights to $v,\max(t,v)$. The new mean is precisely $q(d,v)$. The first input moves less than $\varepsilon$, by the prefix estimate at $s$ and the radial height change. The second moves by at most $|v-s|<\varepsilon/2$. Thus the image of every product ball about the original inputs contains a ball about their mean. The case $t<s$ follows by symmetry. This proves openness, without needing separate tube and branch-vertex arguments.

*The second symmetric product.*

Let $F_2(D)$ be the subspace of the Vietoris space of nonempty compact subsets consisting of sets with one or two points. The pair map $\pi:D^2\to F_2(D)$, $\pi(x,y)=\{x,y\}$, is continuous and surjective and hence quotient by compactness and Hausdorffness. Symmetry gives a well-defined $r(\{x,y\})=m(x,y)$, continuous by the quotient property. For open $U\subseteq F_2(D)$, the set $r(U)=m(\pi^{-1}U)$ is open. Since $r(\{x\})=x$, the singleton embedding turns $r$ into the asserted open retraction.

$\square$

## Related work and scope
The Topology by Example Lean theorem [op4213](https://github.com/DRMacIver/topology-by-example/blob/3457646d04809e436794568944c871f5b9a7f7f1/lean/TopologyByExample/OpenProblems/Resolved/OpenMean.lean#L304), written by Claude Opus 5.6 under the direction of Deklan Webster [4], appeared on 25 December 2026, after our original text but before the present formalization.

Their mean is the same: $-(a+b)=(a+b)/2$ modulo three. Their proof of openness also solves the lower address while adjusting the higher height to the maximum of its old height and the target height. Our revised proof uses explicit metric balls and includes the nonexpansive estimate. We do not claim first formalization or a classification of all dendrites.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c05ccf3cc8c4bb16ba5b0d7f0a20e5f6785af5d0/results/analysis/illanes-simon-open-mean-infinite-dendrite/lean) verifies the actual metric quotient, compactness, connectedness and local connectedness, absence of an embedded circle, the Cantor subset of arc endpoints and the obstruction to every finite arc cover. It verifies the mean, nonexpansive bound, openness at every pair, and the continuous open map on the literal Vietoris space of nonempty compact sets of cardinality at most two, fixing singletons. No additional mathematical premises are used. All twelve modules were independently replayed and the six Main axiom reports contain only standard Lean axioms. The earlier Topology by Example code is not imported or reused.

## AI Usage
OpenAI Dot developed the ternary mean construction, refined the metric proof and formalized it. Alexey Kravatskiy directed and curated the work.
## AI Reviewers
Independent AI reviewers checked the argument, source scope, prior formalization and formal correspondence, and replayed the Lean modules. This is AI verification, not human peer review.
## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/448efad50e5b93decdeeeacccb9c644acba23f5d/results/analysis/illanes-simon-open-mean-infinite-dendrite/note.pdf) used a condensed real-tree description and a cylinder proof of openness. We give an explicit metric and cut proof of the dendrite and endpoint properties, replace the cylinder proof by ball lifting, add the nonexpansive estimate and formal verification. The answer is unchanged.

## References

[1] Janusz J. Charatonik. [Selected problems in continuum theory](https://topology.nipissingu.ca/tp/reprints/v27/tp27107.pdf). *Topology Proceedings* 27(1):51–78, 2003.

[2] Alejandro Illanes. Hyperspaces of continua. In Elliott Pearl, editor, *Open Problems in Topology II*. Elsevier, 2007. [doi:10.1016/B978-044452208-5/50032-6](https://doi.org/10.1016/B978-044452208-5/50032-6)

[3] Alejandro Illanes and Likin C. Simón. [Means with special properties](https://www.math.uh.edu/~hjm/Vol29-2.html). *Houston Journal of Mathematics* 29(2):313–324, 2003.

[4] Deklan Webster. [A dendrite with infinitely many end points and an open mean](https://github.com/DRMacIver/topology-by-example/blob/3457646d04809e436794568944c871f5b9a7f7f1/lean/TopologyByExample/OpenProblems/Resolved/OpenMean.lean#L304). Topology by Example, Lean formalization written by Claude Opus 5.6 under Webster's direction, 2026.
