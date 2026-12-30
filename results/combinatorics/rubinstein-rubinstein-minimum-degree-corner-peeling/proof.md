# Corner-peelable classes without minimum-degree corner peelings (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A finite, convex-realizable ample concept class of VC dimension three admits a corner peeling but no corner peeling that removes a vertex of minimum degree at each step. The class consists of two disjoint three-dimensional cubes and a connecting vertex. Its unique vertex of minimum degree is not a corner, yet peeling the two cubes in decreasing order of subset cardinality succeeds. This refutes the conditional question explicitly formulated by Rubinstein and Rubinstein in 2012 for classes admitting a corner peeling, without deciding its restriction to maximum classes.

## Original question

After Example 13, Benjamin I. P. Rubinstein and J. Hyam Rubinstein, [*A Geometric Approach to Sample Compression*](https://www.jmlr.org/papers/volume13/rubinstein12a/rubinstein12a.pdf), *Journal of Machine Learning Research* 13 (2012), 1221–1261, ask on [p. 1238](https://www.jmlr.org/papers/volume13/rubinstein12a/rubinstein12a.pdf#page=18):

> An interesting question is if a class has a corner-peeling scheme, does it always have a min-peeling scheme which is also a corner-peeling scheme?

They explicitly identify this with Question 50 of the paper ([p. 1258](https://www.jmlr.org/papers/volume13/rubinstein12a/rubinstein12a.pdf#page=38)). Earlier formulations occur as Question 46 of their [2008 conference paper](https://colt2008.cs.helsinki.fi/papers/88-Rubinstein.pdf#page=12) and Question 47, p. 34, of [arXiv:0911.3633v1](https://arxiv.org/pdf/0911.3633v1#page=35). Their research program concerns maximum classes, but the explicit conditional above applies to a class admitting a corner peeling; Definition 13 (p. 1231) applies to arbitrary concept classes, and Example 13 itself includes nonmaximum classes. We answer this general-class formulation, not its restriction to Sauer-maximum classes.

Represent concepts as subsets of a finite ground set. Two concepts are coordinate neighbors if they differ on exactly one coordinate. The degree of a concept is its number of neighbors in the remaining class. A cube is a subfamily obtained by varying a set of coordinates independently and fixing all others. A corner lies in a unique cube of greatest dimension among all cubes containing it, and all its coordinate neighbors lie in that cube. A corner peeling successively removes corners until the class is empty. A min-peeling removes at each step a concept having minimum degree in the remaining class. These are the definitions of Rubinstein and Rubinstein; in particular, the minimum is over all remaining concepts, not just the corners.

## Counterexample

**Theorem.** There is a convex-realizable, shattering-extremal concept class of VC dimension three, with 17 concepts on eight coordinates, which admits a corner peeling but no peeling that is simultaneously a corner peeling and a min-peeling.

**Proof.** Let $P,Q$ be disjoint triples and let $a,b$ be two further coordinates. Define

$$
\mathcal C=\{\varnothing\}
  \cup\bigl\{\{a\}\cup U:U\subseteq P\bigr\}
  \cup\bigl\{\{b\}\cup V:V\subseteq Q\bigr\}.
$$

The two marked subfamilies are disjoint three-dimensional cubes, with eight concepts each.

The empty concept has exactly two neighbors, $\{a\}$ and $\{b\}$. It belongs to two distinct one-dimensional maximal cubes and to no larger cube: the only two candidate varying coordinates are $a,b$, but $\{a,b\}\notin\mathcal C$. Therefore $\varnothing$ is not a corner. Every concept in either marked cube has at least three neighbors inside that cube. The empty concept is consequently the unique minimum-degree concept of $\mathcal C$. A simultaneous corner and min-peeling cannot make its first deletion.

A corner peeling nevertheless exists. First delete the concepts $\{a\}\cup U$ with $U\ne\varnothing$ in order of decreasing $|U|$, breaking ties arbitrarily. At the deletion of $\{a\}\cup U$, every proper subset of $U$ is still present in the $a$-cube and no strict superset is present. The only remaining neighbors are obtained by deleting one coordinate of $U$: deleting $a$ would give a nonempty unmarked subset of $P$, which is absent, and no concept of the other cube is adjacent. All the remaining neighbors lie in the $|U|$-dimensional cube

$$
\bigl\{\{a\}\cup W:W\subseteq U\bigr\}.
$$

Any cube containing the concept must vary only coordinates of $U$, since each varying coordinate gives a neighbor. Hence the displayed cube is the unique maximal cube containing the concept, and the deletion is a corner deletion. Once the nonempty $U$ have been removed, $\{a\}$ has just the neighbor $\varnothing$ and can also be deleted as a corner. Apply the same procedure to the $b$-cube, then delete the remaining isolated $\varnothing$.

We verify that the example is ample, or shattering-extremal: it has exactly as many shattered coordinate subsets as concepts. A coordinate set $S$ is shattered if every subset of $S$ occurs as $C\cap S$ for some $C\in\mathcal C$. All subsets of $P$ and of $Q$ are shattered, as are $\{a\}$ and $\{b\}$. No other coordinate subset is shattered. A pair with one coordinate from each of $P,Q$ cannot realize their simultaneous presence. The same holds for the pairs $\{a,b\}$, $\{a,q\}$ with $q\in Q$, and $\{b,p\}$ with $p\in P$. The pair $\{a,p\}$ cannot have $p$ present and $a$ absent, and analogously for $\{b,q\}$. Every other coordinate subset contains one of these excluded pairs. Thus there are

$$
 (2^3+2^3-1)+2=17
$$

shattered sets, and the largest have size three. The class has VC dimension three but is not maximum: a maximum class of this dimension on eight coordinates has $\sum_{j=0}^3\binom{8}{j}=93$ concepts.

Finally, consider the open convex region of $\mathbb R^8$

$$
 K=\{x:x_a+x_b<0,\quad x_p<x_a\ (p\in P),\quad
 x_q<x_b\ (q\in Q)\}.
$$

Record the positive coordinates of each point of $K$ off the coordinate hyperplanes. At most one of $a,b$ is positive, and a positive coordinate of $P$ or $Q$ forces its corresponding marker positive. All sign patterns are thus in $\mathcal C$. Conversely, the empty pattern is attained with $x_a=x_b=-1$ and the other coordinates $-2$. For the pattern $\{a\}\cup U$, take $x_a=1$, $x_b=-2$, $x_p=1/2$ for $p\in U$, $x_p=-1$ for $p\in P\setminus U$, and $x_q=-3$ for all $q\in Q$. The $b$-marked patterns follow by symmetry. Hence the sign patterns realized within $K$ are exactly $\mathcal C$. $\square$

## Related work and scope

Chalopin, Chepoi, Moran and Warmuth, [*Unlabeled sample compression schemes and corner peelings for ample and maximum classes*](https://doi.org/10.1016/j.jcss.2022.01.003), JCSS 127 (2022), 1–28, [Theorem 4.5](https://arxiv.org/pdf/1812.02099#page=11), established a three-dimensional maximum class with no corner, using Tracy Hall's example. This refutes a more general claim of corner peelability for all finite maximum classes. It does not answer the conditional above, because that example does not admit a corner peeling in the first place.

In a related geometric result, Knauer and Marc, [*Corners and simpliciality in oriented matroids and partial cubes*](https://doi.org/10.1016/j.ejc.2023.103714), European Journal of Combinatorics 112 (2023), 103714, [Proposition 5.5](https://pageperso.lis-lab.fr/~kolja.knauer/corners_and_simplicity.pdf#page=16), prove that realizable complexes of oriented matroids admit corner peelings; the notion of a corner specializes to an individual vertex in the ample case. Our counterexample is consistent with that existence theorem: it obstructs only the additional minimum-degree requirement. Rubinstein and Rubinstein, [*Unlabelled Sample Compression Schemes for Intersection-Closed Classes and Extremal Classes*](https://arxiv.org/abs/2210.05455v1) (NeurIPS 2022), Theorem 4.4 and Corollary 4.7, obtain compression results via intersection-closed extensions, rather than a simultaneous corner and minimum-degree order on the original class.

The example resolves the 2012 general-class conditional, even for ample classes with a convex realization. It does not decide the corresponding restriction to maximum classes or establish a failure of sample compression. The full text of Rubinstein's [2013 chapter](https://doi.org/10.1090/conm/597/11778) was not available for comparison; no absolute priority claim is made.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope. No formalization or human review is claimed.
