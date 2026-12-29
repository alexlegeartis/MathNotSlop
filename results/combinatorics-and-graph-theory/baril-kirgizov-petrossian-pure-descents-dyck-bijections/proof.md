# Dyck-path bijections for pure-descent classes avoiding 132 and 213 (2017–2018)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

We enumerate the two remaining families of pure-descent equivalence classes in the 2017–2018 question of Baril, Kirgizov and Petrossian. For 132-avoiding permutations we characterize the realizable partitions, obtain an explicit Dyck-path encoding, and derive an algebraic generating function. For 213-avoiding permutations we give an invertible recursive decomposition that proves their conjectured correspondence with Dyck paths whose peak heights avoid 0 modulo 3 and valley heights avoid 2 modulo 3.

## The question and main result

Baril, Kirgizov and Petrossian initially posed the question in their 2017 Permutation Patterns poster abstract [Baril, Kirgizov and Petrossian (2017)](https://pp2017.github.io/assets/pdf/abstracts/posters/sergey_kirgizov.pdf#page=3), p. 3 and repeated it in Section 5 of the journal article [Baril, Kirgizov and Petrossian (2018)](https://doi.org/10.1515/puma-2015-0025), p. 30, asking about the two missing pattern classes:

> Is it possible to obtain the generating functions for these sets and connect them with Dyck paths?

Their proposed target for the 213 class is OEIS A152225. We use a Dyck path to mean a walk from height zero to height zero with steps $U=(1,1)$, $D=(1,-1)$, never below height zero.

A pure descent in a permutation $\pi$ is an adjacent pair of values $(a,b)$ with $a>b$ and no earlier value strictly between b and a. Two permutations of the same size are equivalent if their sets of ordered pairs of values forming pure descents are equal. The class of $\pi$ is determined by the complete set of such value pairs, equivalently by the partition into maximal consecutive pure-descending runs, each written decreasingly, with singleton unused values. These partitions are noncrossing in general [Baril, Kirgizov and Petrossian (2018)](https://doi.org/10.1515/puma-2015-0025), Section 2. Let $A_n$ and $F_n$ count realized partitions for Av(132) and Av(213), including empty at n=0. The result below gives explicit bijections to specified families of Dyck paths of semilength $n$ and exact algebraic generating functions, proving the conjecture $F_n=\mathrm{A152225}(n)$.

For 132, let $T(x)$ be the unique formal power series of constant term zero satisfying
$$
T=xT^2+\frac{x^2}{1-x-xT}.
$$
Then
$$
A(x)=\sum_{n\ge0}A_n x^n
=\frac{1-T}{1-x-x^2/(1-2x)}+T.
$$
For 213, let $E(x)$ have constant term zero. The two equations
$$
F=\frac1{1-x(1+E)},\qquad E(1-x+x^2)=xF-x^2
$$
uniquely determine $F,E$ with $F(0)=1$ and are algebraic generating functions. Equivalently, set $D_0=F,D_1=1+E,D_2=1+x(F-1)$; the equations are
$$
D_0=\frac1{1-xD_1},\quad D_1=\frac1{1-xD_2},\quad D_2=1+x(D_0-1).
$$
The following structural constructions prove these statements.

## Part I: 132, an explicit partition characterization

In a 132-avoider, the lower endpoint b of every descent (a,b) is a new left-to-right minimum: an earlier value c<b would yield the forbidden triple c,a,b. A descent is pure if and only if a also is a left-to-right minimum. Indeed, if a is a minimum, no earlier value is between b,a; conversely, if a is not a minimum, an earlier smaller value must exceed b (by the first observation), witnessing impurity. Thus pure-descending runs consist of consecutive left-to-right minima. The record minima decrease in value.

In a partition of [n], write the nonsingleton blocks $B_1,\ldots,B_k$ in decreasing order, provided their spans $[\min B_i,\max B_i]$ are pairwise disjoint. Let $S$ be the set of singleton labels. The following necessary and sufficient condition characterizes realizable partitions:
1. the nonsingleton spans are disjoint, and
2. for each i with $\min B_i>1$, the number of singleton labels $s>\min B_i$ is at least i.

For necessity, disjoint spans follow from record minima. After the last element of any nonsingleton run with minimum greater than 1, the next element is a nonrecord larger than that minimum: a further record immediately would form another pure descent in the same run, and the permutation cannot stop before 1 is seen. This next element is a singleton of the pure-run partition, since all nonrecords cannot be endpoints of a pure descent. The distinct separator singletons following the first i runs all exceed $\min B_i$, proving condition 2.

For sufficiency, specify the sequence of desired record minima as all nonsingleton blocks in their decreasing value order, each written decreasingly, and append the singleton 1 if it is not already in a block. If no nonsingleton block exists, the increasing permutation suffices. Print each such block consecutively. At the end of each block not containing 1, print the smallest as-yet unused singleton larger than its last value, before printing the next record block or the singleton 1. Condition 2 ensures existence: at most i−1 eligible singletons have been previously used, and there are at least i. After record 1 is printed, append all remaining singleton labels increasingly. Each inserted nonrecord at the break is the smallest still unused value greater than the current record minimum because all future designated record values are smaller; the same holds for each appended value after record 1. This implies 132 avoidance: in a purported 132 occurrence c,a,b, the intermediate-position larger value a cannot be a new record (earlier c<a); hence when a was printed the current minimum was at most c, and the later value b, strictly between c and a, was a smaller unused value above that minimum, contradiction. The printed records are exactly those specified; their only consecutive record pairs are within nonsingleton blocks, so their pure descents realize precisely the prescribed partition. This proves the characterization, including n=0 and the case no nonsingleton block.

### A direct Dyck-path encoding for 132

Scan labels $n,n-1,\ldots,1$, emitting one down-step per label. For the maximum of a block of size m emit $U^mD$; at any other member of that block emit D. Thus a singleton emits UD. Concatenate the emitted words. The disjoint nonsingleton spans imply that the Dyck path decomposes into primitive excursions of two sorts:
* a singleton primitive UD;
* a primitive whose first maximal ascent is $U^m$ with m≥2, followed by D, then a word of single down-steps and peaks UD (each such peak corresponds to a singleton inside the span), until its final down-step returning to base. There are exactly m down-steps not belonging to those internal peaks, including the first and last down-steps.

Mark all singleton primitives and all internal peaks UD in the second sort (never mark the first maximal ascent). Require that, at each end of a nonsingleton primitive that is not the final step of the entire path, the cumulative number of marked singleton peaks is at least the number of completed nonsingleton primitives. This is condition 2 in Dyck notation: a primitive ending at the last label closes at label 1 and is exempt. All path shapes described are genuine Dyck excursions; interior subsequent ascents are precisely length-one internal peaks. From such a path recover a label on each D (scanned in decreasing order), assigning the initial-stock down-steps in each nonsingleton primitive to a single block and each marked peak's D to a singleton. This is unambiguous and inverse, because maximal initial ascent fixes block size and primitive boundaries fix its span. This directly describes the 132 class by a specified Dyck subclass, without a rank bijection or an unspecified target.

### Generating function for 132

Compress each singleton outside nonsingleton spans to an atom of length 1 and step +1 in a height walk (singleton credit). A nonsingleton block atom consists of its maximum, minimum, and an arbitrary sequence of internal labels, each either a chosen block member or singleton. If there are h internal singletons, the step is h−1 (subtract one credit for a separator); its weight is
$$
 B_h(x)=x^2\sum_{j\ge0}\binom{j+h}{h}x^{j+h}
       =\frac{x^{h+2}}{(1-x)^{h+1}}.
$$
All atoms have step at least −1. Condition 2 says the prefix credit height stays nonnegative, except that a final nonsingleton atom may end at −1. Hence admitted words are precisely nonnegative meanders, and words hitting −1 for the first time on their final atom. A singleton last atom cannot hit −1, so the exceptional case is exactly correct.

Let T be the generating function for first-passage words starting at 0 and ending at −1, nonnegative at all previous boundaries. If the first step is j−1, j≥0, then exactly j subsequent translated first-passage words occur, uniquely by successive first hits of lower levels; for j=0 the word ends immediately. The singleton step +1 gives j=2 and weight x, while a block of h internal singleton labels gives j=h. Thus
$$
T=xT^2+\sum_{h\ge0}B_h T^h=xT^2+\frac{x^2}{1-x-xT}.
$$
Let $M(y)$ count nonnegative meanders weighted by $y^{\text{final height}}$, and $M_0$ denote the generating function for final height 0. Appending one arbitrary atom allows all transitions except a step −1 from height0. The bivariate equation is
$$
 M(y)=1+\left(xy+\sum_{h\ge0}B_h y^{h-1}\right)M(y)-B_0y^{-1}M_0.
$$
Every first-passage word consists of a nonnegative meander ending at 0 followed by a step −1, so $T=B_0M_0$. Evaluating at y=1 is valid formally (only finitely many words of each length); it gives
$$
M(1)=\frac{1-T}{1-x-\sum_h B_h}
     =\frac{1-T}{1-x-x^2/(1-2x)}.
$$
Adding T for the allowed exceptional final atom proves A(x). First terms $1,1,2,4,10,26,66,169,437,1130,2926,7597,\ldots$.

## Part II: 213, an explicit grammar and the A152225 bijection

Write $\mathcal F$ for the class set (including empty). Write $\mathcal E$ for classes having at least one representative ending at its minimum 1, and $\mathcal N$ for classes having at least one representative **not** ending there. Both consist of nonempty classes; their overlap need not be empty. Use ordinary size generating functions F,E,N. We will not sum E and N as if disjoint.

A 213-avoiding permutation uniquely factors as $L\,1\,R$, where all values of L exceed all values of R, since a left value a and right value c>a would give a,1,c. Conversely a pair of avoiding permutations on such value intervals gives a 213-avoider by this concatenation. Indeed any pattern containing 1 would need a left a and right c>a, and any pattern crossing between L and R but not containing 1 has final element too small if it starts in L. Standardizing means renumbering an interval increasingly to [size]; the set of pure descents within L or R is unchanged, since the earlier other-part or 1 values are outside the interval. The only possible new pure descent is the last value a of L to 1, and it is pure exactly when a is the minimum of L.

If 1 is singleton in the partition, the remaining class belongs to $\mathcal F$ on n−1 labels. To see the forward implication remove 1: the remaining skew concatenation LR avoids 213, and if both are nonempty, it introduces no pure descent because the original nonpure boundary lastL→1 ensures an earlier L value strictly between lastL and every value of R. If L or R is empty, the claim is immediate. Conversely put 1 first before any representative on [2,n]. Thus singleton-1 classes are in bijection with $\mathcal F$, adding one label.
If 1 is nonsingleton, its unique incoming pure pair (a,1) determines the value a≥2 and hence the right interval R=[2,a−1] and left interval L=[a,n]. Their class partitions are uniquely recovered by deleting (a,1) and restricting to those two intervals. Left has a representative ending at its minimum, so it lies in $\mathcal E$; right is arbitrary in $\mathcal F$. Conversely choose such representatives and concatenate $L1R$, introducing exactly the stated pure pair. Thus this disjoint case is in bijection with $\mathcal E\times\mathcal F$, adding one label (the sizes determine a). This proves the class grammar
$$
\mathcal F=\{\varepsilon\}\ \sqcup\ x(\{\varepsilon\}\sqcup\mathcal E)\mathcal F,
$$
where x marks a label.

The same unique decompositions give the precise restricted grammar.
* $\mathcal N$: singleton 1 is permitted iff the remaining class is nonempty (put 1 first); nonsingleton 1 is permitted iff R is nonempty (a>2). Thus $\mathcal N=x(\{\varepsilon\}\sqcup\mathcal E)(\mathcal F\setminus\{\varepsilon\})$.
* $\mathcal E$: singleton 1 is permitted for n=1 or when the remainder has a representative not ending at its minimum (to append 1 without a pure descent); nonsingleton 1 requires R empty (a=2), leaving a class in $\mathcal E$. These are disjoint cases, so $\mathcal E=x(\{\varepsilon\}\sqcup\mathcal E\sqcup\mathcal N)$, where the third summand carries the singleton-1 case with nonempty remainder in $\mathcal N$, distinguishing it from the second summand whose 1 is nonsingleton. Although $\mathcal E$ and $\mathcal N$ overlap as subsets of $\mathcal F$, the tagged cases here are disjoint by the newly attached 1. This distinction is critical.

Substitute the $\mathcal N$ grammar into that of $\mathcal E$. One obtains a direct size-preserving decomposition
$$
\mathcal E=x(\{\varepsilon\}\sqcup x(\mathcal F\setminus\{\varepsilon\}))
              (\{\varepsilon\}\sqcup\mathcal E).
$$
Explicitly, E with 1 nonsingleton or n=1 corresponds to an empty first factor and the residual E or empty second factor. E with singleton 1 and n>1 corresponds to a residual N class; decompose that N at its own minimum using the above bijection (extra label x, optional E and nonempty F). Hence first factor nonempty F with extra label x, second factor optional E. The inverse reconstructs the N class first by its tagged case and then attaches singleton 1; or reconstructs nonsingleton 1 case with a=2, with n=1 for empty residual. No counting by representative multiplicity.

Let $\mathcal D_i$ be Dyck excursions based at a height congruent to i modulo3, subject to no peak at height 0 mod3 and no valley at height2 mod3; heights are measured in the full path, not relative after translation. Empty is permitted for each i. A first-return arch at base0 allows any translated $\mathcal D_1$ inside and any $\mathcal D_0$ tail (peak at height1 allowed, valley at base0 allowed); at base 1 likewise any $\mathcal D_2$ inside and any $\mathcal D_1$ tail. At base2 a nonempty excursion consists of exactly one arch with nonempty translated $\mathcal D_0$ inside, since empty inside would yield forbidden peak height0 mod3 and two arches would create forbidden valley height2 mod3. Consequently, with x marked per arch,
$$
\mathcal D_0=\{\varepsilon\}\sqcup x\mathcal D_1\mathcal D_0,\quad
\mathcal D_1=\{\varepsilon\}\sqcup x\mathcal D_2\mathcal D_1,\quad
\mathcal D_2=\{\varepsilon\}\sqcup x(\mathcal D_0\setminus\{\varepsilon\}).
$$

These grammars exactly match $\mathcal F,\{\varepsilon\}\sqcup\mathcal E,\{\varepsilon\}\sqcup x(\mathcal F\setminus\{\varepsilon\})$; they are explicit constructive bijections by simultaneous size recursion. For clarity: map a nonempty F class to a first-return arch whose interior encodes its optional E (empty/singleton 1 case versus nonsingleton 1 case), followed by the F-tail. Map an E class to a nonempty base 1 Dyck path, with its first arch interior empty for the n=1 / nonsingleton 1 cases, or one arch wrapping the nonempty residual F for the singleton 1 case reconstructed from N; the base 1 tail encodes optional E. Inverting first-return decomposition at the respective base height recovers precisely the tagged case and smaller class factors, hence the class. Every recursive factor has strictly smaller size. This proves the proposed A152225 bijection. The first terms of F are $1,1,2,4,9,22,56,146,388,1048,2869,\ldots$.

The generating function follows from the same grammar. In particular $F=1/(1-x(1+E))$, $N=x(1+E)(F-1)$ and $E=x(1+E)+xN$. Since $x(1+E)F=F-1$, substitution simplifies to $E(1-x+x^2)=xF-x^2$. Both equations have unique power series solutions by their combinatorial size recursion.

## Related results

The noncrossing partition representation of pure-descent classes is due to the authors of the original question [Baril, Kirgizov and Petrossian (2018)](https://doi.org/10.1515/puma-2015-0025), Section 2. The finite sequence for the 132-avoiding class was recorded in OEIS A295704 by Eric Schmidt on November 25, 2017; that entry also records the conjectural correspondence for the 213-avoiding class [OEIS A295704](https://oeis.org/A295704). The Dyck-path enumeration itself is not new: Liu, Ma and Yeh [Liu, Ma and Yeh (2008)](https://doi.org/10.1111/j.1467-9590.2008.00415.x) study peak- and valley-height avoidance, including congruence restrictions. OEIS A152225, entered by Jun Ma in 2008, records the target sequence and its algebraic generating function, with contributions by Mathar (2012) and Israel (2018) [OEIS A152225](https://oeis.org/A152225). Eliminating $E$ from the equations above gives the same known radical,
$$
F(x)=\frac{1-2x+2x^2-\sqrt{1-4x+4x^2-4x^3}}{2x^2}.
$$
Baril and Ramírez [Baril and Ramírez (2023)](https://arxiv.org/abs/2302.12741), Theorem 3.39 and Corollary 3.40 obtain this generating function for a different family of Catalan words avoiding the patterns $010,210,120$. The present contribution is the two explicit permutation-class correspondences and the algebraic generating function for the 132 class, not a new enumeration of the independently known Dyck-path target.

## AI Usage

Research led by OpenAI Dot, including the constructions and mathematical proofs.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical arguments, exact 2017 and 2018 sources, and the scoped priority search. No human or formal kernel verification is claimed.
