# Finite bases of toric permutation closures (2010)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

## Abstract

We prove that cyclic and lift closures of a labelled well-quasi-ordered permutation class are labelled well-quasi-ordered, as is their composition, the toric closure. In particular, the closures are finitely based. This answers Problem 1 of Jean-Luc Baril's 2010 manuscript (published in 2011) affirmatively for the toric closure of the class of 231-avoiders. We also give a terminating method to compute its minimal forbidden patterns by a finite-tree automaton.

A permutation of length $n$ can be represented by two strict total orders $x$ and $y$ on the same $n$-element set: reading the points in $x$-order gives the permutation of their ranks in $y$-order. Containment means an injective map preserving both orders. We include the empty permutation. A permutation class is a set closed under containment.

The cyclic closure allows cyclic shifts of the positions, and the lift closure allows cyclic shifts of the values (adding a fixed integer modulo the length, in one-based notation). Each operation can be described as moving an initial segment of the corresponding order to its end. These shifts include the identity and commute. The toric closure is their composition. Jean-Luc Baril [2, Problem 1, author manuscript p. 11] asked:

> Problem 1: Is $\operatorname{tr}(\operatorname{Av}(231))$ finitely based?
>
> [Baril, Problem 1, author manuscript p. 11 (2010; published 2011)](https://jl.baril.u-bourgogne.fr/atkinson.pdf#page=11).

A label quasiorder $(L,\preceq)$ is well-quasi-ordered (WQO) if every infinite sequence contains an increasing pair. A permutation class is labelled well-quasi-ordered (lwqo) if, for every such $L$, an infinite sequence of its permutations labelled by $L$ has two members, in sequence order, with an order-preserving embedding that weakly increases each label. For finite equality labels, $p$-WQO means the corresponding property for a $p$-element alphabet; embeddings must preserve labels exactly.

**Theorem 1**. *The cyclic, lift and toric closures of an lwqo permutation class are lwqo and finitely based, as are all their permutation subclasses. More precisely, for equality labels, $2p$-WQO of the original class implies $p$-WQO of either one-coordinate closure, and $4p$-WQO implies $p$-WQO of the toric closure.*

*Proof.* Write $b(a)=1$ on a chosen initial segment of a total order $<$, and $b(a)=0$ outside it. Then the rotated order is given by

$$
a<_{b}c\quad\Longleftrightarrow\quad
[b(a)=0,\ b(c)=1]\ \lor\ [b(a)=b(c),\ a<c].
$$

The two blocks appear in reverse order, with their internal orders unchanged. The empty and full initial segments both give the identity. Complementing $b$ undoes the rotation, since the complementary set is now an initial segment. Restricting the two orders and their initial segments to any subset commutes with rotation, so restricting a permutation of either closure gives another permutation of that closure. Since a shift in $x$ does not change $y$, and vice versa, the toric closure is exactly the class obtained by an arbitrary pair of these cuts.

Consider an infinite sequence of permutations from the toric closure, each labelled by a WQO label set $L$. Choose for every term an original permutation and the two cuts that produce it. Pull the labels back to the original points, and enrich each with the two bits recording its membership in the cut segments. The resulting label quasiorder on $L\times\{0,1\}^2$ compares the first coordinates by $\preceq$ and each bit by equality. It is WQO: some pair of bits occurs in an infinite subsequence and the labels in $L$ on that subsequence have an increasing pair.

By lwqo of the original class, there is an embedding from an earlier enriched permutation into a later one, preserving both original orders and the two bits, and weakly increasing the labels in $L$. The displayed formula for the rotated order shows that this same embedding preserves both rotated orders. It therefore is the required increasing pair in the original sequence. A single cut uses just one bit. This also proves the finite-label bounds, since the enriched equality alphabets have exactly $4p$ and $2p$ symbols, respectively.

Any subclass inherits the labelled WQO property. Brignall and Vatter [4, Proposition 2.3, pp. 16--17], crediting Pouzet, prove that a permutation class that is 2-WQO is finitely based. The proof uses the same labeling idea: in an infinite collection of distinct minimal forbidden permutations (necessarily nonempty), remove each rightmost point and label its remaining points according to whether they are below or above the deleted point. These labelled permutations belong to the class. A label-preserving embedding supplied by 2-WQO extends to an embedding of the forbidden permutations by restoring their rightmost points, contradicting minimality. Thus each of the lwqo classes just obtained, and each hereditary subclass, has a finite basis. ◻

The separable permutations form the class $\operatorname{Av}(2413,3142)$ and are lwqo by Brignall and Vatter [4, Corollary 7.6 and the paragraph following Corollary 7.7, p. 31]. Both 2413 and 3142 contain 231 (use positions $1,2,3$ and $1,3,4$, respectively). Hence $\operatorname{Av}(231)$ is a subclass of the separable permutations, and so is lwqo. Theorem 1 gives the affirmative answer to Baril's question. The cut-label argument is the extra step; the two labelled-WQO results are the established inputs. The finite-label enrichment has a precedent in Bevan, Brignall and Ruškuc [3, Lemma 4.7, arXiv v1 pp. 24–25], who use the cell labels of a monotone gridding to pass from an lwqo class to its gridded version. Here the labels record arbitrary cuts, and the rotation map preserves the resulting embeddings; no monotone-grid hypothesis is needed. The general lwqo hypothesis is material: Albert et al. [1, Theorems 4 and 6, pp. 90 and 92] show that the cyclic closure of $\operatorname{Av}(231)$ is finitely based, but the cyclic closure of $\operatorname{Av}(265143)$ is not. Baril's toric question is distinct; the other problems in his paper, including the general decision problem for arbitrary finite bases, are not addressed here.

## A terminating method to compute the basis

**Theorem 2**. *There is an effective finite-tree procedure that returns precisely the minimal forbidden patterns of $\operatorname{tr}(\operatorname{Av}(231))$.*

*Proof.* Put $C=\operatorname{tr}(\operatorname{Av}(231))$. Theorem 1 ensures a finite basis, but does not give a basis-length bound. To turn this into a terminating computation, we encode minimal forbidden permutations by finite trees and recognize the encodings without knowing that bound.

First, the classical ordered binary-tree correspondence [5, Proposition 2.4, p. 7] realizes each 231-avoider as follows: label the genuine nodes of its ordered binary tree in postorder and read them in inorder. The correspondence includes the empty tree. Indeed, once a 231-avoider is split at its maximum, every entry on the left must be smaller than every entry on the right, and each block is itself a 231-avoider. Conversely this condition suffices, and recursion gives the correspondence. We treat an absent child as a distinguished null leaf, so genuine nodes have two children, each possibly null. Let $I$ and $P$ denote the inorder and postorder, respectively, on genuine nodes.

Each genuine node is decorated by three bits $(b_x,b_y,b_\ell)$. The first two mark initial segments of $I$ and $P$; the third must mark an initial segment of the rotated order $P_{b_y}$. These conditions are the validity test for a marked tree. Read the genuine nodes in the rotated position and value orders $I_{b_x}$ and $P_{b_y}$. Add one extra point $*$ at the end of the position order (the rightmost point). In value order put exactly the nodes with $b_\ell=1$ below $*$; the remaining nodes are above it. Within the genuine nodes, the relative orders remain the rotated orders. The initial-segment conditions ensure both enlarged orders are strict total orders. Call this the decoded permutation.

Every minimal forbidden permutation $\beta$ of $C$ has at least one point, because the empty permutation belongs to $C$. Deleting the rightmost point of $\beta$ gives an element of $C$. By definition of $C$, this deletion is obtained from a 231-avoider by a position cut and a value cut. Apply the binary-tree correspondence to that 231-avoider, recording both cuts in $b_x,b_y$. Record the points originally below the deleted point in $b_\ell$. This set is an initial segment of the rotated value order. The resulting valid tree decodes to $\beta$. Thus this representation misses no minimal forbidden permutation; importantly, it needs just three bits per node, regardless of length.

We next show how to recognize the valid trees whose decoded permutation is a minimal forbidden pattern. All the tests will be expressible in first-order logic with the two traversal orders, the three unary flag predicates, equality, and the extra point $*$. This is a fixed finite vocabulary. Specifically, initial-segment validity is expressed by the universal test that $a<c$ and a true flag at $c$ imply a true flag at $a$, restricted to genuine nodes. The cut formula in the first proof expresses both rotations. The decoded position relation is that rotated order on genuine nodes, with each genuine node less than $*$; the decoded value relation uses the rotated order on genuine nodes and $b_\ell$ to compare each genuine node to $*$.

For an arbitrary restriction $D$ of the decoded permutation, use either no cut or pick a point $u\in D$ in each coordinate. With origin $u$, the cut segment is exactly the points in $D$ less than $u$ in that coordinate. The no-cut option has empty segment. These choices exhaust all rotations, since any proper initial segment has a first point of its complement and the full segment gives the identity. The comparison formula from Theorem 1 then gives the two new orders on $D$. Membership $M(D)$ in $C$ means that at least one of the four cases (a chosen origin or no cut independently in each coordinate) succeeds: there are no $a,b,c\in D$ in increasing rotated position order with rotated values satisfying $c<a<b$. This is exactly avoidance of 231 after the chosen cuts, and the inverse of any cut is again a cut. Thus $M(D)$ is equivalent to membership, including when $D$ is empty (use two no-cut choices).

Let $V$ consist of all genuine nodes and the added point $*$. With the notation above the required sentence is

$$
\mathrm{Valid}\ \land\ \neg M(V)\
\land\ \forall d\in V\ M(V\setminus\{d\}).
$$

Here the restriction to $V\setminus\{d\}$ is implemented simply by guarding every quantified origin and every point of the tested triple by inequality to $d$. Since $C$ is hereditary, this condition means precisely that the decoded permutation is excluded and all its proper subpermutations belong to $C$: a proper subpermutation omits at least one point and hence is contained in a single-point deletion.

To apply finite-tree automata, we must express the vocabulary in ordinary monadic second-order logic on finite marked binary trees. An ancestor relation is available there: $v$ is a descendant of $u$ if every set closed under child edges and containing $u$ also contains $v$. Let $L(c,v)$ mean that $v$ is in the left subtree of $c$ and $R(c,v)$ that it is in its right subtree. For genuine nodes $a,b$,

$$
\begin{aligned}
I(a,b)&\Longleftrightarrow L(b,a)\lor R(a,b)
       \lor \exists c\,[L(c,a)\land R(c,b)],\\
P(a,b)&\Longleftrightarrow
       a\text{ is a proper descendant of }b
       \lor \exists c\,[L(c,a)\land R(c,b)].
\end{aligned}
$$

These are exactly the recursive traversal orders. Null leaves are identified by their distinguished label and omitted from point quantification. The three flags are finite disjunctions of the eight possible genuine-node decorations. The one extra point need not be a node of the tree: eliminating it syntactically, each existential quantifier over $V$ is a disjunction of its case at $*$ and its quantification over genuine nodes. Atomic comparisons to $*$ have the meanings just given. This is an effective translation to ordinary MSO; universal quantifiers can be handled by negation. In particular it produces an ordinary MSO sentence for the displayed test.

By the effective finite-tree MSO--automaton theorem [7, 6, 8], compile that sentence into a deterministic finite bottom-up automaton (see Thomas [8, Theorem 3.8], [author manuscript p. 14](https://www.cs.cornell.edu/courses/cs6860/2021sp/Handouts/thomas.pdf#page=17)). Its state at a null leaf is a fixed state; at a genuine node it is a function of its three-bit label and its two child states. It accepts a tree if its root state belongs to the designated set of accepting states.

The recognized language is finite. If there are no minimal forbidden permutations, it is empty. Otherwise each accepted tree decodes to a minimal forbidden permutation, whose length is bounded by the maximum length in a finite basis of $C$. To justify the bound even if that basis is not minimal, a minimal forbidden permutation contains some basis element, which itself is excluded and therefore cannot be shorter. The tree has one fewer genuine node than its decoded permutation. Hence accepted trees have bounded size, and there are finitely many ordered binary trees of bounded size decorated by a finite alphabet.

Suppose the automaton has $s$ states. In an accepted tree, consider a path from the root to a null leaf. No state can repeat on this path. If an ancestor and proper descendant had the same state, the ancestor subtree could be written as a tree context with the descendant tree inserted in its hole. That context contains at least one genuine node. Inserting a tree of a given state into any fixed context always produces the same state at its root. We could therefore repeat the intervening context arbitrarily many times, preserving the root state of the entire accepted tree and increasing its size. This contradicts the preceding bounded-size conclusion. If $h$ is the maximum number of genuine nodes on such a path, the path has $h+1$ states including its terminal null leaf. Consequently $h+1\le s$.

We may now enumerate all marked ordered trees of height at most $s$ (using the convention $h=0$ for the null tree), run the automaton, and retain the accepted trees. For each, construct the decoded permutation, sort the points by position, and replace their values by their value ranks. Remove duplicate normalized permutations. Each output is minimal forbidden by the sentence, and every minimal forbidden permutation is output by the complete encoding and the height bound. Finally, any excluded permutation contains a minimal forbidden one, by taking a shortest excluded subpermutation. The returned list is exactly the basis. All operations after compilation are finite and explicit. This proves termination without a guessed bound on forbidden-pattern lengths. The method is a theoretical algorithm, not a computed numerical basis or a practical complexity estimate. ◻

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/77bdf3be8dc9e76c17c8894f6d5f003bb143be68/results/combinatorics-and-graph-theory/baril-toric-closure-av231/lean) verifies the cut construction in the two-order model, both closure compositions, the finite-label bounds and the equivalence with ordinary permutations without further theorem hypotheses. The finite-basis implication and its application to 231-avoiders use two established inputs of Brignall and Vatter [4, Proposition 2.3 and Corollary 7.6]. The companion additionally uses the ordinary tree bijection [5, Proposition 2.4] and the general effective MSO-to-finite-tree-automata theorem [7, 6, 8] as explicit theorem inputs. The marked encoding, recognition sentence, correctness, pumping bound, finite enumeration and normalization of the output are verified relative to these inputs. The compiler itself and a numerical basis computation are not implemented. All thirteen modules were independently replayed and the eleven reported axiom checks use only standard Lean axioms.

The generic MSO recognizability theorem was already formalized in the [Lax Archive (11 August 2026)](https://github.com/szymtor/lax53/blob/3118d745111e9436fdf6d4c44e3c2185ccdac5b0/proofs/Lax53Proofs/MSOToTreeAutomata.lean#L18), and [cslib-frontier (12 December 2026)](https://github.com/cslib-community/cslib-frontier/blob/6bdf90b980fdb5598e20166f093b088cf17798b0/CslibFrontier/Logics/SecondOrder/TreeMSO/ToRegular.lean#L372) includes the deterministic recognizability version and a [general tree pumping lemma](https://github.com/cslib-community/cslib-frontier/blob/6bdf90b980fdb5598e20166f093b088cf17798b0/CslibFrontier/Computability/Automata/Tree/Ogden.lean#L842). These are earlier generic results, not formalizations of Baril's basis problem. They are not imported or replayed here.

## AI Usage

OpenAI Dot developed the cut-label reduction, finite-tree basis method and corresponding formal proof.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying the thirteen modules. This is not human peer review.

## Revision history

The revision makes the cut-label bounds and tree encoding explicit, gives the full recognition sentence and proves the precise root-to-null path bound; it also adds formal verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/baril-toric-closure-av231/note.pdf) are unchanged.

## References

1. M. H. Albert, R. E. L. Aldred, M. D. Atkinson, H. P. van Ditmarsch, C. C. Handley, D. A. Holton, D. J. McCaughan, and C. W. Monteith. [Cyclically closed pattern classes of permutations](https://ajc.maths.uq.edu.au/pdf/38/ajc_v38_p087.pdf). *Australasian Journal of Combinatorics*, 38:87–100, 2007.
2. Jean-Luc Baril. Cyclic and lift closures for $k\ldots21$-avoiding permutations. *Discrete Mathematics*, 311:51–57, 2011. [doi:10.1016/j.disc.2010.09.021](https://doi.org/10.1016/j.disc.2010.09.021).
3. David Bevan, Robert Brignall, and Nik Ruškuc. On cycles in monotone grid classes of permutations. *Combinatorial Theory*, 6(2), 2026. [doi:10.5070/C6.68697](https://doi.org/10.5070/C6.68697), [arXiv:2410.05834v1](https://arxiv.org/abs/2410.05834v1).
4. Robert Brignall and Vincent Vatter. Labelled well-quasi-order for permutation classes. *Combinatorial Theory*, 2(3):14, 2022. [doi:10.5070/C62359178](https://doi.org/10.5070/C62359178), [arXiv:2103.08243v3](https://arxiv.org/abs/2103.08243v3).
5. Colin Defant, Noah Kravitz, and Ashwin Sah. Supertrees. *Electronic Journal of Combinatorics*, 27(2):P2.7, 2020. [doi:10.37236/8971](https://doi.org/10.37236/8971), [arXiv:1908.03197v2](https://arxiv.org/abs/1908.03197v2).
6. John Doner. Tree acceptors and some of their applications. *Journal of Computer and System Sciences*, 4:406–451, 1970. [doi:10.1016/S0022-0000(70)80041-1](https://doi.org/10.1016/S0022-0000(70)80041-1).
7. James W. Thatcher and Jesse B. Wright. Generalized finite automata theory with an application to a decision problem of second-order logic. *Mathematical Systems Theory*, 2:57–81, 1968. [doi:10.1007/BF01691346](https://doi.org/10.1007/BF01691346).
8. Wolfgang Thomas. Languages, automata, and logic. In Grzegorz Rozenberg and Arto Salomaa, editors, *Handbook of Formal Languages*, volume 3, pages 389–455. Springer, 1997. [doi:10.1007/978-3-642-59126-6_7](https://doi.org/10.1007/978-3-642-59126-6_7).
