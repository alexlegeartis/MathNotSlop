-2.8ex -0.8ex -.2ex 1.45ex .2exThe problem and closure theorem Problem 1
of [@baril p. 11 of the manuscript] asks whether
$\operatorname{tr}(\operatorname{Av}(231))$ is finitely based. In the
toric closure, independent cyclic shifts of positions and values of each
permutation are allowed. A permutation class is labelled
well-quasi-ordered (lwqo) if for every well-quasi-ordered label set, its
labelled members are well-quasi-ordered by order-preserving embeddings
that weakly increase labels.

::: theorem
**Theorem 1**. *The cyclic closure, lift closure and toric closure of
every lwqo permutation class are lwqo, and hence finitely based. For
finite equality labels, $4p$-WQO of the original class suffices for
$p$-WQO of the toric closure; $2p$ suffices for either single closure.*
:::

::: proof
*Proof.* Represent a permutation by two strict total orders $x,y$ on the
same finite set. A cyclic shift of one coordinate moves an initial
segment to the end, preserving the internal order of both segments. The
two shifts commute, and restricting a shift to any subset is again a
shift, so the closures remain hereditary.

Take an infinite sequence of labelled permutations in the toric closure.
Choose for each a representation by a permutation of the original class
with two cut segments. Pull labels back to that original permutation and
enrich each label by two bits indicating membership in the two segments.
The enriched label set is the product of the given WQO and two finite
equality alphabets, so is WQO. An embedding given by the original lwqo
property preserves both bits and both original orders, hence also
preserves the shifted orders. Label comparison is retained. This
exhibits a good pair in every infinite sequence. With $p$ finite labels
the enriched alphabet has $4p$ labels, and for one coordinate only
$2p$. ◻
:::

Brignall and Vatter [@bv Proposition 2.3] show that 2-WQO implies finite
basis: otherwise delete the rightmost point of each distinct minimal
forbidden permutation and label the others by whether they are above or
below that point. A label-preserving embedding would extend upon
restoring the point, contradicting the forbidden antichain. Their
Corollary 7.6 implies separable permutations are lwqo. Every 231-avoider
is separable, since each of 2413 and 3142 contains 231. Thus
$\operatorname{tr}(\operatorname{Av}(231))$ is lwqo and finitely based,
as are its subclasses. This answers Baril's Problem 1. The labelled-WQO
tools are prior; the cut-bit closure argument is the additional
reduction. For arbitrary finitely based classes even cyclic closure need
not remain finitely based [@albert].

-2.8ex -0.8ex -.2ex 1.45ex .2exA terminating method to compute the basis
Encode 231-avoiders as ordered binary trees: split at the maximum, where
all left entries must be smaller than all right entries. This
recursively describes precisely the 231-avoiders; inorder traversal
gives the position order and postorder traversal the value order. Both
traversals are definable in monadic second-order logic (MSO) on finite
binary trees from the ancestor relation, which itself is MSO definable.
Use designated null leaves for absent children.

Every minimal forbidden permutation $\beta$ has a rightmost deletion in
the toric closure. Encode that deletion by a 231-avoider tree, two
initial-segment bits for the cuts, and a third bit marking entries below
the restored rightmost point in the shifted value order. A fixed extra
root marker represents the restored point. Require the flags to describe
initial segments of the corresponding orders. Then the two strict orders
on $\beta$ are MSO definable. For any restriction to points $S$,
membership in the toric closure is definable: if $S$ is nonempty, pick
one origin in each of its two total orders, define the rotated orders by
their cuts, and require that no triple of points forms 231 in the
rotated orders. The empty permutation is accepted by convention.

Write an MSO sentence requiring that the full restored permutation is
not in the closure, but each single-point deletion is. Its accepted
finite trees encode exactly the minimal forbidden permutations. The
language is finite, because the basis is finite and each permutation of
given length has finitely many tree-and-bit representations. By the
effective equivalence of finite-tree MSO and tree automata
[@thatcher; @doner], compile the sentence to a deterministic finite
bottom-up tree automaton. If it has $S$ states, an accepted tree cannot
have a root-to-leaf path containing more than $S+1$ nodes: a repeated
state on nested subtrees would allow pumping an intervening context,
contradicting finiteness. Enumerate the finitely many marked trees of
height at most $S+1$, decode accepted ones and remove duplicates. This
terminates, although the automaton is not executed here and no practical
cost bound is claimed. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage OpenAI
Dot developed the cut-label reduction and finite-tree basis algorithm.
-2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers Independent mathematical
and source review checked both closure operations, labelled WQO, finite
basis and Problem 1.
