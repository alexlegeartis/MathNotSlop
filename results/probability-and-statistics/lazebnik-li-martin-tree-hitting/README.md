# Fastest Random Walks to a Tree’s Last Level (1998)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Read the note](note.pdf). Written by Alexey Kravatskiy.

## Original question

A simple random walk starts at the root of a height-\(h\) tree with \(m\) vertices at depth \(h\), and stops at that depth. With \(X\) the stopping time and \(k>1\) given by \(m=(k-1)^2 k^{h-3}\), the original authors conjectured:

> \(E[X]\geq \dfrac{k+1}{k-1}h+\dfrac{4-2k}{(k-1)^2},\) and this bound is achieved if and only if \(k\) is an integer.

[Lazebnik, Li and Martin (1998), Conjecture 3.1, preprint p. 6](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/02/tree.pdf#page=6).

## Result and proof

We prove the bound for all finite rooted trees in the polynomial formulation, \(h\ge3\). Equality holds precisely for the Lee tree, which exists exactly at integer \(k\). Unit current from the root to the last level equals the terminal hitting law on that level. Its entropy bounds the sum of effective resistances seen along a terminal path: the two convex functions in the entropy identity have supporting lines with the same slope at the Lee-tree values. The walk's mean time is bounded below by \(h\) plus twice that sum. Equality forces the resistances and child counts at each depth. The bound is strict when \(k\) is nonintegral; the exact optimizer in that case is not characterized.

## Related Work

The [1998 paper](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/02/tree.pdf) recounts Lee's result for spherically symmetric trees, treats height three, and discusses height four. It also refutes a separate conjecture about complete binary trees with a root-degree constraint. [Doyle and Snell](https://arxiv.org/abs/math/0001057) give the classical correspondence between stopped walks and electrical networks. The proof here uses that correspondence and the terminal entropy to bound arbitrary trees with the prescribed height and terminal level size.

## AI Usage

OpenAI Dot derived the entropy identity and the equal-slope argument, proved the equality characterization, and drafted the note.

## AI Reviewers

A separate OpenAI Dot agent checked the current identity, entropy bound, and equality characterization.
