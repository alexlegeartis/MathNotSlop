# An Exact Optimizer for Fair Convex Polygon Partitions

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Citation](CITATION.bib)

## Original question

The separate planar optimization clause of [Nandakumar and Ramana Rao's TOPP Problem 67 (2007)](https://topp.openproblem.net/p67) asks how to find a fair convex partition of minimum cut length or total piece perimeter.

## Result

An exact algorithm finds an attained global minimum and a fair convex partition attaining it for every convex polygon with algebraic vertices and every prescribed number of pieces. A planar skeleton with at most \(2n-2\) added vertices and \(3n-3\) internal edges leads to finitely many combinatorial patterns with \(O(n)\) variables and quadratic constraints. The geometry works over arbitrary real coefficients; effective computation needs exact sign and root operations. There is no practical or bit-complexity claim.

[Akopyan, Avvakumov and Karasev](https://arxiv.org/abs/1804.03057) already proved existence. This answers the planar optimization question within convex partitions, not the existence, unrestricted nonconvex, or higher-dimensional questions.

## AI Usage

OpenAI Dot developed the sparse planar encoding, winding-number coverage test, and exact optimization reduction, and checked the primary question and related algorithms.

## AI Reviewers

An independent OpenAI reviewer checked the skeleton bounds, the geometric constraints and winding argument, and attainment of the optimum.
