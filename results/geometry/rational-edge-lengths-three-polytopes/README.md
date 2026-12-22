# Rational Edge Lengths of Convex Three-Polytopes (1995)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note](note.pdf) · [TeX](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)

## Original questions

A convex polytope can have many realizations with the same face incidences. The question is whether its Euclidean edge lengths can all be made rational without changing the incidences.

> Does every 3-polytope have a realization with rational edge-lengths?

[Günter M. Ziegler, *Lectures on Polytopes*, Exercise 4.18*, p. 123 (1995)](https://ebooks.karbust.me/Mathematics/Gu%C4%99nter%20M.%20Ziegler%20-%20Lectures%20on%20Polytopes%20%281995%29%20%5B978-1-4613-8431-1%5D.pdf#page=138).

> For fixed P are the realizations of P with rational edge lengths dense in the set of all realizations?

[Jürgen Richter-Gebert, *Realization Spaces of Polytopes*, Problem 17.5.2, p. 176 (1996)](https://science-to-touch.com/Articles/jrg/19_RealizationSpaces.pdf#page=186), following the existence question in Problem 17.5.1.

## Result and proof

Rational-edge-length realizations are dense for every combinatorial type of convex three-dimensional polytope, in the topology of labeled vertex-coordinate convergence.

Take a nonempty open subset of the convex realization space. Generic infinitesimal rigidity gives a first-order rigid realization in that subset. At that realization the edge-length map is a submersion: the manifold has dimension |E| + 6, and the differential has exactly the six infinitesimal Euclidean motions in its kernel. The rigidity-matrix edge rows differentiate half-squared lengths, which differ from the ordinary length differential by nonzero row factors. The image of the open subset therefore contains a neighborhood in the Euclidean space of ordinary edge lengths. Choose a rational vector in that neighborhood and take its preimage.

Scaling to clear denominators gives integer edge lengths. This does not claim both rational edge lengths and rational vertex coordinates (Richter-Gebert's separate Problem 17.5.3).

## Related Work

[Sun (2011), Theorem 12 and the final paragraph of Section 4](https://cccg.ca/proceedings/2011/papers/paper20.pdf#page=4) treat the simplicial case of Ziegler's question. [Adrian-Himmelmann, Schulze, and Winter (2025 preprint; 2026 journal), Theorem 1.2, Remark 5.4, and Section 6.2](https://arxiv.org/pdf/2505.00874) provide generic rigidity with face coplanarity. [Adrian-Himmelmann, Winter, and Zhang (2026), Proposition 5.3 and Corollary 5.4](https://arxiv.org/pdf/2607.09252v1#page=12) give the local edge-length perturbation statement. The note deduces the solution from these results; it does not prove a new rigidity theorem.

## AI Usage

OpenAI Dot traced the original questions, identified the application of the rigidity and perturbation theorems, and wrote the rational-length density proof. It used no computer-assisted proof or formal proof checker.

## AI Reviewers

A separate OpenAI Dot agent checked the historical scope, density of generic convex realizations, and passage from the local submersion to rational ordinary edge lengths.
