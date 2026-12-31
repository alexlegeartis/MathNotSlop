# Extremal simplicial complexes for every parameter (2008)

Research led by OpenAI Dot.

First published 22 December 2026; revised 31 December 2026.

## The question and its classical antecedent

A pure $(n-1)$-dimensional simplicial complex is *$(n,k)$-extremal* if any two distinct facets meet in at most $k$ vertices and, for each facet $F$ and each $k$-element subset $G\subseteq F$, some other facet $F'$ satisfies $F\cap F'=G$. Nill and Vorwerk give examples for $k=n-1$ and for $k=1$ and ask:

> For which $1\le n$ and $k\le n-1$ does some $(n,k)$-extremal simplicial complex $\Delta$ exist?

[Benjamin Nill and Kathrin Vorwerk (2008), Definition 5.4 and Question 5.7, pp. 224–225; Examples 5.8–5.9, pp. 225–226](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/75/71/300#page=13).

The answer is a direct consequence of classical orthogonal arrays. Indeed, an array with $n$ columns and $q\ge2$ symbols has strength $k+1$ and index one if every pattern on any $k+1$ specified columns occurs in exactly one row. Distinct rows then agree on at most $k$ columns. Given a row and $k$ specified columns, there are exactly $q$ rows having the prescribed entries there, so any other one of these rows agrees exactly on those $k$ columns. Regard each row as a facet whose vertices are its column–symbol pairs. This gives both extremality conditions. [Bush (1952), Section 3](https://doi.org/10.1214/aoms/1177729387) constructed index-one arrays over finite fields using polynomials; the same evaluation construction is also associated with [Reed and Solomon (1960)](https://doi.org/10.1137/0108018). For completeness we give a direct proof in the terminology of the simplicial-complex question.

## The evaluation complex

**Theorem.** For every $n\ge1$ and $0\le k<n$ there is a finite $(n,k)$-extremal simplicial complex. For every prime power $q\ge n$, one such complex has $nq$ vertices and $q^{k+1}$ facets.

*Proof.* Choose distinct $a_1,\ldots,a_n$ in the finite field $\mathbb F_q$. For each polynomial $f\in\mathbb F_q[X]$ of degree at most $k$, including zero, set

$$
F_f=\{(i,f(a_i)):1\le i\le n\}.
$$

Let the vertex set be $\{1,\ldots,n\}\times\mathbb F_q$ and let $\Delta$ consist of all subsets of the sets $F_f$. Constant polynomials show that every vertex occurs. Each $F_f$ has $n$ elements; since all these sets have the same size, they are precisely the facets of $\Delta$. Thus $\Delta$ is a simplicial complex of pure dimension $n-1$.

For two distinct polynomials $f,h$, their nonzero difference has at most $k$ roots. Because the $a_i$ are distinct, this shows $|F_f\cap F_h|\le k<n$. In particular the facets are distinct. The $k+1$ coefficients of $f$ vary independently in $\mathbb F_q$, so there are exactly $q^{k+1}$ facets. There are exactly $nq$ vertices.

Now take any $k$-element subset $G$ of $F_f$ and let $I$ be the set of its first coordinates. Define

$$
h(X)=f(X)+\prod_{i\in I}(X-a_i),
$$

where the empty product is $1$. The product is nonzero and has degree $k$, so $h$ is distinct from $f$ and has degree at most $k$. Its values agree with those of $f$ exactly on the coordinates indexed by $I$. Consequently $F_f\cap F_h=G$, as required. This includes $k=0$. Taking any prime $q\ge n$ establishes existence for every pair of parameters, including $(n,k)=(1,0)$. □

This application of the classical array construction does not assert a new theorem in design theory or a solution to the separate Stanley-depth questions in Nill and Vorwerk's paper.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a5a41e9e84995e867ce5c8d432743648f2350674/results/combinatorics-and-graph-theory/nill-vorwerk-extremal-complexes/lean) verifies the actual finite simplicial complex, its maximal faces, both extremality properties and both cardinalities, for all the stated parameters, without external theorem premises. The required polynomial and finite-field theorems are provided by Mathlib. See [Lean verification](lean/README.md).

## AI Usage

OpenAI Dot identified the source question, applied the classical array construction and prepared the exposition and formalization.

## AI Reviewers

Separate AI reviewers checked the source question and the mathematical argument, including the empty-product case; independent replay verified all five formal modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/nill-vorwerk-extremal-complexes/note.pdf) used the same construction but did not credit Bush's earlier work. This revision adds that attribution, explains why index-one arrays give the requested complexes, makes both counts explicit and records the formal verification. The theorem is unchanged.

## References

- K. A. Bush. Orthogonal arrays of index unity. *The Annals of Mathematical Statistics*, 23(3):426–434, 1952. [DOI:10.1214/aoms/1177729387](https://doi.org/10.1214/aoms/1177729387).
- Benjamin Nill and Kathrin Vorwerk. [Stanley's conjecture, cover depth and extremal simplicial complexes](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/75). *Le Matematiche*, 63(2):213–228, 2008.
- Irving S. Reed and Gustave Solomon. Polynomial codes over certain finite fields. *Journal of the Society for Industrial and Applied Mathematics*, 8(2):300–304, 1960. [DOI:10.1137/0108018](https://doi.org/10.1137/0108018).
