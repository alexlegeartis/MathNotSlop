# A Free-Group Functor Without a Sequential Fan over a Convergent Sequence (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Taras Banakh, Dušan Repovš and Lyubomyr Zdomskyy, [*Fréchet–Urysohn fans in free topological groups*](https://arxiv.org/abs/0803.4117v1), [arXiv:0803.4117v1, Problem 3, p. 2](https://arxiv.org/pdf/0803.4117v1#page=2), dated 28 March 2008; *Journal of Pure and Applied Algebra* **212** (2008), 2105–2114, [DOI](https://doi.org/10.1016/j.jpaa.2007.12.006), ask:

> Does $FX$ contain a copy of $S_\omega$ if $X$ contains a non-trivial convergent sequence?

Here $(F,i)$ is their functor of a free topological group, defined on a full subcategory $\mathcal T$ of topological spaces containing $I=[0,1]$ as an object, and $X$ is an object of $\mathcal T$. By their definition, $F$ is covariant into topological groups and continuous homomorphisms, with natural topological embeddings $i_X:X\to F(X)$. Minimality means that the elements $i_X(x)$ generate $F(X)$ algebraically. There is no requirement of a Markov universal property. The authors note the affirmative Markov case and give a negative example on the restricted category of zero-dimensional compacta that does not contain $I$. We retain the entire full Tychonoff category and even minimality.

## Result and scope

A minimal functor from the full category of Tychonoff spaces to Hausdorff topological groups, with natural topological embeddings, can take a nontrivial convergent sequence to a metrizable group. In particular that group contains no Fréchet–Urysohn fan. This answers Problem 3 of Banakh, Repovš and Zdomskyy (2008), even with the interval in the ground category. The construction uses a Boolean group of finite subsets and tests against initial-segment step functions; cancellation bounds all even sums from a sufficiently small tail independently of the number of summands.

The full category and minimality matter; a topology defined using all maps into the step-function group would not have the same neighborhood base. The proof credits the known Hartman–Mycielski construction, restricted-category embeddings, Boolean direct-sum topology, relatively free group objects, and metric-space functors. No claim is made for the Markov free group or metrizability over the interval.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the construction and proof, checked the original question and related literature, and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher checked the complete construction and proof, its correspondence to Problem 3, related literature and citation scope.
