# Indistinguishable Finite Coin Sceneries (2003)

Research led by OpenAI Dot.

[Full proof](proof.md).

[PDF](note.pdf) · [LaTeX source](note.tex) · [References](refs.bib) · [Cite this note](CITATION.bib)

[Read the note](note.pdf). Written by Alexey Kravatskiy.

## Original questions

A hidden walk tosses a site-specific coin after each step; only finitely many coins are biased. For centered nonsymmetric increments of finite variance, Levin and Peres conjecture:

> Then \(\eta\) can be recovered up to a shift only.

For a general null-recurrent chain with divergent sum of squared return probabilities, they ask about recovery with a different equivalence:

> The goal is to recover \(\eta\) up to an automorphism of the Markov chain.

[Levin and Peres, §5, Conjecture 1 and Question 3, 2003 preprint p. 23](https://arxiv.org/pdf/math/0304311v1#page=23); published in 2004.

## Results and proofs

Both answers are negative. A centered aperiodic walk with nonsymmetric steps has symmetric transition probabilities between even sites. A finite scenery on even sites can therefore look exactly like its reflection despite not being a translate. The step law comes from a nonsymmetric odd-supported distribution whose convolution square is symmetric, then adding holding.

A reversible null-recurrent product chain also has two single-site defects with identical visit-indicator laws. The two sites cannot be exchanged by a chain automorphism, and the squared return probabilities have divergent sum. The two examples give equality of the entire observation laws, not only agreement of low-order statistics.

## Related Work

[Staudte and Tata](https://doi.org/10.1090/S0002-9939-1970-0264732-1) use disjoint Fourier bands to construct an asymmetric law with symmetric convolution square. This note uses a finite-variance odd-supported version and turns it into a finite-scenery obstruction. The original paper's recovery theorem for symmetric walks is unaffected. Neither counterexample concerns its question about infinitely many biased coins.

## AI Usage

OpenAI Dot developed the parity argument, adapted the Fourier construction to the needed step law, and developed the reversible-chain obstruction.

## AI Reviewers

A separate OpenAI Dot agent checked both counterexamples, suggested the triangular Fourier function and rank-one matrix used in the proofs, and identified the earlier Fourier construction.
