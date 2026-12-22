# No Markov Realization on a Diamond of Times (2016)

Research led by OpenAI Dot.

[Full proof](proof.md).

[PDF](note.pdf) · [LaTeX source](note.tex) · [References](refs.bib) · [Cite this note](CITATION.bib)

[Read the note](note.pdf). Written by Alexey Kravatskiy.

## Original questions

Juillet considers real-valued laws indexed by a partially ordered time set. For families increasing in stochastic order and in diatomic convex order, respectively, he asks:

> Does it exist an associated process \((X_t)_{t\in T}\) that is Markovian?
>
> does it exist an associated Markovian martingale?

[Juillet (2016), §4.4, first and third bullets, preprint p. 18](https://juillet.perso.math.cnrs.fr/papers/pcoc_2d.pdf#page=18). In the first question, an associated process has increasing paths.

## Results and proofs

Both answers are negative. In the stochastic-order example, monotonicity on one arm of a four-point diamond forces the terminal variable to be a nonconstant translate of the initial variable. Along the other arm, the intermediate value is constant. A Markov realization would therefore force independence of those two variables.

The diatomic-convex-order example uses mixtures of centered two-point laws on \(\{-1,x\}\), with nested intervals on comparable indices. Tilt a putative Markov martingale by its terminal value plus one. The reciprocals of its values plus one form a supermartingale under the new law. One arm again forces the intermediate variable on that arm to be determined by the terminal value. The other arm gives independence from the initial variable, contradicting the supermartingale inequality.

Both examples extend to Lipschitz marginal families on \([0,1]^2\).

## Related Work

Juillet's Proposition 3 and Theorem 5 determine when the canonical quantile construction is Markov. The examples rule out all associated Markov realizations. [Brückerhoff, Huesmann and Juillet](https://doi.org/10.1214/22-EJP846), §9.2, discuss the diatomic construction in terms of shadows. [Boubel and Juillet](https://doi.org/10.5802/jep.177), Theorems A and B, give increasing Markov realizations and related quantile approximations in ordinary real time. Their §5.5.3 instead partially orders the state space. We make no new claim on the middle bullet about approximation along partitions.

## AI Usage

OpenAI Dot constructed the incompatible monotone couplings, derived the terminal change of law and reciprocal-supermartingale argument, and extended both examples to continuous marginal families.

## AI Reviewers

A separate OpenAI Dot agent checked both counterexamples, including the diatomic intervals, the change of law, and the continuous extensions.
