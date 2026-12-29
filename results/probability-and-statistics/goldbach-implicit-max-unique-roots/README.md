# Universal Implicit Max-Infinite Divisibility (2016)

## Original question

Johannes Goldbach, [*A new approach to multivariate extreme value theory: f-implicit max-infinitely divisible distributions and f-implicit max-stable processes*](https://dspace.ub.uni-siegen.de/bitstream/ubsi/1040/1/Dissertation_Johannes_Goldbach.pdf#page=69), Universität Siegen dissertation (2016), Conjecture 2.4.1, p. 61. The separate uniqueness question appears on pp. 29 and 63.

## Result

Let \(f\) be a nonnegative measurable loss and \(\mu\) a vector law, with score CDF \(F\). For every \(n\ge1\), there exists a unique distribution whose \(f\)-implicit maximum among \(n\) iid samples has law \(\mu\). Its density is exactly the one proposed by Goldbach:
\[
g_n(x)=
\begin{cases}
\frac{F(f(x))^{1/n}-F(f(x)-)^{1/n}}{F(f(x))-F(f(x)-)},&F(f(x))>F(f(x)-),\\
\frac1n F(f(x))^{1/n-1},&F(f(x))=F(f(x)-)>0.
\end{cases}
\]
The proof accommodates arbitrary mixtures, singular continuous score laws, dense sets of atoms, and degenerate scores. It changes the scalar score CDF to \(F^{1/n}\) and preserves the conditional vector law along each score level. The same construction gives a convolution family, continuous in total variation for positive parameters, and a positive-rate compound-Poisson approximation with fixed zero-jump law in the original setting.

## Scope and related work

Conjecture 2.4.1 is proved in its full original scope. Goldbach already proved the formula in several specific subclasses and gave the general forward winner formula in Lemma 1.4.1; the latter implies uniqueness directly. One substantive original conjecture count, with uniqueness and approximation as companions. The literal zero-rate Poisson question is immediate from Definition 2.3.2. [Scheffler–Stoev](https://arxiv.org/abs/1411.4688v1) provided the implicit-extreme framework; [Rüschendorf (2009)](https://doi.org/10.1016/j.jspi.2009.05.030) describes the classical distributional transform. [Kremer (2021)](https://doi.org/10.1007/s10687-020-00388-x) answers a different stochastic-integral question. No absolute novelty claim.

## Files

- `note.tex`: manuscript.
- `refs.bib`: bibliography.
- `proof.md`: readable mathematical proof.

## AI Usage and Reviewers

OpenAI Dot developed and wrote the proof. A separate OpenAI Dot researcher independently audited all arguments, exact original sources and relevant prior work, and identified the immediate prior implication of uniqueness. No formal proof-assistant verification is claimed.
