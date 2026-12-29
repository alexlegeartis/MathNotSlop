# Negative Reachability Covariance in Logarithmically Sparse Random Orientations (2013)

## Original question

Sven Erick Alm, Svante Janson and Svante Linusson, [*First critical probability for a problem on random orientations in \(G(n,p)\)*, arXiv:1304.2016v1](https://arxiv.org/pdf/1304.2016v1#page=3), 2013, Open Problem 1.3, p. 3; published in [Electronic Journal of Probability 19 (2014), no. 69, pp. 1–14](https://doi.org/10.1214/EJP.v19-2725). The authors explicitly ask whether the covariance of two directed reachability events is negative when the edge probability has order \((\log n)/n\).

## Result

Let \(q=p/2\), with each unordered pair independently absent with probability \(1-p\) or oriented either way with probability \(q\). For distinct \(a,s,b\), define \(A=\{a\to s\}\) and \(B=\{s\to b\}\). For every fixed \(0<c<C<\infty\), uniformly for \(c(\log n)/n\le q\le C(\log n)/n\),
\[
\operatorname{Cov}(\mathbf 1_A,\mathbf 1_B)=-(1+o(1))\,nq^2(1-q)^{2n-2}.
\]
Thus the sign is negative throughout the logarithmic regime.

## Scope and related work

This answers the explicitly posed logarithmic-scale clause of Open Problem 1.3, not the second critical probability or the total number of zeros. The authors' [earlier fixed-\(p\) theorem and singleton-obstruction heuristic](https://arxiv.org/pdf/0906.0720v2#page=3) and their exact reachable-set recursions are credited. The new estimate controls the covariance of all nonsingleton configurations at the smaller cancellation scale. [Leander–Linusson (2015)](https://doi.org/10.7146/math.scand.a-21163) treat four distinct endpoints and [Narayanan (2016)](https://arxiv.org/abs/1609.01003v2) treats paths sharing a source. No absolute novelty claim.

## Files

- `note.tex`: manuscript.
- `refs.bib`: bibliography.
- `proof.md`: readable mathematical proof.

## AI Usage and Reviewers

OpenAI Dot developed the proof and wrote the note. A separate OpenAI Dot researcher independently audited the exact source, the uniform covariance estimates and their cancellation, and the related literature. No formal proof-assistant verification is claimed.
