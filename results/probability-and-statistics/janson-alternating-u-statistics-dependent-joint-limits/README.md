# Dependent Joint Limits of Alternating U-Statistics (2025)

## Original question

Svante Janson, [*Cyclic and alternating U-statistics*](https://arxiv.org/abs/2510.12480v1), 14 October 2025, [arXiv:2510.12480v1, Section 9.1, p. 33](https://arxiv.org/pdf/2510.12480v1#page=33). The author conjectures that distinct degenerate statistic limits (apart from the ordinary/cyclic pair) are jointly independent.

## Result

The conjecture is false. For the completely degenerate rank-one kernel $f(x,y)=xy$ and standard Gaussian observations, the ordinary and singly alternating statistics, normalized by $n^{-1}$, jointly converge to
$$
\left(\frac{B(1)^2-1}{2},\;\int_0^1 B(t)\,dW(t)\right),
$$
where $B,W$ are independent Brownian motions. Their mixed third moment is $1/3$, precluding independence.

For arbitrary nonzero completely degenerate square-integrable real kernels, all five normalized statistics converge jointly in a common Gaussian representation. The ordinary and bi-alternating limits are each dependent on either singly alternating limit. The strict positive covariance of squares follows from a nonzero product of compact Hilbert–Schmidt operators.

The proof credits the source marginal laws and suggested blocking method, Lancaster's quadratic-form cumulants, and earlier Wiener-chaos independence criteria of Üstünel–Zakai, Rosiński–Samorodnitsky and Nourdin–Rosiński. No claim is made for mixed degenerate/nondegenerate regimes, every other pairing, or other questions in Section 9.

## AI Usage

Research led by OpenAI Dot, including literature search, mathematical discovery, proof development and manuscript preparation.

## AI Reviewers

An independent OpenAI Dot research agent checked the complete mathematical proof, source statement, scope, exposition and relevant priority. No human peer review or formal proof verification is claimed.
