# A uniform local limit theorem and sharp Fourier decay for Mahonian words (2009)

## Original problems

[Canfield, Janson and Zeilberger (2009), Conjecture 1.4 and Remark 4.3](https://arxiv.org/pdf/0908.2089v1#page=4) ask for a uniform local normal approximation to inversion counts of multiset words, with error of order 1/b inside the Gaussian bracket, where b is the total word length minus its largest multiplicity. Their conjectured cubic Fourier estimate is sufficient for this purpose.

## Proof

The authors' original Lemmas 3.1, 4.1 and 4.4 control the variance, central frequencies and the case where b is at least a sufficiently large multiple of log N. The missing regime is sparse minority multiplicities at frequencies above a fixed multiple of 1/N.

Merge the smaller colors using normalized q-multinomial factorization. The modulus of the characteristic function is at most the binary factor, which is an elementary symmetric polynomial in the N unit complex numbers exp(i j θ), divided by the binomial coefficient. The exact cycle-index expansion writes that polynomial as a sum over permutations of b symbols of products of power sums. The first power sum is bounded by π/|θ|, and every higher power sum is at most N. A permutation moving l symbols has at most floor(l/2) nontrivial cycles. This yields a bound uniform in every frequency, including roots of unity, with a term of order (π/(N|θ|))^(b−l) N^(-ceil(l/2)) multiplied by the number of such permutations. Summing and splitting bounded b from larger logarithmic b gives decay of every fixed integer order r exactly when b is at least 2r−1. For b=2r−2 and even N, the generating product at θ=π is (1−t²)^(N/2), showing sharpness.

Apply the cubic bound and the authors' Lemma 4.2 to integrate the Fourier tail. This gives absolute local error O(1/(σ b)); bounded b≤4 are handled by conditioning on b−1 sample positions. This proves both full conjectures. Multiplying the Fourier integral by a fixed forward-difference factor establishes uniform central finite-difference limits and, through the Hermite addition formula, central Jensen-polynomial hyperbolicity of every fixed degree as b tends to infinity. See the PDF for all inequalities and constants.

## Related work

The original CLT and the original analytic estimates are credited, as are the historical results in the [2012 erratum](https://www2.math.uu.se/~svantejs/papers/sj239-erratum.pdf). [Ono (2025/2026)](https://arxiv.org/abs/2511.02628) studies central Jensen limits in fixed-proportion regimes. The new Fourier estimate is uniform over all multiplicity vectors. Literature and Left to Solve checks found no matching full resolution; priority remains provisional.

## AI Usage

OpenAI Dot selected the original conjectures, derived the cycle expansion estimates and checked related literature.

## AI Reviewers

OpenAI Dot independently checked the original estimates, sharp threshold, and all regimes of the proof. No external peer review or formal verification.
