# Proof and provenance

## Original question

> Paraphrase of the three Concluding Remarks (p. 7): h_n(0)=n; h_n decreases from its maximum at zero; compare its large-x behavior with the density of (Y/n)^n. The comparison glyph was not visually verified.

The complete mathematical proof is in note.tex. Three separately checkable mechanisms are:

1. Cauchy–Binet selects a k-column minor of an orthonormal projection having determinant at least binom(n,k)^(-1/2). Conditioning on independent exponential coordinates gives a uniform projected-density bound; small-ball integration in each complement dimension yields the product bound for the inverse volume of the first n−1 rows. This justifies continuity at zero and gives log h_n(0) ≤ −(n/2)log n+O(n). The determinant second moment and monotonicity give the matching lower order.
2. Given the sum of the final two exponential rows, their coordinatewise differences are independent centered uniforms. Alternation makes the determinant linear in this difference, so a mixture of folded symmetric unimodal densities is unimodal. Analyticity excludes flat nonzero intervals.
3. In the total-sum Gamma(N,1) factorization the normalized matrix is uniform on the simplex. Only normalized permutation matrices maximize absolute determinant. In a neighborhood of one minimum of g=|det P|^(-1/n), off-diagonal coordinates have a linear penalty and centered diagonal coordinates a quadratic penalty. Laplace scaling gives n^{-m} from the m=n(n−1) exponential directions and (2π)^(d/2)n^{-d}/sqrt(n) from the d=n−1 Gaussian directions. Multiplying the radial prefactor, n^N and n! equally contributing saddles leaves the stated exact constant. At n=2 it agrees with the density asymptotic of the absolute difference of two independent products of exponentials.

Primary source: https://www.academia.edu/129762172/The_distribution_of_random_determinants (full OCR, p7). Publisher: https://onlinelibrary.wiley.com/doi/abs/10.2307/3314819 . The shape transcribed in item 3 is (2n²−n−1)/2, consistent with preceding n2 and n3 parameters. The exact O/o comparison glyph could not be visually confirmed; the exact theorem above is valid independently of this uncertainty.

Priority: targeted author/title/semantic modern searches found the primary article and nearby different asymptotic determinant results, not an exact solution. The live Left to Solve complete solved export of 89,144 rows and current MathNotSlop catalogue SHA e5c4806 had no exact overlap. Earlier 1975 McGill thesis was located bibliographically but not read. No claim of absolute firstness.

AI review: independent root mathematical audit passed all three arguments on 25 December 2026. No numerical certificate needed.

## Related Work

Alagar's original order-two and order-three calculations and gamma factorization are credited. Searches of subsequent work through 25 December 2026 found adjacent large-order random-determinant laws but no exact counterpart to the fixed-order asymptotic or origin bound. The 1975 thesis remains an unchecked bibliographic antecedent; no absolute priority claim is made.
