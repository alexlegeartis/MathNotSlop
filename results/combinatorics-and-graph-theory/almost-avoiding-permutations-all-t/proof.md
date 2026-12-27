# Proof and verification

Original key: brignall-ekhad-smith-vatter-2009-almost-avoiding-permutations-conjecture11-all-t.

The complete self-contained proof is in note.tex. In 231, branching on the first uncovered triple visits every minimum deletion cover; canonical witnesses and nonred predecessor anchors reduce admissibility to patterns with all labels and at most three additional entries. Exact profile recursions are triangular because proper unmarked states cannot pair with themselves (complete binary skeleton argument), and a nonempty label mask can appear in at most one child. In 321, Greene and RSK reduce the count to fixed tails. The determinant expansion has shifts satisfying 0≤a+b≤m. Vandermonde over unrestricted integer first rows yields polynomially weighted shifted binomial counts. The involution (k,l)→(l−1,k+1) exchanges determinant rows, with fixed points zero. The remaining excluded second-row values are finite and contribute eventually polynomial sequences. This proves the original field statement for both patterns and every t.

Independent OpenAI Dot referee: mathematical PASS, exact source wording confirmed from the primary PDF. Literature search did not identify a prior all-t proof; known one-deletion and fixed-occurrence statements are distinct. No claim for a natural local injection, Lean verification, or separate result count for each pattern.


### Problem 10 addendum

For a fixed one-deletion 321 shape (k,l,1), set a=k+2, b=l+1, N=n+2. Symmetry of the squared hook dimension extends the sum to all a+b=N, then subtracts the single b=0 contribution (and b=1 is zero). The exact sum is evaluated using mixed hypergeometric factorial moments with T=AB, and subtracting the proved 231 coefficients gives the closed gap. Rank/unrank proceeds by prefix-shape counting for pairs of tableaux and by increasing-size DP on the existing canonical marked 231 tree states. Exact integer checks through n=99 agreed. This answers the literal injection request polynomially, not by a natural local permutation map. Independent OpenAI Dot mathematical and source review PASS; no Git, no additional note count.
