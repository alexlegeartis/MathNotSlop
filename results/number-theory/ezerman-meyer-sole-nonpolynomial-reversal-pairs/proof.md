# Non-polynomial reversal pairs with neither factor palindromic (2012)

[Original Conjecture 4](https://arxiv.org/pdf/1210.7593v1#page=4); [published version](https://cs.uwaterloo.ca/journals/JIS/VOL18/Ezerman/eze3.pdf#page=5). The authors' seed is credited.

For positive decimal integer N, write its digit polynomial P_N(z)=Σ d_j z^j so N=P_N(10), d_j∈{0,...,9}, with no leading zero in the ordinary expansion. The reciprocal polynomial P_N^*(z)=z^{deg P_N}P_N(1/z) evaluated at ten equals decimal reversal of N. In the construction all numbers have nonzero leading and trailing digits, so no ambiguity from leading zeros or padded reversal arises.

Let t≥3 be any integer, and write T=10^t. Define the two polynomials
K(u)=1+u+u^3, L(u)=1+u^4+u^9.
Their supports have distinct pair sums: {0,1,3}, {4,5,7}, {9,10,12}, wholly disjoint. Thus KL has only coefficients 0 and 1, degree 12 and constant term 1.

Set
A=7 K(T), B=88 L(T).
Then
AB=616 K(T)L(T).
Since t≥3, all terms consist of disjoint digit blocks with no carry between blocks: the blocks are respectively 7 (width 1), 88 (width 2), 616 (width 3). The largest exponent in each of K,L,KL is present with nonzero coefficient, and so is exponent zero. Consequently the digit polynomials, with exact degrees as written, are
P_A(z)=7 K(z^t),
P_B(z)=(8+8z)L(z^t),
P_AB(z)=(6+z+6z²)(KL)(z^t).
No extra padding is used at the most significant end; exact degrees are 3t, 9t+1 and 12t+2. Reversing these polynomials reflects the support at the exact degree; for instance K(z^t)^*=K^*(z^t) and analogously for L and KL. Hence
REV(A)=7 K^*(T),
REV(B)=88 L^*(T),
REV(AB)=616 (KL)^*(T).
The seed blocks 7,88,616 are genuinely palindromic. The reciprocity identity (KL)^*=K^*L^* follows by their degrees adding. It gives REV(AB)=REV(A) REV(B).

But K^*(u)=1+u²+u³ differs from K, and L^*(u)=1+u^5+u^9 differs from L. Since the digit-polynomial representations of both original and reversed factors have all coefficients digits and unique supports, neither A nor B is palindromic. Moreover their units digits are 7 and 8, whose product 56 forces a decimal carry. Equivalently the constant coefficient of P_A(z)P_B(z) is 56>9. By Proposition 1's equivalent characterization they do not form a polynomial pair. This refutes the universal conjecture. As t increases, A is strictly increasing, so infinitely many counterexamples result.

For t=3 a direct numerical instance is
A=7000007007,
B=88000000000000088000000000088,
AB=616000616616000616000616616616000616616,
REV(A)=7007000007,
REV(B)=88000000000088000000000000088,
REV(AB)=616616000616616616000616000616616000616.
The two reversed factors multiply exactly to the last displayed number. The parametric proof, not a bounded numerical search, is the main result.

More generally, any known reversal pair (a,b) with nonzero leading and trailing digits in each of a,b,ab and a carry can be amplified by these same distinct-sum masks, using t≥max(decimal digit lengths of a,b,ab); the factors become nonpalindromic if their mask supports are nonsymmetric, irrespective of initial a,b being palindromic. Proof: P_A=P_a K(z^t), P_B=P_b L(z^t), P_AB=P_ab KL(z^t), and the seed's reversal equality transfers after evaluation of the reciprocal polynomials. Since widths are at most t and the zero and top mask terms are present, each digit polynomial has its exact degree given by the seed's degree plus the top mask exponent times t. The first and last nonzero blocks of each factor are equal copies of its seed, while interior support asymmetry forces nonpalindromicity. Since original coefficient multiplication has some coefficient >9, nonnegative multiplication by masks with constant term 1 preserves at least that coefficient >9. This refinement explains why the authors' seed suffices without any search for a different pair.


## Related Work

The seed $7\cdot88=616$ already appears in Table 1 of the published source. The contribution is the nonpalindromic digit-block amplification. Conjecture 11 is different; no answer to it is claimed. A targeted search through December 2026 found no exact same-scope refutation.

## AI Usage

OpenAI Dot developed the proof.

## AI Reviewers

 Independent OpenAI Dot reviewer PASS, including source, explicit integer example and targeted priority. No Lean or human certification claimed.
