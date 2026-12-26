# Proof

The original question is Vladimir Shevelev, arXiv:0801.0072v1, §14 item 1 (30 December 2007), repeated in INTEGERS 12 (2012) A1, §11 item 1.

Fix odd m≥5 and k=2^(m−1)+1. For n≥m+1, the ascent positions corresponding to these two binary bits are n−m and n−1. Allow both positions first: the permutation is decreasing within blocks of lengths n−m,m−1,1, with m binom(n,m) choices. Allow only the first: binom(n,m) choices. Allow only the second: n choices. Allow none: one choice. Inclusion–exclusion gives P_k(n)=(m−1)binom(n,m)−n+1, hence the identical polynomial in x. This also follows from the original Theorem 25.

Factor (m−1)(x−1)/m! to obtain the monic integer residual H_m(x)=x∏_{j=2}^{m−1}(x−j)−m(m−2)!. At 0, H_m is negative; at −1 its first product is m!/2, and the subtracted constant equals m!/(m−1). Thus H_m(−1)>0 for odd m≥5. A real root lies in (−1,0), and no rational root of a monic integer polynomial can be nonintegral. Therefore it is irrational. The root is unique in the interval by strict monotonicity of t∏(t+j) for t=−x∈(0,1).

For m=5: P17=(x−1)(x−5)(x³−4x²+6x+6)/30.

This settles one complete original conjecture by refutation. It does not answer the adjacent question about complete real-rootedness. The polynomial formula is old; the infinite irrational-root consequence is the contribution. Independent root review verified the exact primary statement and algebra.