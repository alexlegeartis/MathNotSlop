# Sharp exceptional-set dimension at polynomial growth (2009)

[Original Baker question, WCN009:12(2), p. 5](https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-2009.pdf#page=5)

## Theorem

For each p>1, among strictly increasing integer sequences a_n=O(n^p), the largest possible Hausdorff dimension of parameters x whose fractional parts {a_n x} omit the fixed interval (1/3,2/3) equals 1−1/p.

The upper bound is classical for the larger nonuniform exceptional set. A direct proof uses a nonnegative function supported in the omitted interval, approximated uniformly by a fixed-degree trigonometric polynomial with positive mean. The centered sum S_N over a_n x has magnitude at least cN on the exceptional set, L² norm squared O(N) by bounded Fourier multiplicity (distinct a_n), and derivative O(N max a_n). Partition into cells of length comparable to (max a_n)^−1. Every cell containing an exceptional point has |S_N|≥cN/2 throughout, so the total length is O(1/N). Their s-dimensional cost is O((max a_n)^{1−s}/N), tending to zero when s>1−1/p.

## Sharp construction

Let θ=1/p. Partition binary exponents starting at zero into consecutive blocks of lengths L_k=k²+L0, endpoints B_k. Choose as generator exponents G the first s_k=ceil(θL_k) positions of each block. Let a_n enumerate all nonempty finite sums of distinct generator powers 2^j. Each first m exponents contains at least θm generators: within a block the count in l positions is min(l,s_k)≥θl. Thus the number of subset sums below 2^m, including zero, is at least 2^{θm}. Taking m=ceil(p log₂(n+1)) gives a_n<2^m≤2(n+1)^p.

Let b_k=ceil(2log₂(k+1))+4 and choose L0 so s_k+b_k≤L_k for every k. Take K to consist of binary expansions with zeros in the first s_k+b_k positions of the digit block indexed by exponents j+1, and all other digits free. If j is a generator exponent in block k, write e_k=B_{k−1}+s_k. Then {2^jx}≤2^{−(e_k+b_k−j)} for x∈K. Summing over the block gives <2^{−b_k}, and summing over k gives <1/4. Every finite sum of distinct generator powers therefore has fractional part <1/4; no wrapping can occur. Consequently K is contained in the exceptional set for (1/3,2/3).

The free-digit set has ordinary density 1−θ, since the total forced length through endpoint B_k is θB_k+O(k log k) and intermediate errors are O(L_k)=o(B_k). Choose free bits independently and uniformly. Each dyadic interval of length 2^{-m} has mass ≤2^{-F(m)}, where F(m)/m→1−θ. Arbitrary intervals of comparable length meet at most two such cells; the mass distribution principle yields dimension at least 1−θ. The classical upper bound gives equality.

This adapts the binary IP-set construction of Berend–Boshernitzan–Kolesnik–Kumar (2024), whose published block endpoint conditions instead allow superpolynomial growth. Earlier upper bound and Ruzsa's sharp nonuniformity result are credited (the latter described in BBKK 2024; original paper not directly available). Baker's 2011 ratio-growth result has different assumptions. The first 2009 question follows from classical upper bounds when distinct terms and growth for every p>1 are intended; without distinctness it is false. Only the second question is counted here.

**AI Usage:** Research led by OpenAI Dot. **AI Reviewers:** A separate OpenAI Dot mathematical reviewer independently checked the argument. No human or Lean verification is claimed.
