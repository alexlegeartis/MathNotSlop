# A counterexample to Granville's monomial-matrix rank bound (1989)

## Exact historical statement
Guy (ed.), Western Number Theory Problems, December 17 and 20, 1989, Problem 89:11, p.10, https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1989.pdf#page=10 (visual primary check). Let M(X) be an m by n matrix, m>=n, entries X^{a_ij} with nonnegative integer a_ij, with every n by n submatrix determinant nonzero as a polynomial. If M(t) has rank <=n-1 for t complex, neither zero nor a root of unity, prove m<=2n. Source records Bombieri–Granville huge bound and Granville–van der Poorten bound m<=n^3/2 if t is not a unit. The nonnegative exponents explicitly allow zero, and there is no condition against a column whose exponent is constant across rows.

## Counterexample
Take n=5, m=12, t=(1+sqrt(5))/2. Let M(X) have the following exponent matrix:
```
5 3 0 1 6
1 5 3 0 6
4 2 4 1 6
0 5 3 1 6
3 1 5 0 6
2 4 1 4 6
2 1 5 2 6
2 2 1 5 6
4 3 3 2 6
1 4 4 2 6
2 3 4 3 6
1 2 2 5 6
```
All first-four exponent multisets are the four types {5,3,1,0}, {4,4,2,1}, {5,2,2,1}, {4,3,3,2}. Since t²=t+1, the sums of powers in all four cases equal 8t+5=t^6. Therefore M(t)(1,1,1,1,-1)^T=0, so rank at most 4. The number t>1 is neither zero nor a root of unity. It is an algebraic unit (monic polynomial t²−t−1); hence the counterexample does not contradict the separate stronger bound under the nonunit assumption.

Every 5 by 5 polynomial minor is nonzero: evaluate at X=2 and divide the final column by 64, obtaining an integer matrix R with last column 1. Its 792 row minors are all nonzero modulo 239. The product of all these minors modulo 239 is exactly 236, as can be checked by enumerating the five-row subsets and applying the Leibniz determinant formula over the integers. Independent Bareiss integer elimination also obtained minimum absolute determinant 4, maximum 164020, 402 positive and 390 negative, gcd 2.

The certificate checks a fixed finite collection of exact integers and requires no search or numerical assumptions. Since each evaluated minor of R is nonzero, the corresponding determinant of M(2) is 64 times a nonzero integer, so its determinant polynomial is not identically zero. Thus all required assumptions hold while m=12>2n=10. Full negative answer to the stated conjecture. No claim about the optimal upper bound or minimal counterexample size.


## AI usage and review
OpenAI Dot developed the matrix and exact arithmetic certificate. Independent AI mathematical review independently replayed every row minor modulo 239 and checked the four row power identities. No human peer review or Lean verification claimed.

