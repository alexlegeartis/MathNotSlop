# Proof of the refutation

## Original question

> “We do not know the answer to the above question even when W(A) is assumed to be a polygon.” (2002, Question 4.16, p.22.)

## Original question

Given nonnegative connected-graph blocks \(A_1,\ldots,A_k\), Question 4.16
of Li–Tam–Wu (2002), [p. 22](https://ir.lib.nycu.edu.tw/bitstream/11536/28663/1/000176152200001.pdf#page=22),
asks whether \(\zeta W(\oplus A_i)=W(\oplus A_i)\), \(\zeta=e^{2\pi i/m}\),
implies a nonempty invariant subset of blocks whose convex hull covers all other
block ranges. The authors explicitly note that the polygonal case was open.

## Counterexample

For any \(m\ge2\), let \(P_q\) be a \(q\)-cycle permutation, \(J_q\) the
all-ones matrix, \(\eta=e^{\pi i/m}\), \(\zeta=\eta^2\) and
\(\cos(\pi/m)<r<1\). Put
\[
B=rP_{2m}+(1-r)J_{2m}/(2m),\qquad A=P_m\oplus B.
\]
Both are normal nonnegative doubly stochastic blocks; the first has connected
cycle graph and the second is strictly positive.
Fourier diagonalization gives spectra \(\{\zeta^j:0\le j<m\}\) and
\(\{1\}\cup\{r\eta^j:1\le j<2m\}\).
The numerical range of a normal matrix is the convex hull of its spectrum;
that of a direct sum is the convex hull of its block numerical ranges.
The omitted point \(r\eta^0=r\) is already in \(W(P_m)\) since \(0,1\in W(P_m)\).
Hence \(W(A)\) is the convex hull of a regular unit \(m\)-gon and radius-\(r\)
\(2m\)-gon, a rotation-invariant polygon.

However, \(1\) is the unique modulus-one point of \(W(B)\), so
\(\zeta W(B)\ne W(B)\). Only \(P_m\) can be selected in the proposed invariant
index set. Its range has maximal value \(\cos(\pi/m)\) for the real linear
functional \(z\mapsto\Re(e^{-\pi i/m}z)\), while \(r\eta\in W(B)\) gives the
strictly greater value \(r\). Thus the selection does not cover \(W(B)\).
This refutes the exact question for every \(m\ge2\).

## Finite algebraic test (companion)

For \(\theta=2\arctan t\), form the two Hermitian quadratic matrix polynomials
\(H_j(t)=(1+t^2)\Re(e^{i(\theta+j\alpha)}A)\), \(j=0,1\).
Their characteristic polynomials \(p_j(t,u)\) are monic in \(u\) and have
\(t\)-degree at most \(2n\).
The product \(Q\) of distinct monic irreducible factors of \(p_0p_1\)
has \(u\)-degree \(N\le2n\), \(t\)-degree \(D\le4n\).
Its discriminant is nonzero and of degree at most \((2N-2)D\).
On every complementary real interval the simple real roots of \(Q\)
are continuously ordered; their factor assignments cannot change.
Equality of the top roots of \(p_0,p_1\) thus stays constant on each
interval. Checking one parameter per interval (at most
\(16n^2-8n+1\) tests) suffices everywhere by continuity, including
the missing circle angle. This proves equality of rotated support functions.

## Related Work and scope

Tam–Yang (1999), DOI 10.1016/S0024-3795(99)00174-3, study connected-graph
weak symmetry. Li–Tam–Wu Example 4.15 has two individually invariant blocks
neither containing the other; the new positive block is not invariant and
is indispensable, settling Q4.16 rather than repeating Example 4.15.
The finite test is a companion only; no minimum order, general primitive
polygon characterization or absolute priority asserted.

## AI Usage and Reviewers

An OpenAI Dot research agent derived the all-order example and finite criterion;
a separate OpenAI Dot parent independently verified the source and proofs.
No human verification or formalization is claimed.
