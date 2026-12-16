# Infinitely many realizations of six rational portraits with a critical two-cycle (2015)

**Full classification.** The [2-adic proof of Conjecture 1 (PDF)](full-classification.pdf) rules out periods greater than two, so the classification into thirteen portraits and the sharp bound of nine vertices are unconditional. [LaTeX source](full-classification.tex).

## Theorem

Each of R2P1, R2P2, R2P3, R2P5, R2P6 and R2P7 in Table 5.2 of [Canci and Vishkautsan](https://arxiv.org/pdf/1510.04726v2#page=2) is the **entire** rational preperiodic graph of infinitely many rational conjugacy classes of quadratic rational maps. This answers Question 2. Their Proposition 3.7 already handles the omitted portrait R2P4, which occurs in just one conjugacy class.

## Proof

Write the map as \(f_t(z)=(Az+B)/(Dz^2)\). Use the following parameters \(t=t_0+Mn\) for every positive integer \(n\):

| Portrait | \(A,B,D\) | \(t_0\) | \(M\) | Primes bounding periods |
|---|---|---:|---:|---|
| R2P1 | \(1,1,t\) | \(1\) | 105 | 7 |
| R2P2 | \(t,1,t+1\) | \(-1/2\) | 105 | 5, 7 |
| R2P3 | \(-t,-1,t(t+1)\) | \(-3/2\) | 35 | 5 |
| R2P5 | \(-t^2,-t,(t+1)(t^2+t+1)\) | \(1\) | 35 | 5 |
| R2P6 | \(t^2+1,-t,t^2-t+1\) | \(2\) | 455 | 5, 7 |
| R2P7 | \(t^2+t+1,-t(t+1),1\) | \(2\) | 35 | 5 |

For every listed progression \(t>2\). Direct substitution gives the marked graphs in the [article's tables](note.pdf); the marked sections are pairwise distinct by the displayed inequalities there. The critical cycle is \(0\leftrightarrow\infty\).

At each prime in the last column the reduction is good and equals that at \(t_0\). A rational point can have period \(m\) or \(m\) times the order of the nonzero reduced multiplier, where \(m\) is its reduced period (Silverman, *The Arithmetic of Dynamical Systems*, Theorems 2.21 and 2.28, applied over the unramified field \(\mathbb Q_p\), \(p\ge5\)). Direct enumeration gives \(1,2\) for R2P1 and R2P7, only \(2\) for R2P3 and R2P5, and the intersection of \(\{1,2,4\}\) and \(\{1,2,3\}\) for R2P2 and R2P6. The marked two-cycle exhausts points of exact period two by the degree of the dynatomic polynomial.

For fixed points, divide \(Dz^3-Az-B\) by the marked fixed linear factors. For each marked finite nonzero vertex \(w\) with no marked parent, test \(Dwz^2-Az-B\). In each case the [exact replay](verify.py) gives a residue polynomial with no root and nonzero leading coefficient at a prime dividing \(M\), so there is no rational projective root. Vertices with two marked parents have no more by degree. The preimages of \(\infty\) and \(0\) are explicitly \(\{0\}\) and \(\{\infty,-B/A\}\), respectively. This accounts for every parent and every periodic point, so the entire rational graph is marked.

A rational conjugacy must preserve the unique two-cycle and its unique critical member. It is therefore a scaling, and it preserves \(A^3/(DB^2)\). This rational function of \(t\) is nonconstant for every row, so each progression gives infinitely many classes.

## Related Work

[Faber, Theorem 1.1](https://arxiv.org/abs/1305.0216) treats six of Poonen’s portraits for quadratic polynomials using bad reduction and the product formula. [Canci and Vishkautsan, §3 and Corollary 3.11](https://arxiv.org/abs/1510.04726v2) give the marked parametrizations, which ensure containment, and prove exact recurrence of three portraits under their conjectural classification. The local tests here certify exact recurrence for all six without that assumption.

[Dunaisky and Krumm, Theorem 1.3(c,d), published 2025](https://doi.org/10.1016/j.jnt.2024.12.008) extend the analysis to critical points whose field of definition is not prescribed; their classification in the trivial-automorphism case inherits assumptions from Canci and Vishkautsan. [Bulut §4.2, deposited 2025](https://research.sabanciuniv.edu/id/eprint/51772/) still records the exact recurrence question. [Bilgili and Sadek, Theorems 1.1–1.2, v4 (2026)](https://arxiv.org/abs/2603.06203v4) classify a different family, with nonabelian automorphism group.

## AI Usage and Review

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the proof and verification script. A separate OpenAI Dot review checked the mathematical argument and independently repeated the residue-field calculations.
