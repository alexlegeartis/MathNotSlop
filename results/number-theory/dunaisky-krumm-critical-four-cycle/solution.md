# Infinitely many realizations of three rational portraits with a critical four-cycle (2024)

## Theorem

Each of I1, I2 and I3 in Figure 3 of [Dunaisky and Krumm](https://arxiv.org/pdf/2404.00731#page=19) occurs as the **entire** rational preperiodic graph of infinitely many rational conjugacy classes in their family of quadratic rational maps with a critical four-cycle. This removes both assumptions from their Proposition 5.5(b). It does not claim that their five listed portraits exhaust the family.

## Proof

Set \(a=t+t^2-t^3\), \(b=-t^2\), \(d=(t-1)^2(t+1)\) and \(f_t(x)=(ax+b)/(dx^2+ax+b)\). The marked critical four-cycle and its other immediate preimages are the base graph I1. For I2 add both poles, which give the parents of infinity. For I3 add the two roots of \((t-1)x^2+(2-t^2)x-t\) and their other preimages. The extra roots are rational on the degree-two covers described below.

Take centers \(t=2,-11/3,3/2\). At the first two centers, modulo 5, the only cycles are \(0,1,2,3\) and \(0,1,3,\infty\), respectively. At the third center, modulo 7, the critical cycle is \(0,1,5,6\), and the only other cycle is the fixed point 2 with multiplier 6. The good-reduction period theorem (Silverman, Theorems 2.21 and 2.28) confines rational periods to 4 in the first two open neighborhoods and to 1, 2, 4 in the third. The four-cycle is the unique rational one in each case since its residue multiplier is zero, giving a simple lift in each of its four disks. The degree-two factor already accounts for all period-two points in the third case.

The [local tests](note.pdf) check preimages of the marked leaves, and where needed the fixed-point equation. For each test, the polynomial has unit leading coefficient and no root modulo its indicated prime; this persists in a neighborhood of the marked parameter and roots. Every other vertex is already accounted for by degree. Since every rational preperiodic point has a forward path to a periodic point, the marked graph is the entire graph.

The I1 parameter set contains an integer arithmetic progression. On the I2 and I3 covers the normalized discriminants give respectively
\[
y^2=t^4+2t^3-5t^2-2t+5,\qquad y^2=t^4-4t+4.
\]
Both have two rational points at infinity. At good primes 5 and 7 their numbers of points are \((9,7)\) and \((8,9)\) respectively, by direct finite-field counting. Prime-to-\(p\) torsion injects under reduction, so both torsion groups are trivial. With one infinity chosen as identity, the other has infinite order. Each center lifts to a rational point of the corresponding cover. Translating multiples of a suitable nonzero multiple of a point of infinite order by that lift supplies infinitely many rational points within the required open neighborhoods at all the finitely many primes. The projections have finite fibers, and Proposition 2.8 of Dunaisky and Krumm identifies distinct parameters with distinct classes.

## Related Work

[Dunaisky and Krumm, Proposition 5.5(a)](https://arxiv.org/pdf/2404.00731#page=20) already establish finiteness for F1 and F2. For I1–I3 their Theorem 1.2 and Proposition 5.5(b), published in 2025, instead assume global exclusions of longer periods and additional rational points on three curves. The argument above avoids both assumptions by working in local neighborhoods on the parameter line and on the two positive-rank covers. [Bilgili and Sadek, v4 (2026)](https://arxiv.org/abs/2603.06203v4) concern the separate nonabelian-automorphism family, in which rational periods at least four are excluded.

## AI Usage and Review

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the proof and exact arithmetic certificate. A separate OpenAI Dot review checked the mathematical argument and independently repeated the residue-field calculations.
