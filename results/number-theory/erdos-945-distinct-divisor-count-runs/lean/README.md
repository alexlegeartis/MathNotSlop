# Lean verification: Erdős Problem 945 lower bound

[Endpoint.lean](Endpoint.lean) checks that, for every real constant c strictly between 0 and π²/3 and all sufficiently large real x, there is a consecutive block ending at or below x of length at least

    c log x / ((log log x)^3 log log log x),

with pairwise distinct numbers of divisors. This is the lower-bound theorem in the note, phrased in terms of actual blocks. The polylogarithmic upper-bound question is separate.

The endpoint takes only two named results from the literature:

- **Prime number theorem**, in the equivalent limit forms π(t) log t/t → 1 and θ(t)/t → 1. Here π(t) counts primes at most t and θ(t) sums their natural logarithms. See [DLMF §27.2](https://dlmf.nist.gov/27.2#i) and [§25.16](https://dlmf.nist.gov/25.16#i); the weighted form drops the higher prime powers from Chebyshev’s ψ.
- **Hardy–Ramanujan asymptotic for odd-prime partitions**, as stated by [Mutafchiev (2015), §1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p40/pdf/#page=2): log Q(S) ∼ 2π√(S/(3 log S)), with repetitions allowed and no ordering of parts. The Lean input uses Mathlib's integer partitions filtered to odd-prime parts.

Lean verifies the dictionary and greedy choice, allocation of distinct fresh primes, Chinese remainder construction, square-divisor sieve, and odd-part calculation for divisor counts. It also checks the asymptotic choice of partition size and prime cutoff, the modulus bound, and inversion at the constant π²/3. The finite sieve uses a cutoff of 11kM and an explicit bad-translate fraction 69/400. No custom axiom, sorry, or native evaluator is used.

To replay, use Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and run `lake env python3 verify.py` from this folder. The script compiles into a fresh temporary directory and checks the endpoint's axiom inventory.
