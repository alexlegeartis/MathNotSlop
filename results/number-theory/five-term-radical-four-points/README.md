# The Five-Term Radical Bound on Curves of Degree at Most Fifteen

**Area:** Number theory  
**Problem:** For five nonzero integers with gcd one, sum zero and no proper vanishing subsum, is the maximum absolute value bounded by a constant times the radical of the product to the power $5+\varepsilon$?  
**Result:** The predicted bound holds on each fixed geometrically integral curve of degree at most 15 in the sum-zero hyperplane. The constant may depend on the curve. The full [Browkin–Brzeziński conjecture](https://doi.org/10.1090/S0025-5718-1994-1218341-2) remains open here.  
**Status:** Restricted proof via reduction to [truncated Vojta, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). The sharp geometric bound on three or four marked points is unconditional and computer-assisted.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact verification program](verify.cpp)

## Replay

Use GCC or Clang with C++17 and signed 128-bit integer support. No libraries beyond the standard library are required.

```sh
g++ -O3 -std=c++17 verify.cpp -o verify
./verify
```

Expected output:

```text
degree 6: 98280 subsets, 45990 primitive, no primitive five-term circuit
  incidence patterns: 37
degree 11: 103376, 103376
excluded after 1,2,3: 0 103375 1
  incidence patterns: 12
degree 12: 29180, 29180
excluded after 1,2,3: 0 29180 0
```

The program compares the complete sets of exponent matrices constructed by two different enumerations. The two matrix totals on each line must agree. It halts with an error on a mismatch or any unresolved determinant. The exclusion totals count the first test at which the modular gcd becomes constant with a protected leading coefficient. The proof explains why this excludes every complex cross ratio, not just points in a finite field.

[verify.cpp](verify.cpp) implements both exact enumerations described in the proof.
