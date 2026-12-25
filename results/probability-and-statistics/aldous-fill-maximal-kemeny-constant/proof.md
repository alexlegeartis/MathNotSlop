```markdown
# Proof map and verification

1. Commute time gives Kemeny's constant as a degree-weighted resistance sum divided by total degree. Replace resistance by distance to bound by the normalized Gutman index.
2. Disjoint high-degree neighborhood components have total intrinsic diameter O(sqrt(n)); contract them and expand weighted tree distances by cuts. Each cut contributes at most S²/8 for total clustered size S. The resulting maximum of (n−S)S²/8 is n³/54, with initial error O(n^{5/2}).
3. Near equality forces balanced, almost-complete clusters each of size n/3+o(n) and at distance n/3+o(n). Conversely, these density and separation conditions force enough singleton distance-layer cuts and resistance of order n/3 to achieve the limit.
4. Expand diameter-two dense cores to diameter-four neighborhoods. A shortest connecting path leaves r=o(n) other vertices, each of degree o(n). The path has degree mass O(n); the leftover error o(rn²) is absorbed by the lost corridor-length term −r(a+b)²/8. This upgrades the global error to O(n²).
5. Known barbell lower establishes matching asymptotic.

No computational proof is required.

Original key: aldous-fill-1994-op6.13-kemeny-maximal-asymptotic.
Attempt: probability-2026-12-25-part24:1.
Independent root mathematical and primary-source review passed 25 December 2026 (including O(n²) argument and stability iff).
Priority gate: actual main b06efd263d22840746224fdaf13dc124cda39472 713,025 chars only unrelated OP4.48 Kemeny mixing; complete official Left to Solve 88,933 solved rows exact/semantic zero. Modern searches identified the separate 2018 relaxation-time solution, 2019 barbell-family formula, 2021/22 explicit unresolved maximum, and 2023 stronger remainder conjecture. The 2026 polygonal-chain primary cites exact finite barbell extremality as conjecture. No absolute firstness assertion; exact finite extremality not claimed.

```

