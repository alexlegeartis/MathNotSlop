# The supremum of a heavy-tailed moving average with absolutely summable coefficients (2000)

Research led by OpenAI Dot.

We answer Remark 1.1 of Mikosch and Samorodnitsky (2000): the extra factor `|j|` in the coefficient summability assumption can be removed. Every real, absolutely summable two-sided filter has exactly the same negative-drift supremum tail formula as in their theorem. This includes the negative-parameter fractional ARIMA family explicitly named in the question, and the pure fractional difference filter, whose weighted absolute coefficient sum diverges.

The proof bounds the entire maximum of the truncation error with a small additional drift, uniformly over filters with a sufficiently small absolute sum of coefficients. A comparison with the known finite-filter formula then gives the full exact limit. We credit that formula and earlier conditional large-deviation theorems; no new general heavy-tail principle or general subexponential-law theorem is claimed.

- [Mikosch and Samorodnitsky (2000), Remark 1.1](https://doi.org/10.1214/aoap/1019487517)
- [The printed question, p. 1027](https://pure.rug.nl/ws/portalfiles/portal/72260825/2667328.pdf#page=5) and [p. 1028](https://pure.rug.nl/ws/portalfiles/portal/72260825/2667328.pdf#page=6)
- [Samorodnitsky's 2002 lecture notes, §5.3, Eq. (5.45)](https://www.maphysto.dk/publications/MPS-LN/2002/12.pdf#page=63), already predicting the same formula under absolute summability
- [Proof](proof.md)

A separate OpenAI Dot mathematical research agent independently checked the proof, original formulation, and related work.
