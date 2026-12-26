# Goldbach representations and thin sequences in the Hawkins random sieve (2000–2008)

[Primary 2000 question](https://chance.dartmouth.edu/chance_news/recent_news/chance_news_9.08.html) · [Rivoal 2008 §4 p. 808](https://numdam.org/item/10.5802/jtnb.651.pdf#page=11)

## Column-filtration proof

Use independent coins U_{h,j}, 2 ≤ h < j, each with success probability 1−1/h. Set I_2=1 and I_j=1 precisely if every coin from an earlier surviving h succeeds. Reveal columns in increasing j, with filtration F_j. Then E[I_j | F_{j−1}]=Q_{j−1}, where Q_j=prod_{h≤j:I_h=1}(1−1/h). The published Hawkins PNT and Mertens theorem (Neudecker–Williams 1974 Eq. (11), also surveyed by Rivoal 2008) imply almost surely Π(x)~x/log x and Q_j~1/log j.

For fixed N, the unordered distinct pair count R_N=Σ_{N/2<j≤N−2}I_{N−j} I_j has compensator S_N=Σ I_{N−j}Q_{j−1}, because I_{N−j} is F_{j−1}-measurable. Azuma–Hoeffding bounds P(|R_N−S_N|>N^{2/3})≤2exp(−N^{1/3}/2). Borel–Cantelli over all N gives R_N−S_N=O(N^{2/3}) almost surely. Uniform Q_{j−1}~1/log N in the upper half yields S_N~N/(2log²N) by the PNT. Thus R_N has the same asymptotic, for every integer N, proving the eventual Goldbach question.

## Thin sequences

Fix increasing deterministic t_n≥3. Put c_n=1/log t_n and A_n=Σ_{k≤n}c_k. If A_n diverges, use weighted martingale increments (I_{t_n}−Q_{t_n−1})/A_n at column j=t_n, zero elsewhere. Predictable variance sum ≤Σ Q_{t_n−1}/A_n² is finite almost surely by Q~c and c_n/A_n²≤1/A_{n−1}−1/A_n for n≥2. Predictably truncate before cumulative variance exceeds K; the truncated martingale has bounded second moment K and converges almost surely. Union over integer K for which no truncation occurs yields convergence of the original series. Kronecker's lemma gives Σ(I−Q)=o(A_n); ΣQ~A_n, so ΣI~A_n. If A_n converges, ΣQ is finite almost surely and conditional Borel–Cantelli gives finitely many hits.

Polynomial P(n) of degree d≥2, positive leading coefficient a, is eventually increasing with log P(n)~d log n. The count through argument X is asymptotic to X/(d log X), and the distinct positive values at most x have count asymptotic to a^{-1/d}x^{1/d}/log x. For t_n=a^n+b (fixed integers a≥2 and b), log t_n~n log a, giving count through exponent X asymptotic to log X/log a and count at most x asymptotic to log log x/log a. All these assertions hold almost surely simultaneously by countability.

The historical reward pertains only to eventual even Goldbach in the random sieve; its current availability is unconfirmed. No claim concerns true primes. A separate AI reviewer checked the additive and polynomial proof; no human or Lean certification is claimed.

