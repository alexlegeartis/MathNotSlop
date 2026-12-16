# Perfect powers among sums of three distinct factorials with indices above one (1988)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

For integers \(n>m>\ell>1\), there are exactly three perfect powers \(n!+m!+\ell!\):
\[
4!+3!+2!=2^5,\qquad 5!+3!+2!=2^7,\qquad 7!+5!+4!=72^2.
\]
The exclusion of \(1!\), distinct indices, and exactly three terms are essential to the stated scope. This does not classify powerful values and does not resolve Erdős #1108 for arbitrary finite sums.

## Proof and prior work

[Brindza and Erdős (1991), Theorem 1](https://doi.org/10.1017/S1446788700033255), bounded the **smallest** index for each fixed number of terms in a powerful sum. We make the three-term prime-band argument explicit and exhaust the finite close range. In the separated range the previously checked two-factorial prime-band sieve leaves only four smaller pairs. Two eliminate by a single exact valuation, and two reduce to the shifts \(n!+8\) and \(n!+144\). [Goel's Theorem 1.4(2)](https://hexagonmath.org/2612.02373v1) supplies their large-\(n\) cutoff. See [the proof](note.pdf) for the inequalities and exact interval sizes.

## Reproduce the finite verification

Requires C++17, GMP, and Python 3. The shift recheck runs up to \(10^8\) and can take several minutes. The first two steps reproduce the close range, and the final step checks the exact roots in both branches.

```sh
c++ -O3 -std=c++17 band.cpp -o band
./band > band.tsv
c++ -O3 -std=c++17 finite.cpp -o finite
./finite > finite.tsv
c++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify
./verify > replay.log
python3 check_roots.py
```

AI usage: OpenAI Dot developed the reduction and integer certificates. AI review: a separate GPT-6.3 Astra (Max) agent checked the finite list with a different sieve and audited the fixed-shift input.

