# Squares among three factorials including \(1!\): smaller index at most \(10^8\) (1988)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

**Theorem.** If \(2\le m<n\) and \(m\le 10^8\), then \(1+m!+n!\) is a square exactly for \((m,n)=(2,3)\) and \((5,6)\). The squares are \(9\) and \(841\).

There is no bound assumed on \(n\). This is a finite range for the smaller of the two variable indices, not a determination of all squares in the three-factorial problem. [Erdős Problem 1108](https://www.erdosproblems.com/1108) allows arbitrarily many distinct factorials.

## 1. Reducing an unbounded larger index to a finite range

Let \(q>m\) be an odd prime, and put \(d=q-m\), \(a=(d-1)!\bmod q\). Wilson's theorem gives \(m!\equiv(-1)^d/a\pmod q\), where \(a\ne0\). Thus the Legendre symbol of \(1+m!\) equals that of \(a(a+(-1)^d)\). A value of \(-1\) excludes all \(n\ge q\), since \(q\mid n!\).

For each smaller index other than \(m=4,5,7\), the replay finds such a prime \(q\) within the stated search window. It then tests every \(n\) with \(m<n<q\), using other primes whenever necessary. Each rejection exhibits a prime at which \(1+m!+n!\) is a quadratic nonresidue. Zero is always allowed by these tests. Neither the witness search nor this finite check assumes a distribution statement about primes; a missing witness or extra survivor would prevent the certificate from passing.

## 2. The three ranges and fixed exceptions

- For \(2\le m\le10^6\), omitting \(4,5,7\), the largest witness gap is \(308\). The finite remainder contains \(23{,}539{,}517\) pairs, of which only \((2,3)\) survives. This checker uses Euler's criterion and computes each needed factorial residue from Wilson's theorem.
- For \(10^6<m\le10^7\), the largest gap is \(405\). All \(257{,}175{,}236\) remaining pairs are excluded.
- For \(10^7<m\le10^8\), the largest gap is \(645\), at \(m=92{,}804{,}092\). There are \(2{,}977{,}937{,}128\) remaining pairs in nine contiguous blocks. No pair survives. The two upper-range checkers use quadratic reciprocity for the witness search and use explicit square-residue tables to eliminate the finite pairs.

For \(m=4,5,7\), the number in question is \(n!+A\) with \(A=25,121,5041\), respectively. A square is powerful, meaning that every one of its prime divisors has exponent at least two. [Goel, Theorem 1.4(2), version 1.11](https://github.com/david44hello/paper_brocard-factorial-powers/blob/v1.11/paper/paper_167_v1.11.tex#L277-L291) excludes powerful \(n!+A\) once \(n\ge\max(10^8,1000\log A)\). For these three \(A\) the maximum is \(10^8\). The disjoint fixed-shift checker verifies the remaining indices up to \(10^8\) with 29 explicitly prime moduli between \(100{,}000{,}007\) and \(100{,}000{,}543\), leaving just \((m,n)=(5,6)\). This check includes the endpoint \(10^8\), even though the analytic cutoff already excludes it.

The two survivors are verified directly: \(1+2!+3!=9\) and \(1+5!+6!=841\). The conclusion does not cover \(m>10^8\) or nonsquare powerful sums.

## 3. Reproduction

The four commands below, run in the replay directory using Node.js, reproduce all coverage and survivor checks:
\[
 \begin{gathered}
 \texttt{node square1m.js},\quad \texttt{node square10m.js},\\
 \texttt{node square100m.js},\quad \texttt{node fixed-square-shifts.js}.
 \end{gathered}
\]
The low and middle branches use exact integer operations in the safe \(\texttt{Number}\) range. The upper branch uses a fixed unsigned 64-bit WebAssembly residue multiplication when native JavaScript products might exceed that range. Its operands are less than \(100{,}015{,}000\), so a product fits well within 64 bits. The fixed-shift checker handles the same issue by splitting the multiplier into its half and its low bit. No randomized primality or square decision is used.

**AI usage.** OpenAI Dot and Astra 6.3 Max developed the independent replay segments; the full modular computations were reproduced, and the analytic exception was checked against the pinned source.
