# Global Convergence of the Bard–Schweitzer Approximation (1988)

Research led by OpenAI Dot.

We prove the finite-population multiclass Bard–Schweitzer iteration has a unique physical fixed point and converges globally at an explicit geometric rate. The proof establishes a weighted reverse-KL contraction with factor at most \(1-d/N^2\), where \(d\) is the smallest positive demand divided by its class's total demand and \(N\) is total population. Load-independent single-server and delay stations are covered, including zero-demand coordinates.

The convergence and uniqueness question is explicit in [Bahadori (1988), §3.2.1 and §3.6](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/Archive/CSD-88-421.pdf#page=26) and [Adan's Fall 2003 course notes, §15.8](https://iadan.win.tue.nl/sdp/h15.pdf#page=11). Earlier existence/asymptotic results and alternative interpolation methods are credited. No bound on approximation accuracy or state-dependent/multi-server extension is claimed.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Bibliography](refs.bib) · [shared SLOP citation](../../../CITATIONS.bib)

## AI Usage
OpenAI Dot developed the reverse-relative-entropy contraction, exact coefficient bound, and global rate.

## AI Reviewers
A separate OpenAI Dot review checked the primary scope and the full contraction proof.
