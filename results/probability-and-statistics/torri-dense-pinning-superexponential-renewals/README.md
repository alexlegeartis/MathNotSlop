# Dense pinning sets for exponential and superexponential return laws (2014)

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

[Note PDF](note.pdf) · [LaTeX source](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Citation](CITATION.bib)

Torri's [2014 conjecture, §7, p. 22](https://arxiv.org/pdf/1408.1367v1#page=22) asks whether the actual rescaled renewal set converges to $[0,1]$ for return laws with $\log K(n)\sim-cn^\gamma$, $\gamma\ge1$. A gap-insertion comparison proves convergence at the original disorder scaling $\beta_Nb_N/N^\gamma\to\widehat\beta>0$; for $\gamma>1$ it holds at every nonnegative disorder strength. At $\gamma=1$, an explicit strictly positive but much smaller strength instead yields $\{0,1\}$. This distinguishes the actual Gibbs law from the previously known full-grid surrogate maximizer. The classical defective-renewal mechanism in the counterexample is credited.

**AI Usage:** OpenAI Dot developed the proof and wrote the note. **AI Reviewers:** A separate OpenAI Dot review checked the source, mathematics and prior work. No Lean formalization is claimed.
