# The sharp cubic-weight Lupaş constant (2007)

Part of **SLOP: Small and Large Open Problems in Mathematics with AI at scale**.

[The original weighted Lupaş question, p. 4](https://rgmia.org/papers/v10e/ILT.pdf#page=4). The variance and covariance forms have the same sharp constant, approximately 0.134989579270, strictly smaller than 4/(3π²). The nonnumerical proof uses incompatible equality cases on overlapping intervals. A convergent recurrence identifies the sharp value itself.

To reproduce the two exact truncated values in the note, run `python3 check.py` (standard library only). Error bounds are proved in the note; the numerical signs are not needed for the nonsharpness proof.

**AI Usage:** OpenAI Dot derived the proof and the recurrence. **AI Reviewers:** A separate OpenAI Dot review checked the source, extremizer, recurrence, eigenvalue and tail bounds, and independently replayed the sign certificate. No human or formal verification claimed.
