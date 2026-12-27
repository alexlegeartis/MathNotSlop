# Variance monotonicity for the Gaussian AR(1) effective degrees of freedom

[Zwiers and von Storch (1995), Appendix, p. 351](https://www.hvonstorch.de/klima/pdf/zwiers_storch_1995.pdf#page=16) conjectured that the normalized variance of the effective-df sample-variance statistic decreases from one to zero for every sample size. We prove strict monotonicity for all (n\geq2) by reducing to an all-size coefficient sign certificate.

**Status:** Proof. **Significance:** ★★★. The original four-size symbolic calculation is credited. No claim is made about t-test calibration or numerator/denominator independence.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

**AI Usage.** OpenAI Dot developed the proof and exact certificate, and performed source/priority checks. **AI Reviewers.** Independent OpenAI Dot mathematical, primary-source and exact replay review passed 25 December 2026.

[Proof](note.tex) · [Certificate](proof.md)

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).


## Reproduction

Run `node verify-zwiers.js` (no packages or input; integer arithmetic for all certificate entries). The standalone file is identical to the certificate formerly embedded in the article and proof. Expected exact output:

```json
{"count1":80,"count2":16,"coeffs1":1360,"coeffs2":4624,"minConstant":"54240","cache":6331,"terms":227,"maxG":292,"smallN":14}
```
