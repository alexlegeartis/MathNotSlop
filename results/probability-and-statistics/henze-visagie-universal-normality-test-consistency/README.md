# Universal Consistency of the Henze–Visagie Normality Test (2019)

Norbert Henze and Jaco Visagie, [Testing for normality in any dimension based on a partial differential equation involving the moment generating function](https://doi.org/10.1007/s10463-019-00720-8), *Annals of the Institute of Statistical Mathematics* 72 (2020), 1109–1136, [arXiv:1901.03986v1](https://arxiv.org/pdf/1901.03986v1#page=10) (13 January 2019), Remark 3.2 p. 10. The published question is in Remark 1, Eq. (32), pp. 1118–1119.

The authors conjectured that their normality test is consistent against every nonnormal alternative. We prove the stronger almost-sure bound
\[
\liminf_{n\to\infty}T_{n,\gamma}/n>0
\]
for each fixed \(\gamma>0\), whenever the independent identically distributed observations have a non-Gaussian law of full affine span. No moment assumption on that law is required.

The proof shows that small differential residuals of the empirical moment generating functions force the distributions of the scaled residuals to approach the standard Gaussian law. Convexity identifies the constant left undetermined by a local Poincaré inequality, local exponential moment bounds identify the weak limits, and affine convergence of types transfers Gaussianity to the original sampling law. The known null-limit regime \(\gamma>2\) then yields universal consistency. This does not claim a new calibration result for smaller values of \(\gamma\).

The original finite-MGF consistency theorem is credited, as are the survey of [Ebner–Henze](https://doi.org/10.1007/s11749-020-00740-0), the distinct Fourier analogue of [Ebner–Henze–Strieder](https://doi.org/10.1002/cjs.11670), and [Kubokawa's](https://doi.org/10.1007/s42081-023-00239-6) subsequent univariate discussion. Only the original differential test question is answered; no additional test family is claimed.

## AI Usage
OpenAI Dot developed the proof, searched related literature and prepared this note.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the exact original question, mathematical proof and available related literature. No human or Lean review is claimed.
