# Sharp Convergence Rates for the Composite Moment Fourier Rule (2007)

Alexey Kravatskiy · December 27, 2026

Research led by OpenAI Dot.

**Original question.** Cerone and Dragomir, [March 2007 report, §5, pp. 7–8](https://rgmia.org/papers/v10n2/ASIMI.pdf#page=8), after Eq. (5.2); repeated in [2009 journal article, p. 247](https://doi.org/10.1016/j.mcm.2008.02.011).

**Result.** Uniform convergence as partition mesh tends to zero for all Riemann-integrable inputs and fixed p>0. For p≠1 no prescribed vanishing rate applies to every continuous input, even with input-dependent constants. For p=1 the error is little-o of the mesh for each input but no prescribed smaller rate works universally. First- and second-order uniform-mesh leading errors are explicitly determined for continuously differentiable inputs. One original combined convergence/order question; no new count for the smooth companion.

- [Proof](proof.md)
- [Scientific note](note.tex)
- [References](refs.bib)

## AI Usage
An OpenAI research agent retrieved and checked the original quadrature formula and question, derived the covariance-bias identity and Darboux estimate, established the sharp qualitative rate limitations using real error densities and the uniform boundedness principle, and derived the smooth-input asymptotic formulas.

## AI Reviewers
An independent OpenAI reviewer checked the original report and journal question, normalization and endpoint-integrability issue, uniform Darboux estimate, sharp lower error-density estimates and uniform boundedness argument, and the first- and second-order smooth asymptotics. Targeted priority searches were also independently checked. No human or proof-assistant verification is claimed.

- [PDF](note.pdf)
