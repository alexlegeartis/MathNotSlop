# Large and Moderate Deviations for a Scale-Damped Weibull Telegraph Process (2013)

## Original question

Alessandro De Gregorio and Claudio Macci, [*Large deviations for a damped telegraph process*, arXiv:1310.7332v1](https://arxiv.org/pdf/1310.7332v1#page=11), 2013, Section 5.2, pp. 10–11; published in [*Modern Problems in Insurance Mathematics* (2014), pp. 275–289](https://doi.org/10.1007/978-3-319-06653-0_17). They explicitly suggest heavy-tailed Weibull holding times and ask what happens in the damped model. The same section asks about a Gaussian moderate-deviation principle for the original exponential model.

## Result

For alternating positive and negative holding times `Y_{+,k}/k` and `Y_{-,k}/k`, with independent Weibull laws of either equal or unequal shapes, the centered displacement converges almost surely and in L². At every diverging sublinear scale b(t), and also at b(t)=t, the corresponding full large-deviation rate is determined explicitly. For common shape β and Weibull rate parameters λ±, the linear-scale rate on the velocity interval is

\[
I_\beta(z)=\left[\frac{(\lambda_++\lambda_-)|z-\mu|}{c_++c_-}\right]^\beta,
\quad
\mu=\frac{\lambda_-c_+-\lambda_+c_-}{\lambda_++\lambda_-}.
\]

The theorem holds more generally for logarithmic Weibull tails and includes the directional rates at unequal shapes. A level-crossing companion gives the exact logarithmic tail of the supremum for nonpositive drift. In the exponential case the proposed Gaussian moderate-deviation normalization has a degenerate rate at the proposed speed and a finite linear rate at a faster speed; this follows directly from the original Lemma 3.1 and is not a second claimed new result.

## Scope and related work

This answers the explicitly suggested Weibull case with the natural scale-1/k damping, not every heavy-tailed law or alternative hazard damping. Duffy–Sapozhnikov ([2008](https://doi.org/10.1239/jap/1208358955), Theorem 2) obtained the same equal-scale rate expression for undamped i.i.d. holding times; Ratanov ([2013](https://arxiv.org/abs/1303.2796v1)) considered memory damping in a distinct jump-telegraph model. Classical largest-jump bounds for weighted sums are credited. The harmonic-weight pathwise estimates and the full rates in this scale-damped model are the contribution. No absolute novelty claim.

## Files

- `note.tex`: manuscript.
- `refs.bib`: bibliography.
- `proof.md`: readable mathematical proof.

## AI Usage and Reviewers

OpenAI Dot developed the proof and prepared the note. A separate OpenAI Dot researcher independently audited the weighted martingale and interpolation arguments, the full rates and their boundary cases, the original question and related literature. The independent review identified the direct prior implication in the exponential case and the precise related Weibull precedents.
