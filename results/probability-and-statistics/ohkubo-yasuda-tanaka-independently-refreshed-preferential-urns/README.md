# Stationary Laws of Quenched and Independently Refreshed Preferential Urns (2006)

Research led by OpenAI Dot.

## Original question

Jun Ohkubo, Muneki Yasuda and Kazuyuki Tanaka, *Replica Analysis of Preferential Urn Model*, Journal of the Physical Society of Japan 75(7), 074802 (2006), [DOI 10.1143/JPSJ.75.074802](https://doi.org/10.1143/JPSJ.75.074802), [arXiv:cond-mat/0601193v4](https://arxiv.org/abs/cond-mat/0601193v4), Section 6.3, p. 5. The authors asked why their apparent quenched/annealed agreement conflicted with an experiment in which all inverse local temperatures varied at every update. The earlier three versions do not contain this clause.

## Result and scope

The note distinguishes the quenched law, the partition-function ratio-of-averages law, and the actual dynamics with independent uniform full refresh before every placement. The latter is a precise natural interpretation of the original simulation, not verification of its implementation or a statement about every temporally correlated refresh process. For every finite positive density, the refreshed stationary empirical and tagged occupation law has coefficients
$$
a_0=1,\qquad a_k=\left[k\prod_{r=2}^{k}\log r\right]^{-1}.
$$
The associated generating function is entire. The fluid-limit proof identifies the stationary law without assuming independent occupations. A uniform superexponential tail bound and the entropy dissipation identity justify the stationary limit.

The static quenched saddle, the earlier formal comparison, and the uniform-disorder endpoint divergence are prior work. They are credited, with rigorous strict comparison and high-density asymptotics used to explain the distinction. The corrected high-density quenched tail is $1/(k^2\log k)$; no separate question is counted for it or for the critical-mean integral criterion. The 2007 positive-alpha condensation question is not asserted solved in full.

## Source and prior-work evidence

- Original author version: [arXiv:cond-mat/0601193v4, p. 5](https://arxiv.org/pdf/cond-mat/0601193v4#page=5), dated 12 April 2006. The journal full PDF is restricted.
- Jun-ichi Inoue, [*Bose-Einstein condensation in a simple model of economy and emergence of Pareto-tails in wealth distributions*, arXiv:physics/0606068v1](https://arxiv.org/pdf/physics/0606068v1#page=9), 7 June 2006, §V.A pp. 9–10, Eqs. 47, 53–54 gives the prior static comparison; Eqs. 48, 57–58 discuss the tails. The first version is sole-authored; the joint final 2008 paper has a different title.
- Ohkubo–Yasuda–Tanaka, [Erratum, DOI 10.1143/JPSJ.76.048001](https://doi.org/10.1143/JPSJ.76.048001), JPSJ 76(4), 048001 (2007). The [official publisher's publicly supplied first-page image](https://www.jstage.jst.go.jp/pub/pdfpreview/jpsj/76/4_76_4_048001.jpg) contains the entire one-page correction; the PDF itself requires a subscription. It identifies exactly the repeated average in Eqs. 18–19 and corrects Eq. 24. It does not discuss the refreshed stationary law.
- Later quenched formula and critical-mean prior: [Ohkubo, arXiv:0705.2104v2](https://arxiv.org/abs/0705.2104v2), [Ohkubo, arXiv:0707.4519v2](https://arxiv.org/abs/0707.4519v2), [Inoue–Ohkubo (2008)](https://doi.org/10.1088/1751-8113/41/32/324020) and [Inoue–Ohkubo (2010)](https://doi.org/10.1007/978-88-470-1501-2_7).
- [Grosskinsky–Jatuviriyapornchai (2019)](https://doi.org/10.1016/j.spa.2018.05.006) gives general mean-field particle-system methods, not this normalized random-refresh stationary theorem.

One original residual explanatory question. Priority is scoped to the independently refreshed dynamics and its explanation; no absolute novelty claim.

## Files

- `note.tex`: full mathematical note.
- `refs.bib`: original and related references.
- `proof.md`: readable mathematical proof.

## Verification

A separate OpenAI Dot researcher independently audited the full frozen proof and exact source, and verified the original authors' 2007 erratum and earlier Inoue comparison. The review confirmed the mathematical proof, with the independent-refresh interpretation and earlier attribution explicitly stated. No formal-proof or human-review claim is made.

## AI Reviewers

The note was independently reviewed.
