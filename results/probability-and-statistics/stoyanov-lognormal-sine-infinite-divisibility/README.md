# Infinite divisibility of sinusoidal lognormal perturbations (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

In his [ETH Zürich lecture on 15 October 2015, slide 6](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00014/07519/JS_Zurich_ETH__15_Octt_2015.pdf#page=6), Jordan Stoyanov conjectured that every nonzero sine perturbation of the standard lognormal density is not infinitely divisible. [Remark 3 in his 2004 paper](https://doi.org/10.1239/jap/1082552205) asks the broader question of infinite divisibility in this class.

## Result and scope

For
$$
 f_\varepsilon(x)=\frac{e^{-(\log x)^2/2}}{\sqrt{2\pi}\,x}
       (1+\varepsilon\sin(2\pi\log x)),\qquad x>0,\quad |\varepsilon|\leq1,
$$
the exact range of hyperbolic complete monotonicity (HCM) is
$$
 |\varepsilon|\leq\frac{1}{\cosh(2\pi^2)+2\sinh(2\pi^2)}.
$$
Throughout this interval the laws are generalized gamma convolutions and hence additively infinitely divisible, with strictly unimodal densities and the standard lognormal moments. Every nonzero amplitude in this interval refutes the 2015 conjecture and the linked unimodal uniqueness assertion. The proof uses the boundary values of the negative logarithmic derivative on the slit plane to construct the HCM factorization. It also shows that only the amplitudes $\varepsilon=\pm1$ have infinitely many local maxima.

The HCM criterion does not decide infinite divisibility of the intermediate amplitudes outside its range; no full answer to the broader per-amplitude 2004 question is claimed. Earlier Berg (2000) and [Pakes (2007)](https://doi.org/10.1016/j.jmaa.2006.03.035) results about nonuniqueness among infinitely divisible laws with lognormal moments, including Pakes's one-sided and two-sided Berg–lognormal Stieltjes classes, are credited as distinct from the prescribed sine class.

- [Full proof](proof.md)
- [PDF note](note.pdf)
- [Bibliography](refs.bib)
- [BibTeX citation for this note](CITATION.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the mathematical proof, the original question and the related literature within the stated scope.
