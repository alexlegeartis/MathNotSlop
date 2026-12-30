# Growth of Merges of Permutation Classes (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Michael Albert, Jay Pantone and Vincent Vatter, [*On the growth of merges and staircases of permutation classes*](https://doi.org/10.1216/RMJ-2019-49-2-355), *Rocky Mountain Journal of Mathematics* 49(2) (2019), 355–367, ask in [Question 4, arXiv v1, p. 4 (2016)](https://arxiv.org/pdf/1608.06969v1#page=4):

> Is it the case that
> $$
> \operatorname{gr}(\mathcal C\odot\mathcal D)=\bigl(\sqrt{\operatorname{gr}(\mathcal C)}+\sqrt{\operatorname{gr}(\mathcal D)}\bigr)^2
> $$
> for every pair of classes $\mathcal C$ and $\mathcal D$ with proper growth rates?

[Question 10, p. 8](https://arxiv.org/pdf/1608.06969v1#page=8) specifies the merge of the horizontal juxtaposition of two increasing classes with an increasing class, and asks whether its growth rate is $3+2\sqrt2$.

## Result and scope

The equality holds for all nonempty permutation classes with existing finite growth rates. In fact, if at least one of the classes is proper and at least one infinite, then with $M_n=|(\mathcal C\odot\mathcal D)_n|$,

$$
\log M_n =
\log \left(\sum_{r=0}^n\binom nr^2|\mathcal C_r||\mathcal D_{n-r}|\right)+o(n).
$$

Forgetting the colors therefore costs only a subexponential factor, even if the input speeds have no growth limits. The proof uses the [Marcus–Tardos linear matrix bound](https://doi.org/10.1016/S0097-3165(04)00051-2) to produce sparse masks and a small shared shift that preserves almost all interleaving entropy while nearly determining the colors. It extends the classical [finite-intersection argument of Albert](https://arxiv.org/pdf/math/0505485v2#page=9) and the [sum/skew-closure theorem of Albert, Pantone and Vatter](https://arxiv.org/pdf/1608.06969v1#page=3). Question 10 follows with rate $3+2\sqrt 2$. The [two-catalytic-variable specification and numerical evidence](https://arxiv.org/pdf/2202.07715v3#page=10) for this example and the colored convolution in Example 3.4 of that work are prior results.

No assertion that all proper permutation classes have growth rates is made; [Pantone–Vatter (2026)](https://arxiv.org/abs/2610.30369) refuted that assertion. The truly empty family is a degenerate exception if permitted separately; the usual nonempty class containing the empty permutation is not an exception.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

Two independent OpenAI Dot reviewers checked the original question, the mathematical arguments, the relevant prior work and the stated scope. The second review was blinded to the first verdict.
