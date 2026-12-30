# Exponential bounds for grid single-vertex flat folds (2017)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Result

For even $n\ge8$, the number $N(n)$ of flat-foldable single-vertex patterns from an $n$-ray angular grid satisfies

$$
\frac{(\sqrt5)^n}{12500n^2}\le N(n)\le 2\left(\frac{1+2\sqrt{13}}3\right)^n .
$$

These bounds improve the elementary lower base $2$ and upper base $3$, and imply that the proportion of foldable ternary assignments decreases exponentially. They answer the request for theoretical lower and upper bounds, without claiming the exact growth constant or the existence of its limit.

Original question: Ouchi and Uehara, [2017 paper, Section 5](https://doi.org/10.1007/978-3-319-53925-6_2), [accepted manuscript, p. 10](https://dspace.jaist.ac.jp/dspace/bitstream/10119/15105/1/23597.pdf#page=10), [2019 journal extension, p. 421](https://www.jstage.jst.go.jp/article/transinf/E102.D/3/E102.D_2018FCP0004/_pdf#page=6), and [Ouchi's 2020 thesis, p. 53](https://dspace.jaist.ac.jp/dspace/bitstream/10119/16649/2/paper.pdf#page=59).

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the counting argument and proof, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and relevant prior work. No Lean formalization or human peer review is claimed.
