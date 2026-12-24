# Incomparable Rectangle Tilings Cannot Be Nearly Square

Primary: [Croft–Falconer–Guy (1991), Problem C5 p.86: at least one tile has aspect ratio strictly greater than two.](https://doi.org/10.1007/978-1-4612-0963-8). Full references: [refs.bib](refs.bib).

## The question and answer

Two positive-area rectangles are incomparable if neither can be placed inside the other, allowing a quarter-turn; equivalently their ordered short and long sides are componentwise incomparable. Croft, Falconer and Guy [Croft–Falconer–Guy](https://doi.org/10.1007/978-1-4612-0963-8) (Problem C5, p. 86) ask whether, for many pieces, all aspect ratios can be arbitrarily close to one.

### Theorem.

Every finite tiling of a rectangle by at least two pairwise incomparable rectangles contains a tile whose long side divided by its short side is greater than $2$.

### Proof.

First all tiles align with the host, as observed in [Georgiou](https://arxiv.org/abs/2609.19536v2) (Observation 1). Indeed, two tiles sharing a segment of positive length have the same side directions. The graph of such contacts is connected: otherwise the unions of two groups contact only at finitely many points, contradicting path-connectedness of the host rectangle minus those points. Some tile shares a segment with a host side, proving alignment.

Distinct tiles cannot have the same horizontal width or the same vertical height, since then one would fit inside the other. Call one host side the top, and let $T$ be the unique shortest-height tile in the top row. Write $a,b$ for its horizontal width and vertical height. The height $b$ is less than the host height: if all top-row tiles reached the bottom they would have equal heights, or there would be just one tile.

Take a horizontal line just below $T$, before the next tile edge height. Every other top-row tile still covers its original horizontal interval. The gap left below $T$ is exactly its horizontal interval of width $a$; the new tiles meeting that line are wholly within this gap in horizontal projection. At least two tiles meet it, since a single tile would have width $a$ and be comparable to $T$. Thus some such tile $U$ has horizontal width $c\le a/2$.

If $T$ already has aspect greater than two, we are done. Otherwise its short and long sides $s,\ell$ satisfy $s\ge a/2$ and $\ell\ge a$. The short side $s_U$ of $U$ satisfies $s_U\le c\le a/2\le s$. Incomparability forces $s_U<s$ and $\ell_U>\ell$ (equality of short sides would imply comparability). Hence $$\frac{\ell_U}{s_U}>\frac{\ell}{a/2}\ge2.$$ This proves the theorem.

## Scope and prior work

If comparisons are restricted to fixed orientations, the same gap gives a bound strictly greater than $\sqrt{2}$: the narrower tile has height $d>b$, so a common aspect upper bound $r$ would require $a\le rb$, $c\ge d/r>b/r$, and $c\le a/2$. The original quarter-turn convention gives the stronger theorem.

The related integer-square minimum is treated by Georgiou [Georgiou](https://arxiv.org/abs/2609.19536v2), with earlier work credited to Reingold and his collaborators. It is distinct from the present question, which permits arbitrary real tile side lengths. The historical paper Yao–Reingold–Sands (1975/76) is cited by Croft, Falconer and Guy, but its full text was not available for priority checking; no equivalent near-square obstruction was found in the accessible later literature. We do not claim that two is the sharp limiting aspect ratio.

### AI Usage.

OpenAI Dot (Astra 6.2) identified the C5 clause and derived the first-gap argument.

### AI Reviewers.

Independent root AI review checked the source and gap argument, including rotation, equal sides and the separate integer question. No external or formal verification.

