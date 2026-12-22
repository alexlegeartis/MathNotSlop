# Limit Laws for Randomly Reinforced Pólya Urns (2017)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Read the note](note.pdf). Written by Alexey Kravatskiy.

## Original question

At each draw, the urn adds an independent random number \(S\) of balls of the sampled color. Mailler's main question about the limiting proportions \(V\) was:

> what can be said about the law about the random vector \(V\) itself?

[Mailler (2017), item (iii), reproduced on p. 6 of Addario-Berry's 2022 handout](https://problab.ca/louigi/talks/op.pdf#page=6).

## Result and proof

If \(0<\mu=\mathbb E S<\infty\), each joint moment is given by a one-dimensional integral in the probability generating function of \(S\). In particular, with initial counts \(\alpha_i\) and total \(A\),
\[
\mathbb E(V_i V_j)=\frac{\alpha_i\alpha_j}{A\mu}\,\mathbb E\frac{S}{A+S}\qquad(i\ne j).
\]
These moments depend on more than \(\mu\), and varying \(A\) determines the law of \(S\) conditional on \(S>0\). The branching embedding gives \(V\) as normalized independent limits via the classical inverse Laplace transform. Laplace differentiation gives the mixed moments; the cross moments are moments of \(x(1-\mathbb E x^S)/\mu\), which identify that function. The representation still works when the ordinary exponential martingale limits vanish because \(\mathbb E[S\log^+S]=\infty\). If \(\mathbb E S=\infty\), Kesten's large-jump theorem and the conditional martingale variance product give \(\mathbb P(V=e_i)=\alpha_i/A\).

## Related Work

[Hoppe](https://doi.org/10.2307/1427152) presents Zolotarev's normalized branching transform. [Aletti, May and Secchi](https://doi.org/10.1239/aap/1189518634) characterize the bounded two-color law by a functional equation. [Zhang et al.](https://doi.org/10.1017/aap/1401369708) give more general multicolor asymptotics under additional moment assumptions. The infinite-mean proof applies [Kesten's ratio theorem](https://doi.org/10.2307/2317542) to a square-increment criterion for time-dependent urns studied by [Pemantle](https://www2.math.upenn.edu/~pemantle/papers/timedependenturn.pdf). The joint moment formula and identification are the focus here; no priority claim is made.

## AI Usage

OpenAI Dot developed the mixed-moment and identification arguments, worked out the infinite-mean limit using Kesten's theorem, and drafted the note.

## AI Reviewers

A separate OpenAI Dot agent checked the branching normalization, mixed moments, identification, and infinite-mean conclusion.
