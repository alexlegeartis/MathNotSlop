# Small-time Lévy Excursion Entrance Laws and Supremum Measures (2019)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Loïc Chaumont and Jacek Małecki, [*Density behaviour related to Lévy processes*](https://doi.org/10.1090/tran/8268), *Transactions of the American Mathematical Society* 374 (2021), 1919–1945, ask in the [displayed Conjecture, Section 3.1, p. 6 of arXiv v1 (2019)](https://arxiv.org/pdf/1912.04193v1#page=6):

> For any Lévy process $(X,\mathbb P)$ and every $\varepsilon>0$,
> $$
> \frac{\mathbb P(\overline X_t\in dx)}{t}\Rightarrow\nu(dx),
> \qquad
> \frac{q_t^*(dx)}{d^*+N^*(t)}\Rightarrow\nu(dx)
> $$
> on $\{x>\varepsilon\}$, as $t\to0^+$.

Here $\nu$ is the Lévy measure, $\overline X_t$ the supremum and $q_t^*$ the reflected excursion entrance law.

## Result and scope

Both limits hold against bounded continuous tests vanishing near zero, without density or ordinary moment assumptions, throughout the source's ambient class ($X$ is not compound Poisson and $|X|$ is not a subordinator). In particular they hold vaguely on the positive half-line and weakly as finite restrictions at each continuity threshold of $\nu$.

The decisive estimate is

$$
\int (1\wedge x)^2q_t^*(dx)\le K(1+\pi)(d^*+N^*(t)),\qquad 0<t<1.
$$

Two applications of the fluctuation identity exploit $t^{-1/2}*t^{-1/2}=\pi$. This replaces the original density estimates.

At a jump-measure atom, the literal assertion of weak convergence of finite restrictions need not hold. Brownian motion plus an independent rate-one Poisson process with unit jumps refutes both limits at the cutoff $\varepsilon=1$: the limiting finite measure on $(1,\infty)$ is zero, but both normalized masses have lower limit at least $1/2$.

The classical supremum limit and known fluctuation identities are credited; the contribution is the general excursion entrance-measure limit and the precise cutoff qualification. No density convergence, solution of adjacent Remark 3.1, or result for the excluded degenerate processes is claimed.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical arguments, the relevant prior work and the stated scope.
