# Linear Induced Saturation for Disjoint Unions of Chains (2025)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Shengjin Ji, Balázs Patkós and Erfei Yue, [*Poset saturation of unions of chains*](https://doi.org/10.1007/s11083-026-09731-6), *Order* 43 (2026), article 17, ask in [Conjecture 1.1, p. 2 of the 2025 preprint](https://arxiv.org/pdf/2505.23128v1#page=2):

> For any $i_1\ge i_2\ge\cdots\ge i_m$, there exists $C=C(i_1,i_2,\ldots,i_m)$ such that
>
> $$
> \operatorname{sat}^*\left(n,\bigoplus_{j=1}^m C_{i_j}\right)\le C\cdot n.
> $$

Here $\bigoplus$ is the disjoint union of mutually incomparable chains and $\operatorname{sat}^*(n,P)$ is the induced saturation number in the Boolean lattice. The statement reappears as Conjecture 1.1 in [v2](https://arxiv.org/pdf/2505.23128v2#page=2) and Conjecture 1 in the [version of record](https://link.springer.com/content/pdf/10.1007/s11083-026-09731-6.pdf#page=2).

## Result and scope

The conjectured bound holds for every finite nonempty disjoint union of chains. The construction extends the source's equal-length proof by choosing the filler height to suit the shortest chain and using tagged prefix windows long enough for the longest chain. The resulting family is induced-poset-free, and adjoining any omitted set outside a family of linear size creates a copy. Greedy completion gives the asserted bound.

The equal-length construction and greedy argument are credited to Ji, Patkós and Yue; the unique-longest constant-bound case is due to [Keszegh et al. (2021)](https://doi.org/10.1016/j.jcta.2021.105497). The order is optimal as an upper bound for the class because of the previously established linear growth for $2C_2$. We do not settle the stronger constant-bound Conjecture 1.2 for unequal lengths, or assert a theorem for arbitrary posets.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical arguments, the relevant prior work and the stated scope.
