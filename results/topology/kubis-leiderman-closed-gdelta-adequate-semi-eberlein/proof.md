# Closed Gδ Subspaces of Adequate Compacta Are Semi-Eberlein (2004)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Wiesław Kubiś and Arkady Leiderman, [*Semi-Eberlein spaces*](http://topology.nipissingu.ca/tp/reprints/v28/tp28218.pdf#page=14), *Topology Proceedings* 28(2) (2004), 603–616, Question 6.3, p. 615 (also [arXiv:math/0407222v1, p. 12](https://arxiv.org/pdf/math/0407222v1#page=12)), ask whether a closed $G_\delta$ subset of an adequate compactum is semi-Eberlein.

> Let $X$ be an adequate compact and $F\subseteq X$ is a closed $G_\delta$ set. Is $F$ a semi-Eberlein compact space?

A compact space is *semi-Eberlein* if it embeds in $\mathbb R^I$ with dense intersection with $c_0(I)$, the functions having finitely many coordinates of modulus exceeding each positive threshold. Adequate compacta are represented by hereditary families of characteristic functions in a Cantor cube.

## Theorem and proof

**Theorem.** Every closed $G_\delta$ subset $F$ of a compact hereditary family $X\subseteq\{0,1\}^I$ is semi-Eberlein. Here hereditary means closed under taking subsets under the characteristic-function identification.

The empty case is immediate. Write $F=\bigcap_{n\ge1}U_n$ with $U_n$ open in $X$. For each $n$, compactness of $F$ gives a finite cover by finite-coordinate basic cylinders relative to $X$ contained in $U_n$. Their union $V_n$ satisfies $F\subseteq V_n\subseteq U_n$ and depends on a finite coordinate set $J_n$. It follows that $F=\bigcap_{n\ge1}V_n$, so membership in $F$ among members of $X$ is determined by the countable set $J=\bigcup_{n\ge1}J_n$.

If $A\in F$ and $L\subseteq I$ is finite, put $B=A\cap(J\cup L)$. By heredity $B\in X$; as it agrees with $A$ on $J$, $B\in F$; as it agrees on $L$, it belongs to the same basic neighborhood specified by $L$. Thus

$$
D=\{B\in F:B\setminus J\text{ is finite}\}
$$

is dense in $F$.

Choose positive weights $w_j=2^{-m(j)}$ on $J$, where $m:J\to\mathbb N_{\ge1}$ is an injection, and $w_i=1$ outside $J$. The positive coordinatewise scaling

$$
h(A)_i=w_i\mathbf 1_{\{i\in A\}}
$$

is continuous and injective, hence an embedding by compactness. Every point $B\in D$ has finitely many nonzero $h(B)$-coordinates outside $J$ and finitely many coordinates above each positive threshold inside $J$. Therefore $h(D)\subseteq c_0(I)$ and $h(F)$ is semi-Eberlein.

This proves the complete affirmative answer for actual adequate compacta. The stated hereditary-family generalization has no separate historical count.

## Prior work and scope

Kubiś–Leiderman themselves give Proposition 3.1(c), a characterization by a countable coordinate partition with dense points whose supports are finite in each part ([preprint p. 4](https://arxiv.org/pdf/math/0407222v1#page=4)). That result applies directly after establishing the density of $D$, using the part $I\setminus J$ and singleton parts for $J$. The substantive application is the density of hereditary truncations fixing the countable coordinates determining $F$, not the earlier characterization or coordinate reweighting itself.

The preceding broad Question 6.2 is negatively answered by a direct consequence of [Hájek–Russo–Somaglia–Todorčević (2021), Theorem B](https://arxiv.org/pdf/2007.14201v1#page=3), *Advances in Mathematics* 392, 108041, [doi:10.1016/j.aim.2021.108041](https://doi.org/10.1016/j.aim.2021.108041). Their $K_\rho$ has a dense family of finite subsets, and all its infinite members are initial segments of $\omega_1$, with every such segment included. The closed $G_\delta$ defined by requiring every $n\in\omega$ to belong to the set is exactly the ordinal interval $[\omega,\omega_1]$, homeomorphic to $[0,\omega_1]$. This is not semi-Eberlein by Kubiś–Leiderman Corollary 5.3. The HRST article explicitly applies its construction to the distinct Q6.1 in Proposition 4.11; the implication for Q6.2 is direct. Q6.2 is not claimed or counted here.

[Correa–Cúth–Somaglia (2022)](https://doi.org/10.4064/sm200916-28-6), [Correa–Russo–Somaglia (2021)](https://doi.org/10.1016/j.topol.2021.107835), and [Avilés–Krupski (2025)](https://doi.org/10.1112/blms.70058) study related skeleton, inverse-limit and finite-support problems, including other explicitly posed questions. The literature search found no earlier exact affirmative Q6.3 resolution; this is a scoped finding, not absolute priority. This theorem concerns actual adequate compacta, not all continuous images of adequate compacta.

## AI Usage

OpenAI Dot developed the hereditary truncation proof.

## AI Reviewers

Two separate OpenAI Dot researchers independently checked the mathematical argument, exact question and prior scope; the earlier implication for Q6.2 was identified during the first review and the second checked the revised one-question claim. No formal proof-assistant verification is claimed.
