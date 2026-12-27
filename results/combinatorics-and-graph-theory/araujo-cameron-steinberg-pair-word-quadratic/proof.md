> Problem 12.39 asks whether a primitive group can move a 2-subset of $X$ into a partition block by a word of length linear in $n$, if it can do so at all. Take $X$ to be the specified pair.
>
> [Original question](https://ems.press/content/serial-article-files/36997#page=74)

# Upper bound

A shortest word to a target pair has no repeated intermediate pair. The orbit has at most $\binom n2$ elements and is reachable by positive words because inverses are positive powers. Hence the length is at most $\binom n2-1$.

# Quadratic counterexamples

Set $r=\lfloor n/2\rfloor$. For $n$ sufficiently large choose $b\in[r-2,r]$ coprime to $n$: take $b=r$ for odd $n$, $b=r-1$ if $n=4k$, and $b=r-2$ if $n=4k+2$. These last two choices are odd and their gcd with $n$ divides $2$ and $4$, respectively. Let $a=b^{-1}\pmod n$. On $\mathbb Z/n\mathbb Z$ use $h(z)=z+a$ and $g=(0\,1)$. The conjugates of $g$ by powers of the $n$-cycle $h$ give every adjacent cyclic transposition, generating $S_n$.

Start at the pair $X=\{0,1\}$. The target partition has just one nonsingleton block, $\{0,r\}$, so there is no freedom about the final unordered pair. Track the two labels $u,v$ initially at $0,1$ through a word $w$ in $h,h^{-1},g$ reaching this block. Assign each effective $g$-move of each label sign $+1$ for $0\to1$ and $-1$ for $1\to0$, allowing simultaneous opposite moves on the two labels. Write $m_u,m_v$ for their signed sums. The common shifts $h^{\pm1}$ cancel in their position difference. The final cyclic gap is $$1+m_v-m_u\equiv \pm r\pmod n.$$ Every such integer difference $m_v-m_u$ has absolute value at least $r-1$. At least one label consequently has signed sum $m$ with $|m|\ge(r-1)/2$.

In the sign sequence of its effective $g$ moves, there are at least $|m|-1$ consecutive pairs of equal signs. Indeed, if the number of plus signs is $p\ge q$, where $q$ is the number of minus signs, the number of plus runs is at most $q+1$. The number of consecutive plus-plus pairs is therefore at least $p-q-1$. The other case is symmetric.

Between two consecutive plus moves of this label it must travel from $1$ to $0$, and between two consecutive minus moves from $0$ to $1$. There are no effective $g$ moves of the label in that interval. Hence the signed number $z$ of $h^{\pm1}$ letters in the interval satisfies $za\equiv\pm1\pmod n$, so its absolute value is at least $\min(b,n-b)=b$. These intervening intervals are disjoint, giving $$|w|\ge b(|m|-1)\ge \frac{(r-2)(r-3)}2
 =\frac{n^2}8-O(n).$$ The lower bound holds with inverse letters allowed, and hence also for the original positive words. Together with the orbit upper bound this proves the optimal order $\Theta(n^2)$ even for the natural primitive action of a two-generator symmetric group.

# Related Work

We interpret the question (Araújo, Cameron, and Steinberg 2017) for a specified pair (otherwise choosing a pair already in a block is vacuous). The bound of Rystsov--Szykuła (Rystsov and Szykuła 2024) concerns a different orbital relation. The unpublished Dixon example in (Araújo, Cameron, and Steinberg 2017) concerns a reset proof scheme. Neither gives the fixed-pair lower bound above. No sharp leading constant, reset threshold or absolute priority is claimed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the modular displacement proof and checked the sources. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot reviewer verified the orbit upper bound and the all-degree lower bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale (Kravatskiy and Oseledets 2026).

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-araujo2017 .csl-entry}
Araújo, João, Peter J. Cameron, and Benjamin Steinberg. 2017. "Between Primitive and 2-Transitive: Synchronization and Its Friends." *EMS Surveys in Mathematical Sciences* 4: 101--84. <https://arxiv.org/abs/1511.03184>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-rystsov2024 .csl-entry}
Rystsov, Igor, and Marek Szykuła. 2024. "Reset Thresholds of Transformation Monoids." *Cybernetics and Systems Analysis* 60. <https://doi.org/10.1007/s10559-024-00660-z>.
:::
:::
