# Original question

Haller, Langemets, Lima, Nadel and Rueda Zoca (Haller et al. 2021, Question 3.3) ask whether every real Banach space $X$ satisfies

> $$\inf_{\substack{\|T\|=1\\ T:X\to X\ \mathrm{weakly\ compact}}}\|I+T\|
>  =\max\{\mathcal T^s(X),\mathcal T^s_{w^*}(X^*)\}.$$ *[Haller et al., Question 3.3 (2020)](https://arxiv.org/pdf/2005.02045#page=15)*

The two indices are the infimal radii of balls centered on the unit spheres and containing a nonempty slice of $B_X$ or a nonempty weak-star slice of $B_{X^*}$, respectively. The answer is negative: for every nonreflexive real Banach space $Y$, the two sides on $X=\mathbb R\oplus_2Y$ are $1$ and $0$.

# Proof

Let $e=(1,0)$, and let $0<\varepsilon<1$. On each of $X=\mathbb R\oplus_2Y$ and $X^*=\mathbb R\oplus_2Y^*$, the part of the unit ball with first coordinate $a>1-\varepsilon$ is contained in the ball of radius $\sqrt{2\varepsilon}$ about $e$: for a point $(a,z)$ in this slice, $$\|(a,z)-e\|^2=(a-1)^2+\|z\|^2\le (a-1)^2+1-a^2=2(1-a).$$ On $X^*$ this is a weak-star slice because the first coordinate is evaluation at $e\in X$. Taking $\varepsilon$ to zero gives both indices equal to zero.

In a nonreflexive Banach space, a weakly compact operator $T$ cannot satisfy $\|I+T\|<1$. The Neumann series would make $-T=I-(I+T)$ invertible, forcing the identity to be weakly compact. Thus the infimum is at least one. On $X$ it is attained by $T=-P$, where $P(a,y)=(a,0)$: $P$ is rank one and $\|P\|=\|I-P\|=1$.

# Related Work

The same source (Haller et al. 2021, 16–17) already disproves the earlier formula with indices defined using relatively weakly open sets, then poses the stronger slice-based Question 3.3. The example above addresses that stronger question.

# AI Usage

OpenAI Dot found the scalar direct-sum construction and the exact operator infimum argument. No computation was used.

# AI Reviewers

A separate OpenAI Dot reviewer checked the proof and its alignment with Question 3.3.





Haller, Rainis, Johann Langemets, Vegard Lima, Rihhard Nadel, and Abraham Rueda Zoca. 2021. “On Daugavet Indices of Thickness.” *Journal of Functional Analysis* 280 (7): 108846. <https://doi.org/10.1016/j.jfa.2020.108846>.




