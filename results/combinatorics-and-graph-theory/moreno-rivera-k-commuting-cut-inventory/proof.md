> The authors seek a technique "to compute $c(k,\beta)$ in exact way, or at least to obtain non trivial upper and lower bounds for this number."
>
> [Original question](https://arxiv.org/pdf/1306.5708v1#page=25)

# Question and answer

Moreno and Rivera (Moreno and Rivera 2016; Moreno and Rivera 2013, Conclusions; first posed in 2013, Section 6) seek a technique to compute exactly the number $c(k,\beta)$ of permutations $\alpha\in S_n$ for which $\alpha\beta$ and $\beta\alpha$ differ at exactly $k$ points, for arbitrary $\beta\in S_n$. Their block characterization handles small $k$ and specified cycle types. Rivera (Rivera 2015) further treats special types and notes the difficulty of general enumeration. We give an exact universal formula and a subexponential bit bound, with no claim of optimal complexity.

# Cut inventory

Let $c_j$ be the number of cycles of length $j$ in $\beta$. Set $$P_\ell=y_\ell+\sum_{\substack{r_1,\ldots,r_\ell\ge0\\\sum_j jr_j=\ell}}
 \frac{\ell(R-1)!}{\prod_jr_j!}\prod_j x_j^{r_j},
 \qquad R=\sum_jr_j.$$ Write $\mathcal A_\beta=\prod_\ell P_\ell^{c_\ell}=\sum_{r,s}A_{r,s}x^ry^s$, and define $$Q(z)=\sum_{r,s}A_{r,s}^2\left(\prod_jr_j!s_j!j^{s_j}\right)z^{\sum_jr_j}
 =\sum_{h=0}^n q_hz^h.$$ Then $$\boxed{\sum_{k=0}^n c(k,\beta)t^k=(1-t)^n Q(t/(1-t))}$$ as a formal polynomial, or $$c(k,\beta)=\sum_{h=0}^{k}(-1)^{k-h}{n-h\choose k-h}q_h.$$

#### Proof.

View $\beta$ as a labeled directed graph with arrow $i\to\beta(i)$, including loops. For $D\subseteq[n]$, delete arrows indexed by $D$. The spanning graph $G_D$ consists of directed paths, isolated vertices included as paths on one vertex, and intact directed cycles. Let $r_j,s_j$ count these components of $j$ vertices. Every broken cycle contributes one path per cut; hence $|D|=\sum_jr_j$.

For a single $\ell$-cycle, the intact choice contributes $y_\ell$. Otherwise mark one of the $R$ deleted arrows. The marked arrow has $\ell$ possible positions, and the path sizes encountered cyclically from its head have $R!/\prod_jr_j!$ possible orders. Both together determine the cuts uniquely, each unmarked cut set counted $R$ times. This gives $P_\ell$. Cycles of $\beta$ have fixed disjoint label sets, so $A_{r,s}$ counts cut subsets of the indicated type.

A permutation $\alpha$ is a directed isomorphism $G_D\to G_E$ if and only if $E=\alpha(D)$ and $\alpha\beta(i)=\beta\alpha(i)$ for all $i\notin D$. Missing outgoing arrows identify precisely the cuts; retained arrows express the commutation equation. Conversely these equations map retained arrows bijectively. For two subsets with equal component types there are $\prod_jr_j!s_j!j^{s_j}$ isomorphisms: match equal-size components, use the unique orientation-preserving path isomorphism, and choose one of $j$ rotations for each intact cycle. Unequal types cannot be isomorphic.

Consequently $Q(z)$ counts the pairs $(D,\alpha)$ such that $\alpha$ commutes outside $D$, by the size of $D$; the target cut set $E=\alpha(D)$ is uniquely determined. If $\alpha$ has exactly $k$ bad points, allowed $D$ are their supersets, contributing $z^k(1+z)^{n-k}$. Sum to obtain $Q(z)=\sum_k c(k,\beta)z^k(1+z)^{n-k}$, giving both identities.

# Bit bound

Possible partial-product monomials of weighted degree $u\le n$ are at most $p_2(u)$, the number of two-color integer partitions of $u$. For any $a>0$, $$\log p_2(u)\le au+2\sum_{m\ge1}\frac{1}{m(e^{am}-1)}
 \le au+\frac{\pi^2}{3a}.$$ Thus $a=n^{-1/2}$ gives $\exp(O(\sqrt n))$ possible monomials. Enumerate partitions for each $P_\ell$ and successively multiply the at most $n$ factors by sparse convolution. Every convolution has at most the square of this monomial bound in candidate pairs, with polynomial overhead per pair. Intermediate coefficients count arrow subsets and are at most $2^n$; component isomorphism counts are at most $n!$; $q_h\le{n\choose h}n!$. Final inversion terms and partial sums have magnitude at most $(n+1)4^n n!$. All integers therefore require $O(n\log(n+1))$ bits. Ordinary exact arithmetic and deterministic sorting suffice within $\exp(O(\sqrt n))$ total bit operations and storage, including all $n+1$ answers. No optimality or empirical speed claim is made.

For $n=0$ the empty product gives $c(0)=1$. For $k=0$, $q_0=\prod_j c_j!j^{c_j}$ is the centralizer formula. For $\beta=\mathrm{id}$, $P_1=y_1+x_1$ gives $Q=n!(1+z)^n$. The mixed type $(1,2,3)$ gives $(6,0,0,72,90,288,264)$; exact integer replay of all 66 cycle types of orders 1 through 8 agreed with direct enumeration. This is a diagnostic only, not a proof.

# Related Work

The primary block characterization and special-type counts are credited to (Moreno and Rivera 2016; Rivera 2015). Grouping two labeled cut inventories by their common directed-component type avoids explicit enumeration of ordered arrangements of all blocks across cycles; binomial inversion restores the exact bad-point requirement. The natural elementary ingredients are marked cyclic compositions, graph isomorphisms and binomial inversion. Searches of the current internal catalogue, full Left to Solve, VibeMathed, Eve and targeted modern archive and literature queries located no same-scope universal formula, but cannot establish absolute priority. This is one original ordinary enumeration question, not a cash-prize claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the squared directed cut-inventory formula, exact inversion and complexity proof, checked primary formulation and related literature, and performed a small exact enumeration diagnostic. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot root reviewer independently checked primary v1 p.25, the marked cut count, matched component automorphisms, formal inversion and two-color partition bit bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale (Kravatskiy and Oseledets 2026).

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-morenopre2013 .csl-entry}
Moreno, Rutilo, and Luis Manuel Rivera. 2013. "Blocks in Cycles and k-Commuting Permutations." <https://arxiv.org/abs/1306.5708v1>.
:::

::: {#ref-moreno2016 .csl-entry}
---------. 2016. "Blocks in Cycles and k-Commuting Permutations." *SpringerPlus* 5: 1949. <https://doi.org/10.1186/s40064-016-3638-7>.
:::

::: {#ref-rivera2015 .csl-entry}
Rivera, Luis Manuel. 2015. "Integer Sequences and k-Commuting Permutations." *Integers* 15: A46. <https://arxiv.org/abs/1406.3081>.
:::
:::
