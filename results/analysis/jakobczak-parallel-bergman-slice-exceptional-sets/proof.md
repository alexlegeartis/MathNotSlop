# Exceptional parallel Bergman slices in the unit ball (1997)

## The historical question

In the final Note of (Jakóbczak 1997, 649), Jakóbczak asks whether

> *"all $G_\delta$-subsets of measure zero in the unit disc $U$ in $\mathbb C$ (not necessarily contained in the circles) are exceptional subsets for some functions."*
>
> [Original question, 1997](https://dml.cz/bitstream/handle/10338.dmlcz/127384/CzechMathJ_47-1997-4_6.pdf#page=18)

The context is the Bergman space on the fixed unit ball of $\mathbb C^2$. His Theorem 1 treats subsets of a circle.

::: theorem
**Theorem 1**. *Write $\mathbb D=\{w:|w|<1\}$, $B=\{(z,w):|z|^2+|w|^2<1\}$. For $f\in A^2(B)$, define $$E_f=\left\{w\in\mathbb D:
 \int_{|z|<\sqrt{1-|w|^2}}|f(z,w)|^2\,dA(z)=\infty\right\}.$$ The possible $E_f$ are exactly the Lebesgue-null relative $G_\delta$ subsets of $\mathbb D$.*
:::

Fubini gives necessity of nullity. Integrating over smaller fibers with radius $r\sqrt{1-|w|^2}$, $0<r<1$, produces continuous functions of $w$ by a change of variables and local boundedness. Their supremum is lower semicontinuous, so the infinite locus is $G_\delta$.

## Orthogonal rational peaks

For $c\in\mathbb D$ and integer $n\ge1$, define $$p_{c,n}(z,w)=\sqrt{\frac{2(n+1)}{\pi}}\,
 \frac{(1-|c|^2)^{(n+1)/2}z^n}{(1-\bar c w)^{n+1}} .$$ If $\rho(w,c)=|w-c|/|1-\bar c w|$, its fiber squared norm is $$q_{c,n}(w)=2(1-\rho(w,c)^2)^{n+1}
            \le 2e^{-(n+1)|w-c|^2/4}.$$ This follows from the elementary fiber integral $\int_{|z|<R}|z|^{2n}dA=\pi R^{2n+2}/(n+1)$ and $|1-\bar c w|\le2$. Therefore $\int_{\mathbb D}q_{c,n}dA\le8\pi/(n+1)$. Distinct degrees are orthogonal on every fiber and globally.

## A localized finite block

Let $d\mu(w)=(1-|w|)^{-2}dA(w)$. For a closed square $Q$ of side $\ell$, set $s=\inf_{w\in Q}(1-|w|)$. Assume $2Q\subset\mathbb D$, $\sqrt2\ell\le s$, and $\mu(Q)\le 1/1024$; $2Q$ denotes the concentric doubled square. Then $\ell^2/s^2\le4\mu(Q)$. For large $N$ split $Q$ into $m^2$ grid squares, $m=\lceil4\ell\sqrt N/s\rceil$, with centers $c_i$. For $4\ell\sqrt N/s\ge1$, $$m^2\le64\ell^2 N/s^2\le256\mu(Q)N\le N/4.$$ Assign distinct degrees $n_i\in[N,2N-1]$ and take $Q_N=\sum_i q_{c_i,n_i}$. Every $w\in Q$ lies within $s/(4\sqrt N)$ of some $c_i$, and $|1-\bar c_i w|\ge1-|w|\ge s$. Bernoulli's inequality gives $q_{c_i,n_i}(w)\ge2(1-2N/(16N))\ge1$. Thus $$Q_N\ge1\ \text{on }Q,\quad
 \int_{\mathbb D}Q_N\,dA\le2048\pi\mu(Q).$$ Outside $2Q$, the distance to all centers is at least $\ell/2$; hence $Q_N\le2N\exp(-N\ell^2/16)$. This tends to zero while the degrees can begin arbitrarily far out.

## Sufficiency

Let $E$ be null and relative $G_\delta$; for the empty set take $f=0$. The Radon measure $\mu$ has the same null sets as area, so there are decreasing relative open $U_k\supset E$ with $E=\bigcap_k U_k$, $\mu(U_k)\le 2^{-k}/1024$, by outer regularity and intersection with a $G_\delta$ representation. Cover each $U_k$ by maximal closed dyadic squares $Q_{k,j}$ satisfying $5Q_{k,j}\subset U_k$. Every point belongs to a sufficiently small qualifying square; maximal squares have disjoint interiors. Their margin gives $s\ge2\ell$, and $\sum_j\mu(Q_{k,j})=\mu(U_k)$. The doubled squares are locally finite in $U_k$: maximality means the quintuple of the parent square meets the complement, so points of $2Q$ have distance $O(\ell)$ to the complement. A compact subset of $U_k$ therefore meets only squares of side bounded below, finitely many by boundedness and disjoint interiors. For each pair $(k,j)$ use the preceding finite block, choosing degrees beyond all earlier blocks in a countable enumeration, and exterior leakage at most $2^{-(k+j)}$. Let $f$ be the sum of the rational monomials. Orthogonality and $\sum_{k,j}2048\pi\mu(Q_{k,j})<\infty$ give convergence in $A^2(B)$. Indeed $L^2$-Cauchy sequences of holomorphic functions converge locally uniformly by the local mean-value bound. By compact-uniform convergence, the fiber Taylor coefficients are exactly the prescribed coefficients, with every used degree distinct. Parseval on increasing smaller disks and monotone convergence show the full fiber squared norm equals the sum of all block profiles, allowing infinity. At $w\in E$ one block at every level contributes at least $1$. At $w\notin E$ all sufficiently late levels have $w\notin U_k$, so every block there has summable leakage. In each earlier level only finitely many doubled squares contain $w$, and all other blocks again have summable leakage. Consequently the fiber integral is finite exactly outside $E$. This proves the theorem.

## Related work

The variable-domain Bergman realization of (Jakóbczak 1993) and the restricted-circle results of (Jakóbczak 1997) precede this question. The indexed author abstract of (Jakóbczak 2000) permits varying the Hartogs domain and treats restricted null maximum sets (including complete pluripolar sets); the full text was unavailable. Kot (Kot 2005, Theorem 2.4) gives a fixed strongly plurisubharmonic Hartogs-domain realization of arbitrary $G_\delta$ sets by holomorphic functions, without global $L^2$ control. Here the additional integral budget guarantees a globally Bergman function on the fixed ball. No absolute priority or claim about central/projective slices is made.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including the fiber integral, Gaussian bound, finite peak blocks, Whitney covering, global orthogonality and exact divergence. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-j93 .csl-entry}
Jakóbczak, Piotr. 1993. "[The exceptional sets for functions from the Bergman space]{.nocase}." *Portugaliae Mathematica* 50: 115--28.
:::

::: {#ref-j97 .csl-entry}
---------. 1997. "[Descriptions of exceptional sets in the circles for functions from the Bergman space]{.nocase}." *Czechoslovak Mathematical Journal* 47 (4): 633--49. <https://doi.org/10.1023/A:1022866501339>.
:::

::: {#ref-j00 .csl-entry}
---------. 2000. "[Complete pluripolar sets and exceptional sets for functions from the Bergman space]{.nocase}." *Complex Variables* 42: 17--23. <https://doi.org/10.1080/17476930008815268>.
:::

::: {#ref-kot .csl-entry}
Kot, Piotr. 2005. "[Exceptional sets in Hartogs domains]{.nocase}." *Canadian Mathematical Bulletin* 48: 580--86. <https://doi.org/10.4153/CMB-2005-053-0>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
