# A quantitative Bishop property for totally paranormal operators (1992)

## The historical question

Laursen (Laursen 1992, 335, question (b)) asks:

> *"Does a TPN operator have $(\beta)$? Probably the answer is yes."*
>
> [Original question, 1992](https://msp.org/pjm/1992/152-2/pjm-v152-n2-p07-p.pdf#page=14)

An operator $T$ on a complex Banach space $X$ is TPN if for all $z\in\mathbb C$ and $u\in X$, $$\|(T-zI)u\|^2\le \|(T-zI)^2u\|\,\|u\|.$$ This is not a condition on $T$ only at $z=0$.

## The quantitative estimate

::: theorem
**Theorem 1**. *Let $f:U\to X$ be holomorphic on an open subset $U\subset\mathbb C$ and let $\overline D(z_0,R)\subset U$. Write $$g(z)=(T-zI)f(z),\quad L=\|T\|+|z_0|+R,\quad
\epsilon=\max_{\overline D}\|g(z)\|.$$ Then for $0\le r<R$, $$\sup_{|z-z_0|\le r}\|f(z)\|
 \le\frac{16L+12R}{(R-r)^2}\epsilon .$$*
:::

::: proof
*Proof.* Write $d(z)=R-|z-z_0|$, and set $M=\max_{\overline D}d(z)^2\|f(z)\|$. If $M=0$ there is nothing to prove. Otherwise let $z_*$ be an interior maximizer, $d=d(z_*)>0$, $A=T-z_*I$. On the circle of radius $d/2$ around $z_*$, one has $\|f(z)\|\le4M/d^2$. Cauchy's derivative estimates give $$\|f'(z_*)\|\le8M/d^3,\qquad \|g'(z_*)\|\le2\epsilon/d .$$ Differentiating the defining equation for $g$ yields $Af'=f+g'$ and $A^2f'=g+Ag'$ at $z_*$. In particular $\|A^2f'\|\le (2L+R)\epsilon/d$. Total paranormality implies $$\|f(z_*)\|\le2\epsilon/d+
   \sqrt{8(2L+R)\epsilon M}/d^2 .$$ Multiplication by $d^2$ gives $M\le2R\epsilon+\sqrt{8(2L+R)\epsilon M}$. Using $2\sqrt{ab}\le a+b$ gives $M\le(16L+12R)\epsilon$. On the smaller disk $d(z)\ge R-r$, proving the result. ◻
:::

Property $(\beta)$ states that locally uniform convergence $(T-zI)f_n(z)\to0$ for holomorphic $f_n:U\to X$ implies locally uniform convergence $f_n\to0$. Applying the estimate to each $f_n$ on disks compactly contained in $U$, and covering a compact subset by finitely many smaller disks, proves the implication.

## Related work

Aiena (Aiena 2010) explicitly noted the question remained open in 2010. Chô, Djordjević and Duggal (Chô, Djordjević, and Duggal 2011, Remark 3.3) assert a broader conclusion for ordinary paranormal operators. Their proof passes to a quotient of bounded sequences before establishing boundedness, and normalization does not imply convergence of the original sequence. Closely related normalization errors are explicitly corrected in (Uchiyama, Tanahashi, and Braha 2013), which withdraws a broader paranormal claim. Further, (Duggal and Kubrusly 2014) gives ordinary paranormal operators lacking Dunford's property (C), excluding the broader assertion in general. The estimate above is a direct valid proof for the TPN class specified by Laursen; the earlier affirmative assertions are credited and no claim is made about all paranormal operators or absolute priority.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including Cauchy derivatives, paranormal inequality, weighted maximum and conversion to local uniform convergence. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-aiena .csl-entry}
Aiena, Pietro. 2010. "[On the spectral properties of some classes of operators]{.nocase}." *RIMS Kôkyûroku* 1678. <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1678-02.pdf>.
:::

::: {#ref-cdd .csl-entry}
Chô, M., S. V. Djordjević, and B. P. Duggal. 2011. "[Bishop's property (beta) and an elementary operator]{.nocase}." *Hokkaido Mathematical Journal* 40: 337--56. <https://doi.org/10.14492/hokmj/1319595859>.
:::

::: {#ref-dk .csl-entry}
Duggal, B. P., and C. S. Kubrusly. 2014. "[PF property and property (beta) for paranormal operators]{.nocase}." *Rendiconti Del Circolo Matematico Di Palermo* 63: 129--40. <https://doi.org/10.1007/s12215-014-0146-x>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-laursen .csl-entry}
Laursen, K. B. 1992. "[Operators with finite ascent]{.nocase}." *Pacific J. Math.* 152 (2): 323--36. <https://msp.org/pjm/1992/152-2/pjm-v152-n2-p07-p.pdf>.
:::

::: {#ref-corr .csl-entry}
Uchiyama, A., K. Tanahashi, and N. L. Braha. 2013. "Corrigendum." *Operators and Matrices* 7: 737--38. <https://doi.org/10.7153/oam-07-42>.
:::
:::
