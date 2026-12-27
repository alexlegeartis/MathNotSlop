> Section 7, p. 32, asks for recurrences or formulas enumerating flattened parking functions of length n with k runs; p. 3 also requests a total recurrence.
>
> [Original question](https://cs.uwaterloo.ca/journals/JIS/VOL26/Harris/harris3.pdf#page=32)

# Question and answer

Elder, Harris, Markman, Tahir and Verga (Elder et al. 2023) ask in Section 7 for recurrences or formulas enumerating all flattened parking functions of length $n$ with $k$ runs. This also answers their page 3 request for the unrestricted total recurrence. We give one recurrence for all parameters, with polynomial arithmetic complexity; the separate questions on closed exponential generating functions for insertion subclasses are not addressed.

A parking function is a word over $[n]$ whose number of entries at most $v$ is at least $v$ for each $1\le v\le n$. Its runs are maximal weakly increasing consecutive blocks, and it is flattened if their initial letters weakly increase. The known single-run Catalan enumeration and insertion-subclass results of (Elder et al. 2023) are not new here.

# Recurrence

Fix a truncation $N$. After processing letters $1,\ldots,v$, let $D_v(m,k,b)$ count ordered configurations of $k$ nonempty weakly increasing words over $[v]$, having weakly increasing minima, $m$ total letters and $b$ pending boundaries. A boundary is pending if the maximum of the earlier word is at most the minimum of the following word. Require also that for each $t\le v$ the number of letters at most $t$ is at least $t$. At $v=0$ set $D_0(0,0,0)=1$ and all other entries zero.

For every predecessor $(m,k,b)$ and choices $a\ge0$, $0\le j\le b$, $c\ge a+j$, $v\le m+c\le N$, put $$f=k+a-b+j,\qquad
 b'=b-j+(k+a-1)_+-(k-1)_+.$$ Add $$D_{v-1}(m,k,b)\binom bj H(c-a-j,f)$$ to $D_v(m+c,k+a,b')$, where $H(t,f)=\binom{t+f-1}{f-1}$ for $t\ge0,f\ge1$, and $H(t,0)=\mathbf1_{\{t=0\}}$. Other states receive zero unless reached by a transition.

::: proof
*Proof.* Append copies of letter $v$ to existing words and start $a$ new words, each having minimum $v$. Because minima are ordered, the new words form a terminal segment, with each position distinguished by its order. Exactly $j$ of the $b$ old pending boundaries are resolved: select their predecessor words to receive a positive number of copies of $v$. Their following minima are at most $v-1$, so receiving even one copy of $v$ resolves them. The other $b-j$ pending predecessor words must receive zero copies. All other old words are unrestricted.

There are $\binom bj$ choices of pending predecessors and $f$ available ordered words, each of the $a$ new words and $j$ selected old words requiring at least one copy. Subtracting these mandatory copies leaves $c-a-j$ indistinguishable letters to distribute among $f$ available words, giving $H$ by stars and bars. Previously resolved boundaries stay resolved. Every newly created boundary is pending since its following minimum is $v$ and its preceding maximum is at most $v$. There are $(k+a-1)_+-(k-1)_+$ such boundaries, proving the update. Old parking inequalities persist, and the sole added one is $m+c\ge v$.

Conversely, from a successor configuration delete all copies of $v$ and the words thereby emptied. Only a terminal segment can be emptied, by ordered minima. Every earlier word, boundary status and letter allocation is uniquely recovered. Thus every successor is counted exactly once; no assumption of distinct minima or distinct intermediate words is needed.

At $v=n$, $m=n$ and $b=0$, all boundaries are strict descents. Concatenation is a parking function whose maximal runs are precisely the words in the configuration, with weakly increasing first letters. Its inverse splits a flattened parking function into its maximal runs. Consequently the requested count for each $n\le N$ is $D_n(n,k,0)$, and the total is $\sum_kD_n(n,k,0)$. ◻
:::

There are $O(N^3)$ states per layer and $O(N^3)$ choices per state, for $O(N^7)$ arithmetic operations overall and $O(N^3)$ integer cells in rolling arrays. Binomial coefficients through $2N$ can be precomputed in $O(N^2)$ elementary operations. The number of configurations is bounded by the number of concatenations with cut subsets, at most $N^m2^m$, so the integers require $O(N\log N)$ bits. No optimality claim is made. The recurrence reproduces all rows through $n=8$ of Table 1 in (Elder et al. 2023). For example the $n=9$ counts are $4862,400257,2201191,1547655,83946$, summing to $4237911$; the $n=10$ counts are $16796,2433340,22084807,28745746,5031230$, summing to $58311919$.

# Related Work

This is the unrestricted run-count problem of the 2022 preprint (published 2023), not its already enumerated insertion subclasses or its separate closed-EGF questions. Current exact title, coefficient, literature, MathNotSlop catalogue and external archive searches did not locate an earlier unrestricted general recurrence; the searches cannot establish absolute priority. The arithmetic replay is diagnostic, not a proof independent of the argument above.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot; the AI generated the recurrence, proof, and exact integer diagnostics. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent root OpenAI Dot mathematical and source audit passed, checking the pending-boundary aggregation, inverse, parking inequalities, stars-and-bars and polynomial bit bound.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale (Kravatskiy and Oseledets 2026).

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-elder2023 .csl-entry}
Elder, Jennifer, Pamela E. Harris, Zoe Markman, Izah Tahir, and Amanda Verga. 2023. "On Flattened Parking Functions." *Journal of Integer Sequences* 26: Article 23.5.8. <https://cs.uwaterloo.ca/journals/JIS/VOL26/Harris/harris3.pdf>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
