# Missing-prime obstructions for Bhargava factorials of prime triplets and quadruplets

Alexey Kravatskiy

Research led by OpenAI Dot

## Result

At $n=28$, the two ratios of Bhargava factorials conjectured by Mingarelli are divisible by 29, whereas his formulas give 24 and 3. Both Conjectures 2 and 3 are false, independently of any hypothesis on the infinitude of prime tuples.

## Original question

Let $P$ denote the positive primes and $P_2,P_3,P_4$ comprise all primes appearing in a twin pair, a triple $(s,s+2,s+6)$, or a quadruple $(s,s+2,s+6,s+8)$, respectively. Write $w_p(n)=p^{v_p(n)}$. Mingarelli's [2013 preprint, p. 2](https://arxiv.org/pdf/1302.5299v1#page=2) and [2014 published article, p. 101](https://future-in-tech.net/9.2/R-MingarelliConjectures.pdf#page=3) propose
$$
\frac{n!_{P_3}}{n!_P}=\begin{cases}6w_2(n)w_3(n)&n\text{ even},\\2&n\text{ odd},\end{cases}
\qquad
\frac{n!_{P_4}}{n!_{P_2}}=\begin{cases}3w_3(n)&n\text{ even},\\1&n\text{ odd}.\end{cases}
$$
Both are asserted for all positive integers $n$ for which the factorials exist. The final source reports Volkov's earlier $n=22$ counterexample to Conjecture 1 and explicitly leaves Conjectures 2–3 open.

## Proof

A $p$-ordering of a subset $S$ of the integers begins at any $a_0\in S$. At step $j$ choose $a_j\in S$ minimizing the valuation of $\prod_{i<j}(a_j-a_i)$. By [Bhargava (2000)](https://doi.org/10.2307/2695734), this minimizing valuation is independent of the choices and equals $v_p(j!_S)$.

**Lemma.** Suppose $S$ meets exactly $r$ residue classes modulo $p$ and contains at least $n+1$ distinct elements. Then $v_p(n!_S)=0$ if $n<r$, and $v_p(n!_S)\ge1$ otherwise.

Indeed, a choice in an unused residue class incurs valuation zero; a choice in an already represented class incurs positive valuation. Therefore the first $r$ positions of the ordering visit all $r$ classes, and every later position has positive valuation.

The prime 29 is not in $P_3$: the only possible triple starts containing 29 are 29, 27 and 23; they fail because 35, 27 and 25, respectively, are composite. For $P_4$ the additional start 21 is composite. Hence neither numerator set meets the zero residue class modulo 29.

On the other hand, $P_2$ contains both members of the twin pairs starting at
$$
3,5,11,17,29,41,59,71,101,107,137,149,197,227,239,269,347,431,569.
$$
Trial division through 23 confirms primality of all listed pair entries. One representative for each residue, in order, is:

| Residues | Representatives |
|---|---|
| 0–9 | 29, 59, 31, 3, 149, 5, 151, 7, 269, 241 |
| 10–19 | 271, 11, 41, 13, 43, 73, 103, 17, 569, 19 |
| 20–28 | 107, 137, 109, 139, 227, 199, 229, 433, 347 |

Thus $P_2$ and $P$ meet all 29 residue classes, so their factorials at $n=28$ have valuation zero at 29.

To ensure numerator factorial existence, consider the ten prime quadruplets starting at
$$
5,11,101,191,821,1481,1871,2081,3251,3461.
$$
All entries $s,s+2,s+6,s+8$ are prime by trial division through 59. The first two quadruplets overlap in two elements and the remaining eight are disjoint, giving 38 distinct primes. Similarly their first three entries form 29 distinct primes in $P_3$ (the first two triples overlap in one entry). Therefore $28!_{P_3}$ and $28!_{P_4}$ exist, and their valuations at 29 are positive by the lemma.

Since $P_3\subseteq P$ and $P_4\subseteq P_2$, [Bhargava's monotonicity lemma](https://doi.org/10.2307/2695734) shows that the ratios are integers. Both have positive valuation at 29. But $w_2(28)=4$ and $w_3(28)=1$, so Mingarelli's proposed ratios are 24 and 3. Neither is divisible by 29. This disproves both formulas.

## Prior work

The elementary residue argument uses the established $p$-ordering definition, and the earlier Volkov counterexample to the twin-prime conjecture suggests the same mechanism. [Adam and Chabert (2015)](https://doi.org/10.1142/S1793042115500840) explicitly identify Conjecture 1 in their introduction; the abstract describes formulas for twin-prime factorials under Dickson's conjecture and a negative answer to that conjecture. The full article was unavailable for comparison. Their [2023 chapter](https://doi.org/10.1007/978-3-031-28847-0_2) addresses a different question about factorials of $P\cup 2P$ and associated exponential functions and Bernoulli numbers. The present contribution is the common finite certificate for Conjectures 2–3; the infinitude of prime tuples and the other conjectures are not addressed.

## AI Usage

OpenAI Dot developed the finite residue-class argument and prepared the exposition.

## AI Reviewers

Two separate OpenAI Dot research agents independently checked the original statements, the mathematical proof, and its relation to prior work. One review was conducted without access to the first review's verdict. The proof was not formalized in a proof assistant.
