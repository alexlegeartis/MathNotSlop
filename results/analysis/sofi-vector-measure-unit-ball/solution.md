# When a vector measure range contains the unit ball (2007)

Alexey Kravatskiy  
Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

[Piñeiro and Rodríguez-Piazza](https://doi.org/10.1090/S0002-9939-1992-1086342-3) characterized the spaces in which every norm-compact set fits inside the range of a countably additive vector measure. [Anantharaman and Diestel](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf#page=17) characterized when such a range can equal the closed unit ball. Neither statement asks only for containment of the whole ball.

In [Problem (P), p. 273](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf#page=17), Sofi asks to characterize the Banach spaces $X$ for which

> each bounded sequence in $X$ (respectively; the unit ball of $X$) is contained inside the range of an $X$-valued measure.

The first version allows a separate countably additive measure for each sequence. The second requires a single measure for the whole closed unit ball. Both measures take values in $X$. [Rodríguez's Problem 4.1](https://arxiv.org/pdf/1607.07787v1#page=11) restates the unit-ball question.

## Theorem

For a real or complex Banach space $X$, the following are equivalent:

1. Some $X$-valued vector measure has range containing the closed unit ball $B_X$.
2. Every bounded sequence in $X$ is contained in the range of an $X$-valued vector measure, with the measure allowed to depend on the sequence.
3. $X^*$ is isomorphic to a reflexive subspace of $L_1(\mu)$ for some probability measure $\mu$.

## Proof

**(1) implies (2)** by scaling the measure.

**(2) implies (3).** A vector measure has relatively weakly compact range by the Bartle–Dunford–Schwartz theorem. Thus every sequence in $B_X$ has a weakly convergent subsequence, so the Eberlein–Šmulian theorem makes $X$ reflexive. Second, (2) applies to all norm-null sequences. [Piñeiro and Rodríguez-Piazza (1992)](https://doi.org/10.1090/S0002-9939-1992-1086342-3) showed that this norm-null condition is equivalent to $X^*$ embedding isomorphically in an $L_1$ space. Its image is reflexive. For complex $X$ the real theorem suffices by taking real parts of the complex functionals and replacing the resulting real-linear embedding $R$ by $x^*\mapsto R(x^*)-iR(ix^*)$. Its $L_1$ norm is between $\|R(x^*)\|_1$ and $2\|R\|\|x^*\|$.

To get a probability $L_1$, note that a weakly compact $K\subset L_1(\rho)$ is carried by some common $\sigma$-finite measurable set. Otherwise some $\varepsilon>0$ works so that for every $\sigma$-finite set, some $y\in K$ has more than $\varepsilon$ of its mass outside it (if no such $\varepsilon$ exists, take the union of supports chosen at each $\varepsilon=1/m$). Choose $y_n\in K$ with more than $\varepsilon$ of its mass on $A_n=\{y_n\ne0\}\setminus\bigcup_{i<n}\{y_i\ne0\}$. These sets are disjoint, and the functions $\phi_n$ of modulus at most one, supported on $A_n$ and taking $\phi_n y_n=|y_n|$ there, give a bounded map $y\mapsto(\int\phi_n y)_n$ into $\ell_1$. It takes $K$ into a weakly compact, hence norm compact set by the Schur property. Its coordinate sizes must tend uniformly to zero, contradicting the $n$-th coordinate for $y_n$. Apply this fact to the weakly compact image of $B_{X^*}$. On the common support, choose an equivalent probability with positive density and divide the functions by that density to preserve the $L_1$ norm.

**(3) implies (1).** Write $J:X^*\to L_1(\mu)$ for the embedding, $\|Jx^*\|_1\ge a\|x^*\|$ with $a>0$. Since $X^*$ is reflexive, so is $X$; therefore $A=J^*:L_\infty(\mu)\to X$. For $x\in aB_X$, the map $Jx^*\mapsto x^*(x)$ has norm at most one. By Hahn–Banach it extends to some $g\in B_{L_\infty(\mu)}$, meaning $Ag=x$.

In the real case work on the original measure space times $[0,1]\times\{+,-\}$, with the product $\sigma$-algebra. Set
$$
g_E(\omega)=\int_0^1 \bigl(\mathbf1_E(\omega,t,+)-\mathbf1_E(\omega,t,-)\bigr)\,dt,\qquad
\nu(E)=a^{-1}A g_E.
$$
Every scalar projection of $\nu$ is countably additive by Fubini with the integrable density $Jx^*$. The Orlicz–Pettis theorem upgrades weak subseries convergence over disjoint sets to norm countable additivity. Since the possible $g_E$ are exactly the $L_\infty$ unit ball (take the subgraphs of the positive and negative parts in the two copies), the range of $\nu$ contains $B_X$. Over the complex field take four copies with coefficients $1,-1,i,-i$, realizing separately real and imaginary parts of any function in the complex $L_\infty$ unit ball. $\square$

## Related Work

[Piñeiro and Rodríguez-Piazza (1992)](https://doi.org/10.1090/S0002-9939-1992-1086342-3) already characterize norm-null sequences and norm compact sets without a reflexivity hypothesis. [Anantharaman and Diestel (1991), Proposition A, as stated by Sofi](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf#page=17), give the isometric criterion when the original unit ball must *equal* the range. Their theorem also proves the converse here after an equivalent renorming and scaling. [Sofi's 2012 restatement](https://doi.org/10.2298/FIL1205037S) describes the two containment conditions as equivalent. [Rodríguez (2026), p. 2](https://arxiv.org/pdf/2611.32070v1#page=2) records the necessary dual $L_1$ embedding for unit-ball containment; that paper's new theorem concerns the different condition that each *weakly compact* set be contained in a vector measure range. This note combines established results to answer both versions of Sofi's question and makes no priority claim.

## AI Usage

OpenAI Dot, using GPT-6.3 Astra with Max reasoning, assisted in finding the reduction, checking the sources, and writing the proof.

## AI Reviewers

A separate OpenAI Dot review checked both quantifier orders, the complex case, and the distinction from the earlier equality theorem.
