# A Bell Obstruction to One-Sided Finite Windows

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We construct a stationary one-dependent process on a countable alphabet, with finite one-site entropy, that cannot be read from independent inputs using deterministic finite forward windows. This remains impossible with a different window length and a different rule at every site, answering a question of de Valk. The proof places finite-field Bell tests on intervals of all lengths. For a separate real-valued example, even almost surely finite random forward windows fail, whereas two-sided coding is possible with an optimal tail of order $1/r$.

## 1. The one-sided question

De Valk [1, Introduction, §12, p. 24, no. 26] asks, in connection with [2], whether every $m$-dependent sequence can be represented in law as

$$
X_i=f_i(U_i,\ldots,U_{i+K_i}),\qquad i\in\mathbb Z,
$$

with i.i.d. inputs, measurable $f_i$ and deterministic finite nonnegative integers $K_i$. Neither translation invariance of the rules nor a common bound on the lengths is required.

**Theorem 1.** There is a stationary one-dependent process on a countable alphabet, with finite one-site entropy, having no such representation, even with independent inputs of different laws.

One-dependence means that restrictions to sets at distance greater than one are independent. The forward direction of the windows matters: the theorem does not contradict the two-sided finitary coding theorem of Spinka [5, Theorem 1.1]. We make no finite-alphabet claim.

## 2. A four-variable test

Let $L,H,R$ be independent random elements. Over a finite field $\mathbb F_q$, consider

$$
A=A(L),\qquad B=B(L,H),\qquad C=C(H,R),\qquad D=D(R).
$$

This is the four-vertex path in Fritz [3, Theorem 2.4]. We use the finite-field CHSH game and its point-line interpretation [4, §5]. The following elementary estimates suffice.

**Lemma 2.** If $A,D$ are uniform, then

$$
\mathbb P(B+C=AD)\le q^{-1/2}+q^{-1}.
$$

Over $\mathbb F_2$, even for biased $A,D$, the failure probability is at least
$\min_a\mathbb P(A=a)\min_d\mathbb P(D=d)$.
Both estimates apply after conditioning on a positive-probability event of the form $\{L\in E,R\in F\}$, using the resulting endpoint laws.

*Proof.* For fixed $H$, conditional on $A=a,D=d$, the responses are independent, with laws depending only on $a$ and $d$ respectively. For the bound one can sample a whole table of responses $b(a),c(d)$ independently from these laws and average over the tables. It suffices to check deterministic tables. Zero-probability inputs can be filled arbitrarily.

For each $d$ let $s_d$ count the solutions $a$ of $b(a)+c(d)=ad$. Two different $a$'s can both solve this equation for at most one $d$, by subtraction. Thus, writing $T=\sum_d s_d$, we have

$$
T^2\le q\sum_d s_d^2\le q(T+q(q-1)),
$$

so $T/q^2\le q^{-1/2}+q^{-1}$. In the binary case the four equations cannot all hold: summing them gives $0=1$. Finally the stated conditioning preserves the independence of $L,H,R$. □

## 3. A countable alphabet

*Proof of Theorem 1.* For every $m\ge2$ put $p_m=2^{-m}$ and $q_m=2^{2m^2+4}$. Independently for every pair $(s,m)\in\mathbb Z\times\{2,3,\ldots\}$, place a vector on the successive sites of $[s,s+m+1]$:

$$
A,\ Z_1,\ldots,Z_m,\ D .
$$

Here $A,D$ are independent uniform elements of $\mathbb F_{q_m}$. Given them, choose the interior uniformly subject to $\sum_{i=1}^m Z_i=AD$. If any one interior position is omitted, all remaining entries are independent uniforms: the omitted entry is uniquely determined by them.

At each site $j$ and scale $m$, independently of everything else, keep the scale with probability $p_m$. If kept, record $m$ and all $m+2$ entries placed at $j$ by intervals of this scale, in order of their starting positions. Otherwise record nothing for that scale. Let $X_j$ be the resulting list.

The law is stationary. The list is finite almost surely since $\sum_m p_m<\infty$, so the alphabet is countable. Writing $h_2$ for binary entropy in bits, the entropy is bounded by

$$
\sum_{m\ge2}\big(h_2(p_m)+p_m(m+2)\log_2 q_m\big)<\infty.
$$

Indeed the bound holds by subadditivity for the truncated lists and passes to the generating sequence of truncations. For one-dependence, any interval meeting two sets at distance greater than one misses at least one interior site in their union. The observed coordinates from this interval are therefore independent. Independence across intervals and of the retention indicators gives the claim.

Suppose a forward representation exists. Choose $n\ge1$ with $n>K_0$, and then $m>n$ with

$$
m\ge\max_{1\le i\le n}(i+K_i).
$$

Consider the single interval $[0,m+1]$ of scale $m$. Condition only on this scale being retained at its two endpoints. Read $A,D$ there and put

$$
B=\sum_{i=1}^n Z_i,\qquad C=\sum_{i=n+1}^m Z_i,
$$

using zero for any missing interior entry. In the target law the endpoint values are still independent uniforms. All interior entries are retained with conditional probability $p_m^m$, so the conditional probability of $B+C=AD$ is at least $p_m^m$.

On the other hand, separate the independent inputs into

$$
L=U_{[0,n]},\qquad H=U_{[n+1,m]},\qquad R=U_{[m+1,\infty)} .
$$

The endpoint records depend solely on $L$ and $R$, respectively. The first sum uses only $L,H$, the second only $H,R$. The conditioning is precisely of the product form in Lemma 2. That lemma bounds the same probability by

$$
q_m^{-1/2}+q_m^{-1}<2^{-m^2}=p_m^m,
$$

a contradiction. In particular no conditioning on interior retention was used. □

## 4. A real-valued example with random windows

For this section take the same independent intervals, now all over $\mathbb F_2$, keeping every coordinate. The list at each site is a countable sequence of independent fair bits. Read it in scale and position order as a binary expansion in $[0,1]$, using a fixed convention at dyadic rationals, a null event. Call the resulting stationary one-dependent process $Y$.

**Theorem 3.** There is no realization of $Y$ on independent inputs for which each $Y_i$ can be predicted with arbitrarily high probability of exact equality from a sufficiently long finite prefix of $U_i,U_{i+1},\ldots$. In particular almost surely finite random forward windows do not suffice.

For any realization on independent inputs, if each site admits a prediction from $U_{[i-r,i+r]}$ with error at most $e_r$, then

$$
e_r\ge \frac{1}{16r+20}.
$$

There is a shift-equivariant two-sided coding with almost surely finite radius $R_*$ satisfying $\mathbb P(R_*>r)\le 2/(r+1)$.

Here a finite random window must actually determine the output, not supply an extra random index as side information. The input at a site may be an entire random element. The tail assertion concerns exact real values, not an approximation in a metric, and does not settle the countable-output question in [5, §7, open problem 2].

*Proof.* Suppose forward predictions are possible. Every $Y_i$ is then measurable up to null sets from the corresponding infinite forward sequence, by taking an almost surely convergent subsequence. A rule reading an almost surely finite prefix gives such predictions by truncation.

Take $\varepsilon=1/32$. Predict $Y_0$ with error at most $\varepsilon$ using $U_{[0,n]}$, $n\ge1$. Next predict $Y_1,\ldots,Y_n$ with total error probability at most $\varepsilon$ from their respective forward windows, all ending by some $m>n$. Use the interval $[0,m+1]$ and the same division $L,H,R$ as before. Extract $A,B$ from the predictions, and $C,D$ from the exact values on the right. Then $D$ is fair and each value of $A$ has probability at least $1/2-\varepsilon$. Failure has probability at most $2\varepsilon$, contradicting the lower bound $(1/2-\varepsilon)/2$ in Lemma 2.

For the two-sided bound take $n=2r+1$ and $m=2n$. Use predictions at every site of $[0,m+1]$ and divide the inputs into

$$
L=U_{[-r,r]},\qquad H=U_{[r+1,3r+1]},\qquad R=U_{[3r+2,5r+3]}.
$$

The left and right endpoint predictions use only $L$ and $R$ respectively. Sites $1$ through $n$ use only $L,H$; sites $n+1$ through $m$ use only $H,R$. In particular the shared inputs are independent of both settings. If $e_r\le 1/2$, Lemma 2 and a union bound give

$$
(1/2-e_r)^2\le (4r+4)e_r,
$$

which implies the asserted bound. It is immediate when $e_r>1/2$.

Finally, supply each site with an independent continuous priority and independent fair bits for all its interval roles. For each interval, use the local bits except at the interior site of highest priority. There choose the remaining bit to enforce the required sum. Given the priorities this samples exactly the independent interval laws, since any one interior bit can be solved for.

At site $i$, find the first higher priority strictly to each side. For every interval in which $i$ is interior, either it contains one of these higher sites in its interior, or the whole interval, including both endpoints, lies between the two higher sites inclusive. In the first case use the local bit; in the second all needed data are available. Endpoint bits are always local. Hence the larger of the two distances is a coding radius for the entire real value. On either side the probability of no higher priority within $r$ steps is $1/(r+1)$ by symmetry, proving the upper bound. □

**AI usage.** OpenAI Dot developed the construction and drafted this note.

## References

1. V. de Valk. [One-dependent processes: two-block-factors and non-two-block-factors](https://ir.cwi.nl/pub/13206). CWI Tract 85, 1994. [Introduction, p. 24, no. 26](https://ir.cwi.nl/pub/13206/13206D.pdf#page=28).

2. L. Rüschendorf and V. de Valk. [On regression representations of stochastic processes](https://doi.org/10.1016/0304-4149(93)90001-K). Stochastic Process. Appl. 46 (1993), 183–198.

3. T. Fritz. [Beyond Bell's theorem: correlation scenarios](https://arxiv.org/abs/1206.5115). New J. Phys. 14 (2012), 103001.

4. M. Bavarian and P. W. Shor. [Information causality, Szemerédi–Trotter and algebraic variants of CHSH](https://arxiv.org/abs/1311.5186). 2013, §5.

5. Y. Spinka. [Finitely dependent processes are finitary](https://arxiv.org/abs/1901.00123). 2020, Theorem 1.1 and §7.
