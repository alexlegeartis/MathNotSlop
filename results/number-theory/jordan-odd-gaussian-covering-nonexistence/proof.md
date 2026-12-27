Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

# The nonexistence of odd distinct covering systems in the Gaussian integers (1967)

Alexey Kravatskiy

Research led by OpenAI Dot.

26 December 2026, revised 27 December 2026

In $G=\mathbb Z[i]$, Jordan takes a finite family of pairs $(\alpha_j,\gamma_j)$ with $|\gamma_j|>1$ and no two moduli associates. A cover means that every $z\in G$ satisfies $\gamma_j\mid z-\alpha_j$ for some $j$.

> Does there exist a covering class of residues in $G$, $\{(\alpha_j,\gamma_j)\}$, that have all $\gamma_j$ odd?
>
> [J. H. Jordan, 1967, p. 517, Question 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A3FC168C7FB2CDC11FFE4877EDFBE445/S0008414X00054511a.pdf/div-class-title-covering-classes-of-residues-div.pdf#page=4)

**Theorem.** Under these hypotheses on the moduli, if $1+i\nmid\gamma_j$ for every $j$, there is a Gaussian integer $z$ with $\gamma_j\nmid z-\alpha_j$ for every $j$.

We construct a probability law on a finite product of residue rings under which the union of all the classes has mass below $0.973$. We use the random exponent comparison of [Dai, Li, Li and Yi, §2.2](https://arxiv.org/pdf/2611.15110v1#page=6), then control the remaining prime norms by a periodic sieve. All estimates are rational.

## 1. Prime coordinates

Factor each ideal $(\gamma_j)$ into prime ideals. The exponent vectors are distinct because equality of principal ideals gives associate generators. For each prime ideal $\mathfrak p$ that occurs, let $\nu$ be its greatest exponent and use one coordinate modulo $\mathfrak p^\nu$. Every tuple of coordinates has a Gaussian representative by the Chinese remainder theorem. For $q=N\mathfrak p$, the test at exponent $e\le\nu$ occupies a fraction $q^{-e}$ of the coordinate, since reduction modulo $\mathfrak p^e$ has $q^e$ equal fibers.

The norm of $(a+bi)$ is $a^2+b^2$, by the determinant of multiplication. An odd Gaussian prime $\pi$ has coordinates of opposite parity, so its norm is $q=4n+1$ with $n\ge1$. Since $\pi$ divides the integer $\pi\bar\pi$, it divides some rational prime $p$, giving $q\mid p^2$.

* If $q=p^2$, then $\pi$ is associated to $p$. Hence $p\equiv3\pmod4$ by the Gaussian prime criterion, and there is at most one such ideal.
* If $q=p$, every prime of that norm divides $p=\pi\bar\pi$ and is associated to one of those factors. Thus there are at most two such ideals.

The first possible norms are $5,5,9$.

## 2. Controlling the mass of new classes

Expose the coordinates in order of nondecreasing norm. Each class has a last coordinate at which its exponent is positive. Given the previous coordinates, let $\alpha$ be the uniform fraction of the next coordinate that completes at least one such class whose previous tests have passed.

If $\alpha<1/4$, sample uniformly outside this event. Otherwise multiply uniform weights outside the event by $4/3$ and those inside by $(4/3)(1-1/(4\alpha))$. The weights sum to one. The conditional mass of the event is $(4/3)(\alpha-1/4)_+$, where $x_+=\max(x,0)$. The conditional density is at most $4/3$ times uniform, so an individual test at exponent $e>0$ has probability at most $4/(3q^e)$. Later choices preserve all earlier probabilities.

### A conditional stop-loss comparison

Choose an independent integer $K$ in $[0,L]$ with $L\ge\max(45,\nu)$ and

$$
\Pr(K\ge e)=\frac4{3q^e}\qquad(1\le e\le L).
$$

For test indicators $I_j$ at exponents $e_j$ and nonnegative weights $u_j$ fixed by the history, replacing all $I_j$ by $\mathbf 1_{K\ge e_j}$ can only increase the conditional expectation of $(\sum_j u_j I_j-t)_+$.

Indeed, remove a test of largest exponent, with weight $u$. Write $x$ for the remaining sum and $b$ for the sum of the remaining weights. Whenever the removed test passes, its contribution to the increase is

$$
(x+u-t)_+-(x-t)_+\le (b+u-t)_+-(b-t)_+,
$$

since the difference is nondecreasing in $x$. The replacement attains the right side whenever the removed test passes, because all other replacement tests then pass as well. Its probability of passing is at least the original one. Induction on the number of tests proves the comparison, including exponent zero, for which both tests always pass.

### Grouping by exponents

Let $T_j$ indicate that class $j$ passes the tests exposed so far. Group classes by their exponent vectors on the exposed coordinates. Start with $W=1$ and multiply it by $1+K$ at each step, using fresh independent draws. For any nonnegative weights with sum at most $b$ **in each group**, we claim

$$
\mathbb E\left[\left(\sum_j u_jT_j-t\right)_+\right]
\le \mathbb E[(bW-t)_+]. \tag{1}
$$

Initially there is one group. At a new coordinate apply the conditional comparison with weights $u_jT_j$ from the earlier tests. Fix $K=k$. Each old group retains at most $k+1$ new groups, of exponents $0,\ldots,k$. Apply the old inequality with bound $(k+1)b$ per old group, then average over $k$. This proves (1).

Before the step at $q=4n+1$, give each class ending there weight $q^{-e_j}$ for its new exponent and the others weight zero. The union bound gives $\alpha\le\sum_j u_jT_j$. Within each old group, each positive exponent occurs at most once among those classes, because later exponents all vanish and the full vectors are distinct. Thus $b=\sum_{e\ge1}q^{-e}=1/(4n)$ works. Apply (1) at $t=1/4$ and multiply by $4/3$. The new mass is at most

$$
H_n=\frac{\mathbb E[(W-n)_+]}{3n}
\le\frac{P}{12n^2},\qquad M=\mathbb E W,\quad P=\mathbb E W^2. \tag{2}
$$

The inequality uses $4n(w-n)_+\le w^2$. By the union bound, summing the charges $H_n$ bounds all covered mass. We may insert unused prime slots at any norm, charging them too and multiplying $W$ as usual, since this can only increase the bound.

## 3. A finite rational bound

For $1\le n\le9240$ use two slots if $q=4n+1$ is prime, one if it is the square of a prime congruent to $3\bmod 4$, and none otherwise. Divisibility checks through $200$ suffice since $q\le36961<200^2$.

For $n\le45$ use the identity

$$
H_n=\frac{M-n+\sum_{1\le w<n}(n-w)d_w}{3n},
\qquad d_w=\Pr(W=w).
$$

After each slot, update the probabilities for $1\le w<45$ by

$$
d'_w=\frac{3q-4}{3q}d_w+
\sum_{\substack{j\mid w\\j\ge2}}\frac{16n}{3q^j}d_{w/j}.
$$

The coefficients are precisely the probabilities of the multipliers $j=1+K$ needed here. They follow by differencing consecutive tails, since $L\ge45$. Larger values of $W$ can never return. The moments satisfy

$$
M'\le M+\frac{M}{3n},\qquad
P'\le P+\frac{(6n+1)P}{6n^2}.
$$

Indeed, the increments of $1+K$ and $(1+K)^2$ at $e\ge1$ are $1$ and $2e+1$. Sum them against $\Pr(K\ge e)$ and extend the geometric sums to infinity. Once $n>45$, use the second bound in (2) and update only $P$.

Start with $M=P=d_1=1$, the other probabilities and the total charge $S$ zero. Add each charge **before** updating. Store bounds multiplied by $C=10^{11}$, rounding each nonnegative fraction up to an integer. Subtract $nC$ exactly in the early charge. Every uncertain input has a nonnegative coefficient. The [Lean certificate](lean/Jordan/Certificate.lean) gives these scaled upper bounds.

| $n$ through | $CP$ | $CS$ |
| ---: | ---: | ---: |
| 45 | 13127481578617 | 55807713556 |
| 9240 | 203195951958855 | 85774731114 |

## 4. The remaining slots

For $n>9240$, allow two slots whenever $\gcd(4n+1,1155)=1$, with $1155=3\cdot5\cdot7\cdot11$. Every possible prime norm in this range passes the test. Each period of $1155$ consecutive indices has $2\varphi(1155)=960$ slots, since multiplication by $4$ permutes residues.

Number these slots from $k=0$. At a slot of index $n$ put $D=40000+6k$. Then $D\le5n$. Indeed, write $n=9241+1155a+r$, $0\le r<1155$. We have $k<960(a+1)$ and $6\cdot960<5\cdot1155$.

Reserve $9P/(4D)$ for this and all subsequent slots. The charge plus the next reserve fits because

$$
\frac1{12n^2}+\frac9{4(D+6)}\left(1+\frac{6n+1}{6n^2}\right)\le\frac9{4D}.
$$

After clearing denominators the required inequality follows from

$$
2D(D+6)+9D(6n+1)\le320n^2+105n\le324n^2.
$$

The reserves therefore telescope for any finite number of remaining slots. The total covered mass is at most

$$
\frac1{10^{11}}\left(85774731114+\frac{9\cdot203195951958855}{4\cdot40000}\right)
=\frac{3110544109173939}{3200000000000000}<0.973<1.
$$

Some tuple is uncovered, and its Gaussian representative avoids all the classes. $\square$

## Related Work

[Jordan, Theorem 4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A3FC168C7FB2CDC11FFE4877EDFBE445/S0008414X00054511a.pdf/div-class-title-covering-classes-of-residues-div.pdf#page=4) gives odd Gaussian classes covering the real integers. [Baczkowski and Blodgett, Theorem 4](https://math.colgate.edu/~integers/u89/u89.pdf) give odd covers in number fields with suitable pairs of ideals of norms $3$ and $5$. The Gaussian integers have no ideal of norm $3$.

[Balister et al., Theorem 3.1](https://doi.org/10.1007/s00222-021-01087-5) developed the distortion method. [Li, Wang and Yi, Theorems 1.2 and 2.2](https://arxiv.org/pdf/2302.05946v2) give its number field form and resolve the minimum modulus problem. The fiber comparison is an instance of the classical comonotonic bound of [Dhaene et al., Theorem 8](https://doi.org/10.1016/S0167-6687(02)00134-8).

[Dai, Li, Li and Yi, Lemma 2.5, Theorem 2.6, (12) and Lemma 2.8](https://arxiv.org/pdf/2611.15110v1#page=6) already use nested indicators, independent exponents and truncated probabilities in the integer setting. [Xiang, §2](https://hexagonmath.org/2612.01061v1) studies limitations there. Here we use a finite comparison grouped by exponent vectors, the multiplicities of Gaussian prime norms and a periodic sieve for the tail. The ordinary integer question lies outside this theorem.

## Verification

[Jordan.jordan_question_two](https://github.com/alexlegeartis/MathNotSlop/blob/67546ee6e7d8b291d2afa360e4c34d99e7b4a49d/results/number-theory/jordan-odd-gaussian-covering-nonexistence/lean/Jordan.lean#L110-L121) proves the full statement. The [Lean guide](lean/README.md) gives reproduction commands, axiom output and a crosswalk to the paper. An [optional Python check](verify.py) repeats the arithmetic independently. The previous $0.823$ estimate used an analytic prime-counting bound. Lean proves the theorem with the elementary $0.973$ estimate above. The current status of Jordan’s historical \$25 offer is unconfirmed.

## AI Usage

OpenAI Dot led the original research. OpenAI Codex formalized the proof, replaced the analytic tail with the periodic sieve and revised the attribution.

## AI Reviewers

A separate OpenAI Dot reviewer checked the original argument and calculation. Lean checks the revised proof.
