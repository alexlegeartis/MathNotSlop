# Goldbach representations and thin sequences in the Hawkins random sieve (2000–2008)

[PDF](note.pdf) · [TeX](note.tex) · [Lean statements and verification](lean/README.md)

## The questions

Start at two. Keep the smallest remaining integer $h$ and independently delete each larger remaining integer with probability $1/h$. Repeat above $h$. Call the successive integers kept **Hawkins random primes**. The question concerns this random process alone.

In 2000, *Chance News* reported an assertion by Andrew Odlyzko and offered \$5 for the first proof.

> With probability one, for sufficiently large $n$ every even number is the sum of two random primes.

[Chance News 9.08, item 16 (2000)](https://chance.dartmouth.edu/chance_news/recent_news/chance_news_9.08.html#item16)

In 2008 Tanguy Rivoal asked for distribution bounds among polynomial values of degree at least two and among integers $a^n+b$ for fixed integers $a\ge 2$ and $b$. He also asked a broader additive question.

> What can be said about the integers which can be written as the sum of two random primes?

[Rivoal, §4, p. 808 (2008)](https://www.numdam.org/item/10.5802/jtnb.651.pdf#page=11)

## Theorem 1. Goldbach count

Write $I_j$ for the survival indicator of $j\ge2$. With probability one, as $N$ runs through **all integers** tending to infinity,

$$
R_N=\#\{(p,q):2\le p<q,\ p+q=N,\ I_p=I_q=1\}
\sim \frac{N}{2\log^2 N}.
$$

In particular, almost every realization has a threshold beyond which every integer is a sum of two distinct survivors. This implies the historical even-integer statement.

### Reveal the larger summand last

Preassign independent coins for $2\le h<j$, with success probability $1-1/h$. A success means that row $h$ spares $j$. A column $j$ survives exactly when its coins from all earlier surviving rows succeed. The empty test keeps 2. Unused coins do not affect the sieve.

Write $\mathcal F_{j-1}$ for the information in the earlier columns and set

$$
M_j=\prod_{2\le h<j:\,I_h=1}\frac h{h-1},\qquad
Q_j=\mathbb E(I_j\mid\mathcal F_{j-1})=\frac1{M_j}.
$$

For $j>N/2$, the status of $N-j$ is already known when we test $j$. We will use this predictability twice, first for all candidates and then for the candidates whose partners survived.

### One reciprocal weight

Let $Z_j=M_jI_j-1$ and $H_m=\sum_{r=1}^m1/r$, with $H_0=0$. The identities $I_j^2=I_j$ and $M_{j+1}=M_j(1+I_j/(j-1))$ give

$$
\mathbb E(Z_j\mid\mathcal F_{j-1})=0,\qquad
\mathbb E(Z_j^2\mid\mathcal F_{j-1})=M_j-1,\qquad
M_{j+1}-M_j=\frac{1+Z_j}{j-1}.
$$

Since $M_2=1$, we get $\mathbb E M_j=1+H_{j-2}$ and $\mathbb E Z_j^2=H_{j-2}$. Consequently, for any fixed real weights $b_j$,

$$
\sum_{j\ge2} b_j^2 H_{j-2}<\infty
\quad\Longrightarrow\quad
\sum_{j\ge2} b_j Z_j \text{ converges almost surely}. \tag{1}
$$

Indeed the partial sums form a martingale and orthogonality bounds their second moments by the series on the left. Apply the martingale convergence theorem. With $b_j=1/(j-1)$ the series on the left converges by comparison with $\sum j^{-2}\log j$. Summing the increment identity now gives convergence of $M_j-1-H_{j-2}$, hence $Q_j\sim1/\log j$ almost surely.

### One estimate for all targets

For each $N$, choose weights $0\le w_j\le1$ for $2\le j\le N$ determined by the hits before $j$. They may depend on $N$. Define $D_N=\sum_j w_j(I_j-Q_j)$. Each new increment $y$ has conditional mean zero and $|y|\le1$. If $x$ is the sum of the first $k$ increments, orthogonality gives $\mathbb E x^2\le k$. Also,

$$
(x+y)^4\le x^4+4x^3y+8x^2+3,
$$

by $4xy^3\le2x^2y^2+2y^4$. The term linear in $y$ averages to zero. Adding at most $8k+3$ per step gives $\mathbb E D_N^4\le4N^2$. Thus

$$
\mathbb E\sum_{N\ge2}\left(D_N\frac{\log^2 N}{N}\right)^4
\le4\sum_{N\ge2}\frac{\log^8 N}{N^2}<\infty.
$$

For each fixed array of weights, $D_N=o(N/\log^2 N)$ almost surely. This argument requires no independence across targets.

### Count the pairs

First take all weights one. We obtain $\Pi(m)=\sum_{j=2}^m I_j\sim m/\log m$ almost surely. To see the main term, divide the identity

$$
H_m\sum_{j=2}^m Q_j
=\sum_{j=2}^m Q_jH_{j-1}+\sum_{k=2}^m\frac1k\sum_{j=2}^k Q_j
$$

by $m$. The first average tends to one because $Q_jH_{j-1}\to1$. The second term is an average of averages that tend to zero since $Q_j\to0$.

Now take $w_j=I_{N-j}$ for $N/2<j\le N-2$ and zero elsewhere. Each pair contributes exactly once to $\sum_j w_j I_j$. The weights sum to $\Pi(\lfloor(N-1)/2\rfloor)$. On their support $Q_N\le Q_j\le Q_{\lfloor N/2\rfloor}$ and both bounds are asymptotic to $1/\log N$. Hence

$$
R_N=\sum_j w_jQ_j+D_N
\sim \frac{\Pi(\lfloor(N-1)/2\rfloor)}{\log N}
\sim\frac{N}{2\log^2 N}.
$$

Allowing equal summands changes the count by at most one.

## Theorem 2. Fixed deterministic sequences

Fix strictly increasing integers $t_i\ge3$ and put $c_i=1/\log t_i$, $A_n=\sum_{i=1}^n c_i$ and $A_0=0$.

- If $A_n\to\infty$, then almost surely $\sum_{i=1}^n I_{t_i}\sim A_n$.
- If $\sup_n A_n<\infty$, then almost surely only finitely many $t_i$ survive.

The null set may depend on the chosen sequence.

**Proof.** Since $c_iM_{t_i}\to1$ almost surely, count the weighted hits $c_i M_{t_i} I_{t_i}$. Their centered versions are $c_i Z_{t_i}$. In (1) take $b_{t_i}=c_i/(1+A_i)$, with all remaining weights zero. The variance series converges because $c_iH_{t_i-2}\to1$ and

$$
\frac{c_i}{(1+A_i)^2}\le\frac1{1+A_{i-1}}-\frac1{1+A_i}.
$$

Thus $Y_n=\sum_{i=1}^n c_i Z_{t_i}/(1+A_i)$ converges almost surely. If $A_n$ stays bounded, $c_i Z_{t_i}\to0$ and $c_i\to0$, so $c_iM_{t_i}I_{t_i}\to0$. Hence $I_{t_i}=0$ eventually.

If $A_n\to\infty$, summation by parts gives

$$
\frac{\sum_{i=1}^n c_i Z_{t_i}}{A_n}
=\frac{1+A_n}{A_n}Y_n-\frac1{A_n}\sum_{i=1}^n c_iY_{i-1}\longrightarrow0.
$$

Both terms tend to the same limit since the second is a weighted mean of the $Y_{i-1}$. Therefore the sum of the weighted hits is asymptotic to $A_n$. On every sufficiently late tail their weights lie between $1-\varepsilon$ and $1+\varepsilon$, and the finite prefix is negligible. This proves the claim.

## Corollary 3. Rivoal’s two families

For positive integer arguments, let $C(X)$ count hits through argument $X$. Let $V(x)$ count **distinct** surviving values at most $x$. Both cutoffs run through the natural numbers. Values below two never count.

| Sequence | $C(X)$ is asymptotic to | $V(x)$ is asymptotic to |
|---|---|---|
| Integral polynomial of degree $d\ge2$ with leading coefficient $a>0$ | $X/(d\log X)$ | $(x/a)^{1/d}/\log x$ |
| $a^n+b$ for integers $a\ge2$ and $b$ | $\log X/\log a$ | $\log\log x/\log a$ |

For an integral polynomial $P$, the derivative is eventually positive and $\log P(n)\sim d\log n$. Apply Theorem 2 on the increasing tail and the same harmonic averaging identity used for $\Pi$. The argument cutoff is asymptotic to $(x/a)^{1/d}$. Substitution gives the second count, since $\log((x/a)^{1/d})\sim(\log x)/d$. The same argument works for rational polynomials integral at positive integer arguments. A negative leading coefficient leaves only finitely many positive values.

For the exponential sequence, $\log(a^n+b)\sim n\log a$. The partial sums of its reciprocal logarithms are therefore asymptotic to $\log X/\log a$, and the cutoff is asymptotic to $\log x/\log a$.

In both cases the cutoff follows by bracketing $x$ between successive values on the increasing tail. Early repetitions cost only a bounded number of hits. All these family assertions hold almost surely **simultaneously**, by countability.

## Related Work

Hawkins introduced the sieve in 1957 ([bibliography](refs.bib)). [Rivoal (2008), pp. 800–802](https://www.numdam.org/item/10.5802/jtnb.651.pdf#page=3) credits Wunderlich for the almost-sure prime number and Mertens laws. [Neudecker and Williams (1974), §4, (10)–(11)](https://www.numdam.org/item/CM_1974__29_2_197_0.pdf#page=4) track successive survivors. Here we index every candidate to compute the variance used in (1).

Rivoal’s Theorems 1 and 2 concern runs and residue classes. His Proposition 1 compares adapted sums with conditional means. For a sum of two survivors the weights vary with the target. Revealing the larger summand last makes them predictable, and summing fourth moments controls all targets. For sparse sequences the reciprocal weight gives a deterministic variance bound.

The 2000 assertion was already attributed to Odlyzko. Searches for work from 2025 through 27 December 2026 included arXiv, Hexagon and GitHub. No priority is claimed. The historical offer concerned eventual even representations only. Current availability and eligibility are unconfirmed. This result has no implication for ordinary Goldbach.

## Verification and attribution

The [Lean project](lean/README.md) constructs the product measure and proves both theorems and Corollary 3. The historical assertion is [`Hawkins.chance_news`](https://github.com/alexlegeartis/MathNotSlop/blob/cd8cc6527b7295a6f9e8588f4e50ab75381f3463/results/number-theory/hawkins-random-prime-goldbach-and-thin-sequences/lean/Hawkins/Goldbach.lean#L113). The [axiom audit](lean/Audit.lean) reports only the three standard Lean axioms.

### AI Usage

Research led by OpenAI Dot. OpenAI Codex (GPT-6) revised the argument and formalized it in Lean.

### AI Reviewers

A separate OpenAI Dot reviewer checked the earlier additive and deterministic-subsequence arguments, including both applications. No human peer review is claimed.
