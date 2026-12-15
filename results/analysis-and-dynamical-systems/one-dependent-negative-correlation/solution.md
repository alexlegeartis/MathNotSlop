# A One-Dependent Binary Process with Correlation Below Minus One Third

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We construct a stationary one-dependent binary process with fair marginals and lag-one correlation $-17/50$. It has two consecutive ones with probability $33/200<1/6$, disproving a conjecture of Gandolfi, Keane and de Valk. There is also more than one law at equality. Marking the occurrences of $10$ gives a stationary two-dependent hard-core process of density $67/200>1/3$, answering the proposed value in a question of Holroyd and Liggett. A second choice of parameters raises the density to approximately $0.336824$.

## 1. Two proposed bounds

A process on $\mathbb Z$ is $k$-dependent if the restrictions to index sets at distance greater than $k$ are independent. For a stationary one-dependent binary process $X$ with $\Pr(X_0=1)=1/2$, Gandolfi, Keane and de Valk [1, p. 478, Case infinity] conjectured

$$
\Pr(X_0=X_1=1)\ge \tfrac16
$$

and uniqueness at equality. Equivalently, the proposed lower bound on the lag-one correlation is $-1/3$. Bondesson [2, p. 362] also discusses this bound. We consider full one-dependence, not merely independence of individual variables at lags greater than one.

A binary process is hard-core if consecutive ones are forbidden. Holroyd and Liggett [3, Open problems (iii)] ask, in particular, whether the largest possible density of a stationary two-dependent hard-core process on $\mathbb Z$ is $1/3$.

**Theorem 1.** There is a stationary one-dependent binary process with fair marginals and

$$
\Pr(X_0=X_1=1)=\frac{33}{200},\qquad
 \operatorname{Corr}(X_0,X_1)=-\frac{17}{50}.
$$

There is a stationary two-dependent hard-core process of density $67/200$.

## 2. A signed matrix construction

We use the matrix representation of word probabilities for one-dependent processes; see [4] and [5]. The entries need not be nonnegative. The essential point is to preserve a region on which every word has positive weight. In contrast to the special family in [4, §2], which forbids $111$, all our words have positive probability.

For $r,t>0$ put $L=r+t<1$, let $e=(1,0,0)^{\mathsf T}$, and for $s\in\{-1,1\}$ set

$$
M_s=\frac12\begin{pmatrix}
  1&-s&0\\ sr&0&-st\\ 0&s&0
 \end{pmatrix},\qquad
 p(s_1\ldots s_n)=e^{\mathsf T}M_{s_n}\cdots M_{s_1} e .
$$

The empty word has weight one. The identity $M_{+}+M_{-}=ee^{\mathsf T}$ gives consistency at both ends. Summing over one unspecified sign between words $u,v$ gives

$$
p(u{+}v)+p(u{-}v)=p(u)p(v).
$$

Once positivity is proved, consistency yields a stationary law on $\{-1,1\}^{\mathbb Z}$. The last identity factors consecutive blocks separated by a gap. By iterating and summing over any other unspecified sites, it gives independence on arbitrary finite index sets at distance greater than one, hence one-dependence.

**Lemma 2.** Every word has positive weight if the following inequalities hold:

$$
L\left(r+\frac{tL}{1+L}\right)\le t,\qquad
 \frac{tL}{1-L}-r\le L(1-L),\qquad L^2(1-L)\le t.
$$

*Proof.* Normalize a column with positive first entry to $(1,x,y)^{\mathsf T}$. Multiplication by $M_s$ scales the first entry by $(1-sx)/2$ and changes the normalized coordinates to

$$
x'=\frac{s(r-ty)}{1-sx},\qquad y'=\frac{sx}{1-sx}.
$$

We prove that both maps preserve the region

$$
|x|\le L,\qquad -\frac L{1+L}\le y\le\frac L{1-L},\qquad
 L|x|-ty\le t.
$$

It contains $(0,0)$. The first entry stays positive and the bounds for $y'$ follow from $|x|\le L$. The last constraint and the second hypothesis give, respectively,

$$
r-ty\le L(1-|x|),\qquad ty-r\le L(1-L)\le L(1-|x|).
$$

Thus $|x'|\le L$. Finally $L|x'|-ty'\le t$ is equivalent to $L|r-ty|\le t$. For the positive part use the lower bound on $y$ and the first hypothesis. For the negative part use the last two hypotheses. Induction proves positivity for every length. □

*Proof of Theorem 1.* Take $r=17/50$, $t=7/25$ and $L=31/50$. The three left sides in Lemma 2 are respectively less than $0.278$, $0.117$ and $0.147$; the right sides are $0.28$, $0.2356$ and $0.28$. The stationary sign process has equiprobable signs and pair probabilities

$$
p(s_1s_2)=\tfrac14(1-rs_1s_2).
$$

Writing $X_i$ for the corresponding bit gives the claim for $X$. Put $Y_i=\mathbf 1_{\{X_i=1,\ X_{i+1}=0\}}$. Two occurrences cannot be adjacent. Index sets at distance greater than two inspect sets of bits at distance greater than one. Thus $Y$ is stationary, two-dependent and hard-core, with density $(1+r)/4=67/200$. □

## 3. Nonuniqueness and a larger density

To obtain equality in the proposed binary bound, multiply the stationary signs by independent identically distributed signs of mean $\sqrt{50/51}$, independent also of the original process. This preserves fairness and one-dependence and changes the correlation to $-(17/50)(50/51)=-1/3$. Each run of $n$ positive signs has probability at least $((1-\sqrt{50/51})/2)^n$. In contrast the stationary one-dependent process of descents $\mathbf 1_{\{U_i>U_{i+1}\}}$ of independent uniform $[0,1]$ variables has run probability $1/(n+1)!$. Both laws have two consecutive ones with probability $1/6$, yet they differ for large $n$.

The same invariant region also gives a larger hard-core density. Take the root $L$ of $1-3L^2+L^3=0$ in $(0.65,0.66)$, unique by monotonicity, and set

$$
r=1-L,\qquad t=2L-1.
$$

The first two inequalities of Lemma 2 are equalities: after clearing denominators each uses $1-3L^2+L^3=0$. The third follows from $L^2(1-L)\le4/27<0.30<t$. The attainable density is therefore

$$
\frac{2-L}{4}\simeq 0.336824.
$$

This disproves the proposed value $1/3$; we do not determine the maximum.

**AI usage.** OpenAI Dot developed the construction and drafted this note.

## References

1. A. Gandolfi, M. Keane and V. de Valk. [Extremal two-correlations of two-valued stationary one-dependent processes](https://doi.org/10.1007/BF01794435). Probab. Theory Related Fields 80 (1989), 475–480. [Conjecture, p. 478](https://link.springer.com/content/pdf/10.1007/BF01794435.pdf#page=4).

2. L. Bondesson. [On a minimum correlation problem](https://doi.org/10.1016/S0167-7152(03)00040-3). Statist. Probab. Lett. 62 (2003), 361–370.

3. A. E. Holroyd and T. M. Liggett. [Finitely dependent coloring](https://doi.org/10.1017/fmp.2016.7). Forum Math. Pi 4 (2016), e9. [Open problems (iii)](https://arxiv.org/pdf/1403.2448#page=39).

4. J. Aaronson, D. Gilat, M. Keane and V. de Valk. [An algebraic construction of a class of one-dependent processes](https://www.jstor.org/stable/2244201). Ann. Probab. 17 (1989), 128–143.

5. V. de Valk. [One-dependent processes and their Hilbert space representations](https://doi.org/10.1137/1137046). Theory Probab. Appl. 37 (1993), 176–179.
