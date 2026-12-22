# Original question

Start at $R_0=1$ on $\{1,2,\ldots\}$. A right move has probability $p$, and a left attempt has probability $q=1-p$ and leaves the walk at 1 if it is already there. At each time $i\ge0$, an independent test is passed with probability $s_{R_i}$. Let $L_s$ be the time of the first failed test, and let $s^*$ be the decreasing rearrangement of the survival probabilities $s_j$. Thus $L_s>n$ requires passing $n+1$ tests, at times $0,\ldots,n$. Pruss (Pruss 1997, Theorem 3, p. 86) proved $\Pr(L_s>n)\le\Pr(L_{s^*}>n)$ for $0\le p\le1/2$ and every $n\ge0$. He then asked:

> “Prove or disprove that Theorem 3 also holds for $p\in(\frac12,1)$.” *[Pruss, Open Problem 1, p. 87](https://numdam.org/item/AIHPB_1997__33_1_83_0.pdf#page=6) (Pruss 1997)*



**Theorem 1**. *Take $p=19/20$, $s=(1/2,1,1/2,0,\ldots)$, and $s^*=(1,1/2,1/2,0,\ldots)$. Then $$\Pr(L_s>4)-\Pr(L_{s^*}>4)=\frac{49}{40960}>0 .$$ For $0\le n\le3$, the rearrangement inequality holds for all $p\in[0,1]$ and all survival profiles.*



# Proof

Condition on the word of left and right attempts. Its contribution to survival is its probability times the product of the survival probabilities of the visited sites, including the initial site. Write $s=(a,b,c,0,\ldots)$. Summing those products for the four-step words with $k$ left attempts gives the coefficient $C_k$ of $p^{4-k}q^k$: $$\begin{array}{c|l|rr}
 k&C_k(a,b,c)&32C_k(s)&32C_k(s^*)\\ \hline
 0&0&0&0\\
 1&ab^2c(a+c)&8&6\\
 2&a^3bc+3a^3b^2+2a^2b^2c&22&40\\
 3&4a^4b&8&64\\
 4&a^5&1&32
\end{array}$$ For one left attempt only $RLRR$ and $RRLR$ avoid site 4. For two left attempts, $LLRR$ gives $a^3bc$, $LRLR,RLLR,RLRL$ give $a^3b^2$, and $LRRL,RRLL$ give $a^2b^2c$. Each three-left word visits site 2 once and site 1 four times. The zero-left word reaches site 4, and the four-left word stays at site 1. Subtracting the last two columns yields $$\Pr(L_s>4)-\Pr(L_{s^*}>4)
     =\frac{2p^3q-18p^2q^2-56pq^3-31q^4}{32}.$$ At $p=19/20$, this is $6125/(32\cdot20^4)=49/40960$. The positive term comes from the two surviving one-left words: both test site 2 twice, favoring a larger survival probability there.

For the minimality claim, let $a,b,c,d$ be the first four scores, without any zero-tail assumption. The survival probabilities through 0, 1, 2, and 3 moves, from the same word count, are $$\begin{aligned}
 & a,\\
 & p\,ab+q\,a^2,\\
 & p^2abc+2pq\,a^2b+q^2a^3,\\
 & p^3abcd+p^2q[abc(a+b)+a^2b^2]+3pq^2a^3b+q^3a^4 .
\end{aligned}$$ For a given horizon $n$, only the first $n+1$ scores enter. Each expression is nondecreasing in every score, so replacing the sorted multiset of those scores by the $n+1$ largest rearranged scores, in the same relative order as before, cannot decrease it. Now sort those $n+1$ scores. Products such as $abc$ use the largest entries, as do the factors $a+b$ and $a^2b^2$ in the last expression. The monomials $a^\ell b$, $\ell\ge1$, are maximized by the largest score at $a$ and the next largest at $b$. Thus every term is maximized by decreasing order, proving the claim through time 3.

# Related Work

Pruss’s Theorem 1 (Pruss 1997) concerns safe arrival at a fixed site and applies at every bias. It is not a fixed-time survival statement and is unaffected by this example. The counterexample answers Open Problem 1, not the terminal-payoff comparison in Open Problem 2. Targeted searches through 2026 did not locate an earlier answer to Open Problem 1.

# AI Usage

OpenAI Dot found the survival profiles by comparing short reflected paths, derived the exact gap, and proved that every shorter horizon satisfies the rearrangement inequality.

# AI Reviewers

A separate OpenAI research agent checked the original formulation, the word counts and rational gap, and the shorter-horizon comparison, and screened for earlier answers. No Lean formalization is claimed.





Pruss, Alexander R. 1997. “One-Dimensional Random Walks, Decreasing Rearrangements and Discrete Steiner Symmetrization.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 33 (1): 83–112. <https://doi.org/10.1016/S0246-0203(97)80117-3>.




