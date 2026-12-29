# A square-free counterexample to the factorial digit-deficit conjecture of Oller-Marcén and Grau (2010)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The conjecture

For a base $b\ge2$, let $Z_b(n)$ count trailing zeros of $n!$ in base $b$. Define $\vartheta(b)=\lim_{n\to\infty}Z_b(n)/n$ and $D_b(k)=\lfloor\vartheta(b)b^k\rfloor-Z_b(b^k)$. For positive $D_b(k)$, put $\eta(b,k)=\lfloor\log_bD_b(k)\rfloor+1$. [Oller-Marcén and Grau (2010), Conjecture 2](https://arxiv.org/pdf/1002.4175v1#page=13), repeated as [Conjecture 26 (2011)](https://cs.uwaterloo.ca/journals/JIS/VOL14/Oller/oller3.pdf#page=15), posed the conjecture:

> If $b$ is a square-free integer, then $\eta(b,k)\le\lfloor\log_b k+1\rfloor$.

Their Proposition 24 (Proposition 7 of the preprint) already identifies the square-free deficit with a prime-base digit sum; Remark 20 lists examples attaining the general bound for bases below 1000.

## Counterexample

Take $b=2310=2\cdot3\cdot5\cdot7\cdot11$, $k=2309$, and $N=b^k$. For square-free $b$, $Z_b(n)=\min_{p\mid b}v_p(n!)$. By Legendre's formula, $v_p(n!)=(n-s_p(n))/(p-1)$, where $s_p$ denotes the base-$p$ digit sum. Since $s_p(n)=O(\log n)$ for fixed $p$, $\vartheta(b)=1/10$. For $p\le7$ dividing $b$, $v_p(N!)\ge\lfloor N/p\rfloor\ge N/7-1>N/10$, while $v_{11}(N!)\le N/10$. Thus $Z_b(N)=v_{11}(N!)$. Because $10\mid N$ and multiplying by $11^k$ appends base-11 zeros, we have
$$
 D_b(k)=\frac{s_{11}(210^{2309})}{10}.
$$

To evaluate this integer sum, set $q_0=210^{2309}$ and define $q_{j+1}=\lfloor q_j/11\rfloor$, $d_j=q_j-11q_{j+1}$. Then $q_{5149}=0$, and the digit sums by successive blocks from the least significant digit are:

| Range | Sum |
|---|---:|
| 0–499 | 2487 |
| 500–999 | 2595 |
| 1000–1499 | 2460 |
| 1500–1999 | 2538 |
| 2000–2499 | 2536 |
| 2500–2999 | 2373 |
| 3000–3499 | 2511 |
| 3500–3999 | 2498 |
| 4000–4499 | 2548 |
| 4500–4999 | 2397 |
| 5000–5148 | 757 |
| **Total** | **25700** |

Consequently $D_b(k)=2570$. Since $2310\le2570<2310^2$, its base-$2310$ digit length is two. On the other hand $1\le2309<2310$, so $\lfloor\log_{2310}2309\rfloor+1=1$. This refutes the conjecture. The general upper bound with $+2$ from Oller-Marcén and Grau's Theorem 19 is therefore attained even at a square-free base.

Their separate Conjecture 23 bounds the number of unequal digit positions. It was addressed affirmatively [by Ayre (2026)](https://raw.githubusercontent.com/LuminaBench/solved-conjectures/7c4391ffdf30950cbb394731d73171783df4afe1/solves/factorial-digit-agreement/paper.tex); the counterexample here concerns the digit length of a deficit and is compatible with that result.

## AI Usage

OpenAI Dot developed the counterexample and arithmetic argument.

## AI Reviewers

An independent OpenAI Dot reviewer checked the source statement, proof, exact arithmetic, and priority.
