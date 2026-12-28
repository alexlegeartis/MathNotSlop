# Nonperiodicity of two Conway–Hofstadter clocks (2004)

Alexey Kravatskiy

## The question

For each positive integer $k$, let $c_k(1)=c_k(2)=1$. For $n\ge2$, let $r_k(n)$ be the unique integer in $\{1,\dots,n\}$ congruent to $kc_k(n)$ modulo $n$. Define

$$c_k(n+1)=c_k(r_k(n))+c_k(n+1-r_k(n)).$$

Both indices are between 1 and $n$, so the recurrence defines every term. This is [Pelesko (2004), Definition 1, p. 3](https://cs.uwaterloo.ca/journals/JIS/VOL7/Pelesko/pel11.pdf#page=3), including the convention that a zero remainder is replaced by the modulus.

The associated clock is defined by $t_k(1)=t_k(2)=1$ and

$$t_k(n+1)=\min\{r_k(n),n+1-r_k(n)\},\qquad n\ge2.$$

This is Definition 3 on p. 6, with the index shifted by one. The subsequent alternative expression for $c_k(n)$ in terms of $t_k(n-1)$ has an index discrepancy; the defining recurrence and clock formula above are unambiguous.

Pelesko asks in [Section 5, p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL7/Pelesko/pel11.pdf#page=9):

> Do the clocks of sequences such as $c_7$ or $c_{13}$ ever become periodic or do they always beat irregularly?

We prove the following quantitative answer for both stated examples.

**Theorem.** For every integer $n\ge52$,

$$29n\le49c_7(n)\le34n,\qquad 50n\le91c_{13}(n)\le55n.$$

Consequently, $t_7(n+1)\ge n/7$ and $t_{13}(n+1)\ge n/7$ for $n\ge52$. In particular, both clocks tend to infinity and neither is eventually periodic.

## An invariant interval

Fix positive integers $k,q,N$ and define

$$I_{k,q}=\left[\frac{7q+1}{7k},\frac{7q+6}{7k}\right].$$

Suppose $c_k(j)/j\in I_{k,q}$ for every integer $N\le j\le7N$. We claim this remains true for all $j\ge N$.

Let $n\ge7N$ and assume the interval condition holds through $n$. In particular,

$$q+\frac17\le\frac{kc_k(n)}{n}\le q+\frac67.$$

It follows that $r=r_k(n)=kc_k(n)-qn$ and

$$\frac n7\le r\le\frac{6n}{7}.$$

The other index $s=n+1-r$ also satisfies $s\ge n/7$. Both $r$ and $s$ belong to $[N,n]$ since $n\ge7N$. The recurrence gives

$$\frac{c_k(n+1)}{n+1}=\frac{r}{n+1}\frac{c_k(r)}r+\frac{s}{n+1}\frac{c_k(s)}s.$$

The right-hand side is a convex combination of two numbers in $I_{k,q}$, as $r+s=n+1$. Thus $c_k(n+1)/(n+1)\in I_{k,q}$. Strong induction proves the claim.

Moreover, once this interval condition is established, the remainder bounds apply at every $n\ge N$ and imply $t_k(n+1)\ge n/7$ by the definition of the clock.

## Exact initialization

Take $N=52$. For $(k,q)=(7,4)$, the interval is $[29/49,34/49]$; for $(k,q)=(13,7)$ it is $[50/91,55/91]$. We calculate the terms through $7N=364$ by the following equivalent integer recurrence. With $m=3,\dots,364$, form

$$u_m=kc_k(m-1)-(m-1)\left\lfloor\frac{kc_k(m-1)}{m-1}\right\rfloor,\qquad i_m=\begin{cases}u_m,&u_m>0,\\m-1,&u_m=0,\end{cases}$$

and set $c_k(m)=c_k(i_m)+c_k(m-i_m)$. The following table records the exact minimum of each integer slack over each inclusive range of $j$.

| $j$ | $49c_7(j)-29j$ | $34j-49c_7(j)$ | $91c_{13}(j)-50j$ | $55j-91c_{13}(j)$ |
|---|---:|---:|---:|---:|
|52–100|17|140|8|41|
|101–150|11|317|19|186|
|151–200|80|517|127|225|
|201–250|73|615|120|437|
|251–300|123|755|286|411|
|301–364|179|1007|320|450|

As additional checks, the first twenty terms agree with the table in Pelesko's Section 2.1, and the endpoints and sums are

| $k$ | $c_k(52)$ | $c_k(364)$ | $\sum_{j=1}^{364}c_k(j)$ |
|---|---:|---:|---:|
|7|32|222|40726|
|13|30|208|37931|

All slack minima are positive, verifying the required interval condition on $52\le j\le364$ in both cases. The invariant interval argument now gives the asserted inequalities for every $n\ge52$, and the clock bounds follow. A sequence tending to infinity cannot be eventually periodic. This answers Pelesko's question for the two named clocks. No assertion about the existence of limits of $c_k(n)/n$ is needed.

## Related Work

Pelesko establishes the recursion and its elementary global bounds and poses eventual periodicity. The invariant interval and exact finite initialization supply the present answer. Marco Mantovanelli, [A Dyadic Frequency Law for a Perturbed Hofstadter Q-Recursion](https://arxiv.org/abs/2603.16111v5) (2026), treats a different perturbed Hofstadter recursion and clock identity. No earlier exact proof for both named clocks was located in the scoped literature search.

## AI Usage

OpenAI Dot developed the invariant interval argument and exact initialization, and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the original question, all recurrence indices, the complete finite initialization, the induction, and related literature.

## References

John A. Pelesko. [Generalizing the Conway–Hofstadter $10,000 Sequence](https://cs.uwaterloo.ca/journals/JIS/VOL7/Pelesko/pel11.html). *Journal of Integer Sequences*, 7, Article 04.3.5, 2004.
