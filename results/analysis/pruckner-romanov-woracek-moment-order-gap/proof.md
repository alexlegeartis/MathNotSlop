# A maximal gap in the Hamburger moment growth bound (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Question and result

Let $(s_n)$ be an indeterminate Hamburger moment sequence with $s_0=1$, and let $b_{n,n}>0$ denote the leading coefficient of its $n$-th orthonormal polynomial. Write $\rho$ for the common order of the entries of its Nevanlinna matrix. [Berg and Szwarc (2014), Proposition 7.1](https://arxiv.org/abs/1310.0247) give the estimates

$$
 A:=\limsup_{n\to\infty}\frac{2n\log n}{\log s_{2n}}
 \le B:=\limsup_{n\to\infty}\frac{n\log n}{\log(b_{n,n}^{-1})}
 \le \rho\le1.
$$

[Pruckner, Romanov, and Woracek (2015), p. 23](https://arxiv.org/pdf/1512.08146v1#page=23) close their paper with the question:

> Are there moment problems for which
> $$
> \limsup_{n\to\infty}\frac{2n\ln n}{\ln s_{2n}}
> <\limsup_{n\to\infty}\frac{n\ln n}{\ln b_{n,n}^{-1}}\,?
> $$

This question is retained in the [final author manuscript of the journal version](https://haraldworacek.github.io/homepage/Downloads/JournalPapers/2017/73.pdf#page=23) and repeated in [Pruckner's 2017 thesis, Open Problem 4, p. 97](https://doi.org/10.34726/hss.2017.26532).

**Theorem.** For each $r\in(0,1]$ there exists a symmetric indeterminate Hamburger moment sequence with $A=0$ and $B=\rho=r$.

## Proof

### Construction and indeterminacy

Fix $\alpha=1/r\geq1$ and put
$$
u_n=(n+1)^{-\alpha}\left(\frac{\log(n+2)}{\log2}\right)^{-2}\qquad(n\geq0).
$$
Let $N_1=4$ and $N_{j+1}=N_j^2$. Set
$$
\ell_n=\begin{cases}
u_n e^{-2N_j},&n=N_j\text{ for some }j\ge1,\\
u_n,&\text{otherwise}.
\end{cases}
$$
We have $\ell_0=1$, $0<\ell_n\leq u_n\leq1$, and $\sum_n\ell_n<\infty$. In particular at $\alpha=1$ the eventual terms of the series for $u_n$ are dominated by a constant multiple of $1/(n(\log n)^2)$.

Use zero diagonal and off-diagonal Jacobi coefficients
$$
a_n=(\ell_n\ell_{n+1})^{-1/2},\qquad n\ge0,\qquad a_{-1}=0.
$$
Favard's theorem determines a normalized strictly positive Hamburger moment sequence whose orthonormal polynomials satisfy
$$
P_{-1}=0,\quad P_0=1,\qquad
xP_n=a_n P_{n+1}+a_{n-1}P_{n-1}.
$$
The second-kind polynomials satisfy $Q_0=0$, $Q_1=1/a_0$, and the same recurrence for $n\ge1$.

For $U=P,Q$, at zero the recurrence gives
$$
\frac{U_{n+1}(0)}{\sqrt{\ell_{n+1}}}
=-\frac{U_{n-1}(0)}{\sqrt{\ell_{n-1}}}\qquad(n\ge1).
$$
Since $P_1(0)=0$ and $Q_1(0)=\sqrt{\ell_1}$, induction yields
$$
\begin{aligned}
P_{2m}(0)&=(-1)^m\sqrt{\ell_{2m}},&P_{2m+1}(0)&=0,\\
Q_{2m}(0)&=0,&Q_{2m+1}(0)&=(-1)^m\sqrt{\ell_{2m+1}}.
\end{aligned}
$$
Thus
$$
\sum_{n\ge0}\bigl(|P_n(0)|^2+|Q_n(0)|^2\bigr)=\sum_{n\ge0}\ell_n<\infty.
$$
By the classical limit-circle criterion ([Berg–Szwarc, Theorem 1.1](https://arxiv.org/abs/1310.0247), or [Eckhardt–Kostenko, Theorems 2.3 and 2.5](https://doi.org/10.1007/s00020-018-2446-6)), the sequence is indeterminate.

### Moment-growth order

The coefficient of $P_0$ in $x^mP_0$ equals $s_m$ by orthonormality. Iterating the recurrence expresses $s_m$ as the sum of products of edge weights over the length-$m$ closed walks from zero on the nonnegative integer path, where the edge $\{k,k+1\}$ has weight $a_k$. This is a finite sum. No closed walk has odd length, so every odd moment vanishes and the sequence is symmetric.

Every $a_k\geq1$, and $a_{N_j}\geq e^{N_j}$. For $n\geq2N_j$, choose the closed walk of length $2n$ that travels from zero to $N_j$, crosses $\{N_j,N_j+1\}$ back and forth $n-N_j$ times, then returns to zero. Its weight is
$$
\left(\prod_{k=0}^{N_j-1}a_k\right)^2a_{N_j}^{2(n-N_j)}.
$$
All walk weights are positive, so $\log s_{2n}\geq2(n-N_j)N_j\geq nN_j$. For each $n\geq2N_1$ select $j$ satisfying $2N_j\leq n<2N_{j+1}$. The denominator is positive, and
$$
0\leq\frac{2n\log n}{\log s_{2n}}
\leq\frac{2\log n}{N_j}
\leq\frac{2\log(2N_j^2)}{N_j}\longrightarrow0.
$$
Hence $A=0$, as an ordinary limit.

### Leading-coefficient order

The recurrence gives $b_{0,0}=1$ and $b_{n+1,n+1}=b_{n,n}/a_n$. For $n\geq1$,
$$
\begin{aligned}
L_n:=\log(b_{n,n}^{-1})
&=\sum_{k=0}^{n-1}\log a_k\\
&=-\tfrac12\log\ell_0-\sum_{k=1}^{n-1}\log\ell_k-\tfrac12\log\ell_n.
\end{aligned}
$$
The expression $C_n$ obtained by replacing $\ell$ with $u$ obeys
$$
C_n=\alpha n\log n+O(n\log\log(n+2)).
$$
Indeed the main sum is $\alpha\log(n!)$, the half-weight endpoint contributes $O(\log n)$, and the logarithmic correction is $O(n\log\log(n+2))$. Since $L_n\geq C_n>0$ for $n\geq1$, we get $B\leq1/\alpha$.

Now choose $n_j=N_{j+1}-1$. This index is not modified. Exactly $N_1,\ldots,N_j$ occur in the interior of the sum, each contributing $2N_i$ beyond its baseline term. As successive $N_i$ increase by factors of at least four, their sum is at most $(4/3)N_j$. Thus
$$
L_{n_j}=C_{n_j}+O(N_j)=C_{n_j}+o(n_j\log n_j),
$$
since $n_j=N_j^2-1$. Therefore $n_j\log n_j/L_{n_j}\to1/\alpha$ and $B=1/\alpha=r$.

### Actual Nevanlinna order

If $r<1$ and $r<p\leq1$, then
$$
\sum_{n\geq0}\bigl(|P_n(0)|^2+|Q_n(0)|^2\bigr)^p
=\sum_{n\geq0}\ell_n^p
\leq\sum_{n\geq0}(n+1)^{-\alpha p}<\infty.
$$
[Berg and Szwarc (2014), Theorem 1.2](https://arxiv.org/abs/1310.0247) gives $\rho\leq p$. Letting $p$ decrease to $r$ yields $\rho\leq r$. When $r=1$, use the universal bound $\rho\leq1$. In either case $B\leq\rho$ gives the reverse inequality. This proves the theorem.

At $r=1$ the difference $B-A=1$ is maximal. The summable logarithmic factor in $u_n$ ensures indeterminacy also at this endpoint.

## Prior results

[Pruckner, Romanov, and Woracek (2015), Corollary 3.6](https://arxiv.org/abs/1512.08146v1) already gives arbitrary strict gaps between $B$ and $\rho$. The first-gap question is repeated in [Pruckner's thesis (2017), Open Problem 4, p. 97](https://doi.org/10.34726/hss.2017.26532) using the orders of the generating functions from Corollary 5.15. [Reiffenstein and Woracek (2025), pp. 50–52](https://arxiv.org/abs/2504.00182v1) discuss a family with a gap between a leading-coefficient bound and the actual order, and leave equality of the lower bounds for that family unresolved. Our construction addresses the different, original existence question with $A=0$ and $B=\rho>0$.

## AI Usage

OpenAI Dot identified the problem, developed the proof, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent checked the exact source, the mathematical proof, and the scope of relevant prior results.
