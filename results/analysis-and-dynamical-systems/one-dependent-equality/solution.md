# Equality in a One-Dependent Two-Correlation Bound

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Gandolfi, Keane and de Valk determined the least probability of two consecutive ones in a stationary one-dependent binary process whose one-site probability is between $1/4$ and $1/3$. They asked if the minimizing law is unique. We prove uniqueness by bounding the probability of three consecutive ones by twice the excess over the minimum. The proof uses a double zero in a generating function and also covers the triple zero at the right endpoint.

## 1. The bound and its equality case

Write $[w]$ for the probability of seeing the word $w$ in a stationary binary process on $\mathbb Z$. One-dependence means that index sets at distance greater than one carry independent variables. In particular, with an unspecified site denoted by $*$, we have $[u*v]=[u][v]$ for any two finite words.

**Theorem 1.** For a stationary one-dependent binary process put $p=[1]$. If $1/4\le p\le 1/3$, set

$$
a=\frac{1+\sqrt{1-3p}}3,\qquad b=1-2a .
$$

Then

$$
[11]\ \ge\ a^2 b+\tfrac12[111].
$$

The minimum of $[11]$ is $a^2 b$. The only law attaining it is that of $X_i=\mathbf 1_{\{U_i>U_{i+1}\}}$, where the $U_i$ are independent with common distribution $(a,a,b)$ on the ordered alphabet $\{1,2,3\}$.

The minimum itself is due to Gandolfi, Keane and de Valk [1, p. 478, Case 2]. The theorem answers their question about uniqueness on $1/4<p\le 1/3$. It concerns all stationary one-dependent binary laws, with no representation assumed.

## 2. The generating function

We keep the remainder in the zero-run recurrence of [1, pp. 479–480]. Put

$$
q=[11],\qquad c=[111],\qquad g_n=[0^n],\qquad h_n=[0^n111]\quad(n\ge0).
$$

Thus $g_0=1$, $g_1=1-p$ and $g_2=1-2p+q$. For $n\ge3$,

$$
\begin{aligned}
 g_n&=g_{n-1}-[0^{n-1}1]\\
    &=g_{n-1}-p g_{n-2}+[0^{n-2}11]\\
    &=g_{n-1}-p g_{n-2}+q g_{n-3}-h_{n-3}.
 \end{aligned}
$$

A second use of one-dependence gives the essential estimate

$$
c g_n=[0^n*111]=h_{n+1}+[0^n1111]\le 2h_n.
$$

Indeed $h_{n+1}\le h_n$ by stationarity, and the second word extends $0^n111$.

*Proof of Theorem 1.* Write $B=\sum_{n\ge0}g_nz^n$, $H=\sum_{n\ge0}h_nz^n$ and $G=1+zB$. The initial values and recurrence give the formal identity

$$
(1-z+pz^2-qz^3)G=1-z^4H.
$$

Since $2a+b=1$ and $a^2+2ab=p$, we have

$$
P(z)=1-z+pz^2-a^2b z^3=(1-az)^2(1-bz).
$$

Let $\varepsilon=q-a^2b$ and $\varepsilon_\pm=\max\{\pm\varepsilon,0\}$. Rearranging gives

$$
P G=1+\varepsilon_+ z^3-z^3 K,\qquad
 K=\varepsilon_-+z(H-\varepsilon B).
$$

Suppose $\delta=c/2-\varepsilon>0$. Then every coefficient of $K-\delta z B$ is nonnegative. Also $1/P$ has nonnegative coefficients since $0\le b\le a$. Thus $G$ is bounded coefficientwise by $(1+\varepsilon_+ z^3)/P$. All series in the identity converge for $0<z<R=1/a$, including $K$ by the identity itself.

As $P G\ge0$ there, $K(z)\le z^{-3}+\varepsilon_+$. By nonnegativity $K(R)$ is finite, hence so are $B(R)$ and $G(R)$. Passing to the limit gives $R^3K(R)=1+\varepsilon_+R^3$. Therefore

$$
P(z)G(z)\ \ge\ 1+\varepsilon_+z^3-z^3K(R)
     =1-(z/R)^3.
$$

The left side is $O((R-z)^2)$ as $z$ increases to $R$, whereas the right side vanishes only to first order. This contradiction proves the inequality.

For the proposed descent process, $[1]=a^2+2ab=p$ and $[11]=a^2b$ by counting strictly decreasing pairs and triples. In any minimizing process $c=0$, so every run probability $[1^n]$ is fixed: it is zero for $n\ge3$. The probability of ones at any finite collection of sites factors over its consecutive runs by one-dependence. Inclusion-exclusion then determines every word probability, proving uniqueness in law. □

**AI usage.** OpenAI Dot developed the argument and drafted this note.

## References

1. A. Gandolfi, M. Keane and V. de Valk. [Extremal two-correlations of two-valued stationary one-dependent processes](https://doi.org/10.1007/BF01794435). Probab. Theory Related Fields 80 (1989), 475–480. [Case 2, p. 478](https://link.springer.com/content/pdf/10.1007/BF01794435.pdf#page=4).
