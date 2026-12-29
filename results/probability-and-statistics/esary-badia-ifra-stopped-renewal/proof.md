# IFRA preservation under independent renewal stopping (1973, 2007)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Paraphrase of [Badía and Sangüesa (2007/2008), §4 p. 11](https://doi.org/10.1017/S0269964808000016), reiterated [Badia (2011), p. 56](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F7D79C90EA63FBED8AAAEC7239C7D9D2/S0021900200007634a.pdf/div-class-title-hazard-rate-properties-of-a-general-counting-process-stopped-at-an-independent-random-time-div.pdf#page=1): Does an independent IFRA stopping time preserve discrete IFRA for arbitrary ordinary renewal counts? The 2007 and 2011 papers attribute the question to the 1973 article; the original exact wording was not available.

Let $X_1,X_2,\ldots$ be independent identically distributed finite nonnegative random variables, with $\mathbb P(X_1>0)>0$. Set $S_0=0$, $S_n=\sum_{i=1}^{n}X_i$ for each integer $n\ge1$, and define the ordinary renewal count by

$$
N(t)=\max\{n\ge0:S_n\le t\}\quad(t\ge0).
$$

Since $\mathbb P(X_1\ge\varepsilon)>0$ for some $\varepsilon>0$, the law of large numbers for the corresponding Bernoulli indicators gives $S_n\to\infty$ almost surely. Thus $N(t)$ is finite even if some interrenewal times vanish.

A finite nonnegative random time $T$ has *increasing failure rate average* (IFRA) if

$$
t\longmapsto\mathbb P(T>t)^{1/t}
 \quad\text{is nonincreasing on }(0,\infty).
$$

A nonnegative integer-valued random variable $M$ has discrete IFRA if $\mathbb P(M\ge n)^{1/n}$ is nonincreasing in the positive integer $n$. These are the definitions of ([Badía and Sangüesa (2007/2008)](https://doi.org/10.1017/S0269964808000016)).

## Theorem

If $T$ is independent of the entire sequence $(X_i)_{i\ge1}$ and $T$ has IFRA, then $N(T)$ has discrete IFRA.

## Proof

Our argument compares the total of $n+1$ nonnegative spacings with the $n+1$ sums obtained by deleting a single spacing. The average cumulative hazard controls the comparison for each realization, and independence converts it into an inequality of expectations.

Define the left survival function $g(s)=\mathbb P(T\ge s)$, $s\ge0$, and $H(s)=-\log g(s)$, with $-\log0=+\infty$. Then $H(0)=0$. Taking left limits in the IFRA inequality shows that $H(s)/s$ is nondecreasing for $s>0$. More precisely, for $0<a<b$, take positive $a_k\uparrow a$ and $b_k\uparrow b$, with $a_k<b_k$, and pass to the limit in $\mathbb P(T>a_k)^{1/a_k}\ge\mathbb P(T>b_k)^{1/b_k}$. The left survival function is needed to include renewals occurring exactly at the stopping time. Independence now gives

$$
q_n:=\mathbb P(N(T)\ge n)=\mathbb E[g(S_n)]
 \qquad(n\ge1).
$$

Fix $n\ge1$ and arbitrary nonnegative numbers $x_1,\ldots,x_{n+1}$. Write $s=\sum_{i=1}^{n+1}x_i$ and $s_i=s-x_i$. We claim

$$
g(s)\le\prod_{i=1}^{n+1}g(s_i)^{1/n}.
 \label{eq:leave-out}
$$

If $s=0$, both sides are one. If $g(s)=0$, the inequality is immediate. Otherwise $s>0$, $H(s)<\infty$, and monotonicity of $H(u)/u$ gives

$$
H(s_i)\le\frac{s_i}{s}H(s).
$$

This holds also for $s_i=0$ because $H(0)=0$. Since $\sum_i s_i=ns$, summation gives $\sum_i H(s_i)\le nH(s)$, proving [\[eq:leave-out\]](#eq:leave-out){reference-type="eqref" reference="eq:leave-out"} by exponentiation.

We use the following instance of Finner's generalized Hölder inequality ([Finner (1992)](https://doi.org/10.1214/aop/1176989534); [Bennett and Tao (2024)](https://doi.org/10.1112/plms.12633)). For independent random variables $Y_1,\ldots,Y_{n+1}$, suppose that each bounded nonnegative measurable function $f_i$ depends only on the coordinates with indices different from $i$. Then

$$
\mathbb E\prod_{i=1}^{n+1} f_i^{1/n}
 \le\prod_{i=1}^{n+1}(\mathbb E f_i)^{1/n}.
 \label{eq:holder}
$$

For completeness, integrate the product successively in the independent coordinates. When integrating coordinate $j$, the factor with index $j$ is independent of that coordinate; apply ordinary Hölder with $n$ equal exponents $n$ to the remaining factors. In each factor this replaces the underlying function $f_i$ by its integral in the coordinate just integrated, retaining its exponent $1/n$. At each subsequent step the factor with the current coordinate's index is still independent of that coordinate. Tonelli's theorem justifies the successive integrals. After all $n+1$ coordinates are integrated this is [\[eq:holder\]](#eq:holder){reference-type="eqref" reference="eq:holder"}; for $n=1$ it is independence.

Applying [\[eq:leave-out\]](#eq:leave-out){reference-type="eqref" reference="eq:leave-out"} and [\[eq:holder\]](#eq:holder){reference-type="eqref" reference="eq:holder"} with $Y_i=X_i$ and $f_i=g\!\left(\sum_{j\ne i}X_j\right)$ gives

$$
\begin{aligned}
 q_{n+1}
 &\le \mathbb E\prod_{i=1}^{n+1}
       g\!\left(\sum_{j\ne i}X_j\right)^{1/n}\\
 &\le q_n^{(n+1)/n}.
 \end{aligned}
$$

Every omitted-coordinate subsum has the same distribution as $S_n$, by the identical distribution and independence assumptions. Taking the $(n+1)$-st root proves discrete IFRA for every positive integer $n$. This includes the cases $q_n=0$ and $q_n=1$. $\square$

#### Why the previous hypotheses are unnecessary.

For a concrete example let the spacings take values $1$ and $3$, each with probability $1/2$. The support of $S_1$ is $\{1,3\}$ and that of $S_2$ is $\{2,4,6\}$. The ratio of their probability mass functions (law of $S_2$ divided by law of $S_1$) is $0,+\infty,0$ at $1,2,3$, respectively. It is not nondecreasing, so the sequence of arrival times is not ordered in the likelihood-ratio order. Take $T$ independent with continuous survival $G(t)=\exp(-H_T(t))$, where

$$
H_T(t)=
 \begin{cases}
 t,&0\le t\le1,\\
 t^2,&1<t\le2,\\
 2t,&t>2.
 \end{cases}
$$

The function $H_T$ is nondecreasing, starts at zero and tends to infinity, so this is a valid survival. Because $H_T(t)/t$ is nondecreasing, $T$ has IFRA, but $H_T$ is not convex: its derivative drops at $2$ from $4$ to $2$. Hence $T$ does not have increasing failure rate (IFR), which requires log-concavity of its survival. Neither earlier sufficient hypothesis covers this example, whereas the theorem does.

## Related Work

As reported by Badía and Sangüesa ([Badía and Sangüesa (2007/2008)](https://doi.org/10.1017/S0269964808000016)), Esary, Marshall and Proschan ([Esary, Marshall and Proschan (1973)](https://doi.org/10.1214/aop/1176996891)) already established discrete IFRA at deterministic observation times (Lemma 4.1) and when the independent observation time has the stronger IFR property (Theorem 5.2(a)). The homogeneous Poisson case also predates the present work. Badía and Sangüesa ([Badía and Sangüesa (2007/2008)](https://doi.org/10.1017/S0269964808000016)) prove IFRA preservation under likelihood-ratio ordering of the arrival times, including their technical assumption of no common time-distribution jumps. The proof above removes these restrictions. It uses the classical product-space Hölder inequality of Finner ([Finner (1992)](https://doi.org/10.1214/aop/1176989534)), also described in Remark 2.3 of Bennett and Tao ([Bennett and Tao (2024)](https://doi.org/10.1112/plms.12633)). The innovation is the comparison [\[eq:leave-out\]](#eq:leave-out){reference-type="eqref" reference="eq:leave-out"} for the general IFRA survival and its application to independent renewal counts; we make no claim of novelty for the Hölder inequality, the previously established special cases, or preservation of decreasing failure rate average. The full 1973 text and the full 1992 application section could not be retrieved, so the original attribution rests on the verified primary 2007 and 2011 restatements.

## AI Usage

OpenAI Dot developed the deterministic leave-one-out inequality and applied the product-space Hölder inequality to the renewal count.

## AI Reviewers

An independent OpenAI Dot mathematical research agent checked the complete proof, the exact 2007 and 2011 problem formulations, earlier special cases, and scoped priority. No human or formal verification is claimed.
