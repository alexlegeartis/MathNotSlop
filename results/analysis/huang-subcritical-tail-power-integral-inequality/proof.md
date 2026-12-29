# Original question

Alexey Kravatskiy

Research led by OpenAI Dot.

Fix $b,\beta>0$ and a continuous function $f:[0,b]\to[0,\infty)$ satisfying
$$
 \int_t^b f(x)^\beta\,dx\ge\int_t^b x^\beta\,dx
 \qquad(0\le t\le b). \tag{T}
$$
Huang's closing Open Problem asks:

> Does the inequality
> $$
> \int_0^b f(x)^{\lambda+\mu}\,dx
> \ge \int_0^b x^\lambda f(x)^\mu\,dx
> \tag{H}
> $$
> hold for $\lambda\ge0$, $\mu\ge0$ and $\lambda+\mu<\beta$?

*Huang (2012), p. 2031.* [Original question](https://www.m-hikari.com/ijma/ijma-2012/ijma-41-44-2012/huangqinglongIJMA41-44-2012.pdf#page=3).

The preceding Theorem 2.2 prints “only if”, but its proof assumes $\lambda+\mu\ge\beta$ and establishes sufficiency. Also $\lambda=0$ always gives equality. The following theorem resolves all parameters, with a sharp quantitative failure in the subcritical case.

# Theorem

Fix $b,\beta>0$. For all nonnegative continuous functions satisfying (T), inequality (H) holds universally, for nonnegative $\lambda,\mu$, if and only if
$$
   \lambda=0\quad\text{or}\quad \lambda+\mu\ge\beta.
$$
The entire nontrivial subcritical range fails: if $\lambda>0,\mu\ge0,\lambda+\mu<\beta$, there are admissible continuous functions violating (H), even with equality of the total $\beta$-moments $\int_0^b f^\beta=\int_0^b x^\beta$. More strongly, for each such fixed parameter quadruple,
$$
   \inf_{f\text{ satisfying }(T)}
   \frac{\int_0^b f(x)^{\lambda+\mu}\,dx}
        {\int_0^b x^\lambda f(x)^\mu\,dx}=0.
   \tag{1}
$$
The denominator is positive: when $\mu=0$ this is immediate; otherwise (T), for example at $t=b/2$, implies $f$ is positive on a set of positive Lebesgue measure away from zero. The same infimum zero holds on the subclass with total $\beta$-moment equality. In integrals exponent zero denotes the constant function 1, including at a zero of a base; this agrees with the natural interpretation of zero powers in this formula.

# Subcritical range

Write $s=\lambda+\mu$ and suppose $0<s<\beta$, $\lambda>0$. Let $c\in(0,1)$, put $M=b^{\beta+1}/(\beta+1)$, and let $0<\varepsilon\le b/(\beta+1)$. Define
$$
  q_\varepsilon(x)=\frac{2(x-b+\varepsilon)_+}{\varepsilon^2},
  \qquad
  f_\varepsilon(x)=
   \left(c^\beta x^\beta+(1-c^\beta)M q_\varepsilon(x)\right)^{1/\beta}
  \quad(0\le x\le b).
  \tag{2}
$$
Both functions are continuous and nonnegative. The ramp has total integral 1, is supported on $[b-\varepsilon,b]$, and increases from zero to $2/\varepsilon$.

For $0\le t\le b-\varepsilon$, its tail has integral 1, so $M\int_t^b q_\varepsilon=M\ge\int_t^b x^\beta dx$. For $b-\varepsilon\le t\le b$, direct integration gives
$$
  \int_t^b q_\varepsilon(x)\,dx
  =1-\frac{(t-b+\varepsilon)^2}{\varepsilon^2}
  \ge \frac{b-t}{\varepsilon}.
$$
As $M/\varepsilon\ge b^\beta$, the same estimate
$M\int_t^b q_\varepsilon\ge \int_t^b x^\beta dx$ follows. Multiplying it by $1-c^\beta$ and adding $c^\beta\int_t^b x^\beta dx$ proves (T) for every $t$, with exact equality when $t=0$. Notice the endpoint condition has been checked; mere concentration of a fixed total moment alone would not ensure every tail condition.

Let $r=s/\beta\in(0,1)$. For nonnegative $a,d$, subadditivity of the concave power gives $(a+d)^r\le a^r+d^r$. Therefore
$$
 \int_0^b f_\varepsilon^s
 \le c^s\frac{b^{s+1}}{s+1}
       +((1-c^\beta)M)^r\int_0^b q_\varepsilon^r
 = c^s\frac{b^{s+1}}{s+1}
       +((1-c^\beta)M)^r\frac{2^r}{r+1}\,
           \varepsilon^{1-r}.
 \tag{3}
$$
The last equality follows by integrating the ramp explicitly. Also, from $f_\varepsilon\ge cx$,
$$
 \int_0^b x^\lambda f_\varepsilon^\mu
 \ge c^\mu\frac{b^{s+1}}{s+1}.
 \tag{4}
$$
This holds also for $\mu=0$. For fixed $c$, the second term of (3) tends to zero as $\varepsilon\downarrow0$. Since $c^s<c^\mu$, (3) is strictly smaller than (4) for all sufficiently small $\varepsilon$. In fact their ratio has limsup at most $c^\lambda$; choosing $c\downarrow0$ after taking sufficiently small $\varepsilon$ proves the stronger sharp infimum (1). All ratios are nonnegative, so zero really is the infimum. This works for every fixed $b,\beta,\lambda,\mu$ in the subcritical regime, with no change of the source's function class or interval. The case $\lambda=0$ is identity, including $\lambda=\mu=0$.

# Known positive range

Huang's Theorems 2.1 and 2.2 directly prove the following sufficiency. Write $s=\lambda+\mu\ge\beta$. The increasing weight $x^{s-\beta}$ and (T) imply
$$
   \int_0^b x^{s-\beta}f^\beta\ge \int_0^b x^s.
$$
For $s>\beta$ this follows by integrating the tails against $(s-\beta)t^{s-\beta-1}$, using Tonelli; for $s=\beta$ it is exactly (T) at zero. Pointwise weighted AM–GM gives
$$
 \frac{\beta}{s}f^s+
 \left(1-\frac{\beta}{s}\right)x^s
       \ge x^{s-\beta}f^\beta,
$$
hence $\int f^s\ge\int x^s$. A second weighted AM–GM bound
$$
 x^\lambda f^\mu\le \frac{\lambda}{s}x^s+
                    \frac{\mu}{s}f^s
$$
then yields (H). Zero exponents follow by the same direct identities or positive weights approximation. This proof closely follows Huang Lemma 2.1/Theorems 2.1 and 2.2, not a new positive result.

# Related Work

Liu, Li and Dong (2007, Theorem 2.4) established the earlier positive range with a $\beta$-power tail and exponent sum exceeding $\beta$. The preceding results of Huang supply the remaining positive cases; this part of the proof is not new. Bougoffa's 2007 note incorrectly inferred pointwise comparison from integral-tail dominance under its printed hypotheses. His corrigendum (Lemma 1) adds a derivative restriction: in the direction $\int_t^b f\ge\int_t^b(x-a)\,dx$, the corrected pointwise conclusion assumes $f'\le1$. This stronger setting does not answer Huang's question for all continuous functions. Other related positive comparisons appear in Marinescu et al. (2012). The concentration mechanism also appears in the solution of a different reverse prefix-mass problem of Ngô (2007). The contribution here is the complete strict subcritical classification for Huang's mixed-power ratio under every terminal constraint, with preserved total moment. A scoped search of the subsequent literature and public problem and research archives found no earlier proof of this exact subcritical result; this is not a claim of exhaustive priority.

# AI Usage
OpenAI Dot developed the continuous concentration construction, derived the exact ratio bounds and prepared the exposition. No computational proof or proof assistant was used.

# AI Reviewers
A separate OpenAI Dot agent independently checked the original question, all tail and ratio estimates, endpoint conventions, the known positive range and scoped priority. The reviewer verified Bougoffa's corrigendum and its additional derivative hypothesis.

# References

Huang, Qinglong. 2012. “[New Solutions to an Open Problem](https://www.m-hikari.com/ijma/ijma-2012/ijma-41-44-2012/huangqinglongIJMA41-44-2012.pdf).” *International Journal of Mathematical Analysis* 6(41): 2029–2031.

Liu, Wen-Jun, Chun-Cheng Li, and Jian-Wei Dong. 2007. “[On an open problem concerning an integral inequality](https://emis.de/ft/20524).” *Journal of Inequalities in Pure and Applied Mathematics* 8(3): article 74.

Bougoffa, Lazhar. 2007. “[Note on an open problem](https://ftp.icm.edu.pl/packages/EMIS/journals/JIPAM/article871.html).” *Journal of Inequalities in Pure and Applied Mathematics* 8(2): article 58.

Bougoffa, Lazhar. 2007. “[Corrigendum of the paper entitled: Note on an open problem](https://ftp.gwdg.de/pub/misc/EMIS/journals/JIPAM/images/241_07_JIPAM/241_07.pdf).” *Journal of Inequalities in Pure and Applied Mathematics* 8(4): article 121.

Marinescu, Dan Ștefan, Mihai Monea, Mihai Opincariu, and Marian Stroe. 2012. “[An integral inequality](https://ssmr.ro/gazeta/gma/2012/gma3-4-2012-continut.pdf).” *Gazeta Matematica, Seria A* 30(109): 75–85.

Ngô, Quốc Anh. 2007. “[On the inverse of an integral inequality](https://rgmia.org/papers/v10n4/Kq24_en.pdf).” *RGMIA Research Report Collection* 10(4).

Kravatskiy, Alexey. 2026. “[Ngô (2007), sharp reverse power inequality](https://mathnotslop.github.io/notes/ngo-sharp-prefix-power-inverse/).”
