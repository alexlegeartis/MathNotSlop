# A seventh-order recurrence for the ceiling Pisot sequence L(4,9) (2016)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Original question

[OEIS A048582](https://oeis.org/A048582/internal) defines the ceiling Pisot sequence by

$$
a_0=4,\quad a_1=9,\quad a_{n+2}=\left\lceil a_{n+1}^2/a_n\right\rceil \quad(n\ge0).
$$

On July 25, 2016, Chai Wah Wu conjectured the recurrence

$$
a_n=3a_{n-1}-2a_{n-2}+a_{n-3}+a_{n-4}-2a_{n-5}+a_{n-6}-a_{n-7}\qquad(n\ge7).
$$

**Theorem.** This recurrence holds for every $n\ge7$.

## Proof

Define the integer linear sequence $b_n$ by the proposed recurrence and initial values $4,9,21,49,115,270,634$. These are the first seven terms of $L(4,9)$. It suffices to prove

$$
b_m>0,\qquad 0\le D_m:=b_mb_{m+2}-b_{m+1}^2<b_m \quad(m\ge0).
$$

The resulting inequality $b_{m+2}-1<b_{m+1}^2/b_m\le b_{m+2}$ identifies the two sequences by induction.

### Exact root enclosure

The generating function is $N(z)/q(z)$, where

$$
\begin{aligned}
q(z)&=1-3z+2z^2-z^3-z^4+2z^5-z^6+z^7,\\
N(z)&=4-3z+2z^2-3z^4+z^5-2z^6.
\end{aligned}
$$

Put

$$
\begin{aligned}
Q(x)&=x^7q(1/x)=(x-1)(x^6-2x^5-x^3-2x^2-1),\\
P(x)&=x^6N(1/x)=4x^6-3x^5+2x^4-3x^2+x-2.
\end{aligned}
$$

For $w\in\mathbb C$, write $|w|_1=|\Re w|+|\Im w|$, $|w|_*=\max(|\Re w|,|\Im w|)$. For a center $c$, let $h=1/1000$, $T_j(c)=Q^{(j)}(c)/j!$. The following table records the exact ceiling $U$ of $10^6(|T_0(c)|_1+\sum_{j=2}^7 |T_j(c)|_1h^j)$ and floor $V$ of $10^6h|T_1(c)|_*$ obtained by rational substitution.

| $1000c$ | $U$ | $V$ |
|---:|---:|---:|
| $-919$ | 936 | 19043 |
| $1000$ | 12 | 5000 |
| $2349$ | 50470 | 133105 |
| $-32\pm752i$ | 2076 | 3197 |
| $316\pm847i$ | 1474 | 2892 |

As $U<V$, Rouché's theorem implies exactly one root counted with multiplicity in each disk $|z-c|<h$. The seven disks are disjoint and exhaust all roots. They are simple; conjugation makes the real-centered roots real. The root at $1$ is exact. Let $\lambda$ be the root near $2.349$, so $2.34<\lambda<2.36$. The five roots other than $1,\lambda$ have modulus less than $0.93$. Distinct roots are separated by more than $1/3$, since the smallest center separation is $\sqrt{348^2+95^2}/1000>1/3+2h$.

### Tail estimate

Partial fractions give

$$
b_m=\sum_{Q(r)=0}\frac{P(r)}{Q'(r)}r^m.
$$

Indeed $q(z)=\prod_r(1-rz)$, and the coefficient of $(1-rz)^{-1}$ is $N(1/r)/\prod_{s\ne r}(1-s/r)=r^6N(1/r)/Q'(r)$.

At $r=1$ the residue coefficient is $1/5$. Put $A=P(\lambda)/Q'(\lambda)$. Since $2<\lambda<3$,

$$
P(\lambda)=\lambda^5(4\lambda-3)+2\lambda^4-3\lambda^2+\lambda-2>131.
$$

In $Q'(\lambda)=\prod_{s\ne\lambda}(\lambda-s)$ the real factors are positive and each conjugate pair has positive product; all factors have modulus below $4$. Hence $0<Q'(\lambda)<4^6$ and $A>131/4096>1/40$.

For each of the five remaining roots, $|P(r)|\le15$, $|Q'(r)|>(1/3)^6$, and the residue coefficient has modulus less than $10935$. Consequently

$$
b_m=A\lambda^m+1/5+e_m,\qquad |e_m|<60000(0.93)^m.
$$

The exact integer inequality $60000\cdot93^{220}<100^{219}$ gives $|e_m|<1/100$ for every $m\ge220$.

Fix such an $m$ and put $t=A\lambda^m>1$, $u_i=1/5+e_{m+i}$ for $i=0,1,2$, so $b_{m+i}=\lambda^i t+u_i$, $0.19<u_i<0.21$. Then

$$
D_m=t(\lambda^2u_0-2\lambda u_1+u_2)+u_0u_2-u_1^2.
$$

The coefficient of $t$ differs from $(\lambda-1)^2/5$ by less than $(\lambda+1)^2/100<0.113$. The bounds on $\lambda$ give $0.24<\lambda^2u_0-2\lambda u_1+u_2<0.49$. Also $|u_0u_2-u_1^2|<0.09$. Therefore

$$
D_m>0.24t-0.09>0,\qquad D_m<0.49t+0.09<t+0.19<b_m.
$$

All terminating decimals denote exact rational constants.

### Finite integer certificate

Starting with the seven initial values, apply the linear recurrence through $b_{221}$. For each block, compute the minimum and maximum of the integers $\lfloor1000D_m/b_m\rfloor$, after verifying the positive lower bound for $b_m$.

| Indices $m$ | Minimum | Maximum | Lower bound on $b_m$ |
|---|---:|---:|---:|
| 0–49 | 0 | 963 | 4 |
| 50–99 | 359 | 370 | 1 |
| 100–149 | 364 | 364 | 1 |
| 150–199 | 364 | 364 | 1 |
| 200–219 | 364 | 364 | 1 |

Every entry is obtained by exact integer recurrence evaluation, multiplication, subtraction and division with remainder. Since all floors are nonnegative and below 1000, $0\le D_m<b_m$. In particular $D_1=0$; no strict lower bound is required.

Together with the tail estimate, this proves the determinant window for every $m$. Dividing by $b_m$ and using uniqueness of the ceiling recursion yields $a_m=b_m$ for all $m$. The recurrence follows.

## Related work

* D. W. Boyd, [Linear recurrence relations for some generalized Pisot sequences](https://doi.org/10.1093/oso/9780198536680.003.0025), 1993, treats the floor plus an offset. Ordinary ceiling differs from the Shallit floor-plus-one rule when the quotient is an integer; here $a_3=49$, not $50$.
* S. B. Ekhad, N. J. A. Sloane, D. Zeilberger, [Automated proofs (or disproofs) of linear recurrences satisfied by Pisot sequences](https://arxiv.org/abs/1609.05570v3), 2016, give the closely related spectral and finite-prefix verification framework, explicitly excluding endpoint offset values in Section 2.
* The Omega Institute's TrureTuring project, [proof of $L(6,7)$](https://github.com/the-omega-institute/trureturing/pull/27351), Nov. 2026; T. Kabiri, [Four Ceiling Pisot Recurrences](https://doi.org/10.5281/zenodo.24207512), Nov. 2026, treat other fourth-order recurrences. Kabiri's [Two Ceiling Pisot Sequences Satisfying a Fifth-Order Recurrence](https://raw.githubusercontent.com/tahahhsr-code/pisot-ceiling-recurrences/b1967e257bb03c796ce6abc7dbbf0fc69238d039/paper/Kabiri_A048590_A048592_OEIS_revised.pdf) gives a closely related spectral analysis for $L(8,9)$ and $L(9,10)$, Lemma 7 and Proposition 8.
* Z. He, [Exact first failures of two formal Pisot recurrences of Boyd](https://worldresearchstate.com/research/papers/WRS-P009200/v/1/paper.pdf), 2026, treats two different floor and floor-plus-one sequences.

The contribution here is the exact all-index recurrence for $L(4,9)$, not novelty of the general method.

**AI Usage:** OpenAI Dot developed the proof and drafted the note. **AI Reviewers:** A separate OpenAI Dot researcher independently verified the original conjecture, every rational root and finite integer certificate, the tail estimates, and scoped prior work. No Lean formalization of this proof is claimed.

## AI Reviewers

The note was independently reviewed.
