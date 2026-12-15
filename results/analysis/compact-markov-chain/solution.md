# A Compact One-Dependent Markov Chain with Jumps Bounded Away from Zero

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

Holroyd, Hutchcroft and Levy ask whether a stationary Markov chain on a compact metric space can mix exactly in a finite number of steps while every jump has length at least a fixed positive constant. We construct such a chain on a countable compact space. Its transition density is continuous and its two-step law is stationary from every starting point. The construction cancels second moments along a binary forest and uses signed Walsh characters to keep the density nonnegative.

## 1. The question

In their work on finitely dependent colorings, Holroyd, Hutchcroft and Levy ask for a stationary Markov process $(X_n)_{n\in\mathbb Z}$ on a compact metric space $(S,\rho)$ such that $X_0$ and $X_k$ are independent for some positive integer $k$, but $\rho(X_0,X_1)\ge\varepsilon$ almost surely for some $\varepsilon>0$ [1, §9 and §11(iv) of the preprint]. They rule out reversible chains. A finite state space is also impossible: on the support of the stationary law the transition matrix would have a rank-one power, hence trace one, whereas separation forces zero diagonal. See also Schramm's obstruction for hidden finite-state chains [2, Proposition 3].

**Theorem 1.** There are a countable compact metric space $S$, a probability measure $\mu$ of full support and a Markov transition kernel $P(s,dt)=p(s,t)\mu(dt)$ with continuous density such that, for all $s\in S$,

$$
P^2(s,\cdot)=\mu,\qquad P(s,\{t:\rho(s,t)\ge1\})=1.
$$

The measure $\mu$ is stationary. The resulting two-sided chain is one-dependent, and a finite coloring of its states gives a stationary one-dependent proper coloring of the integers.

The characterization by nilpotence of the centered kernel is standard; see e.g. [3, Theorem 5.7 and Proposition 6.1]. To impose separation as well, we take

$$
p(s,t)=1+\langle F(s),G(t)\rangle
$$

for centered, finitely supported vectors indexed by a countable set of coordinates. If every mixed moment $\int G_u F_v\,d\mu$ is zero, then the two-step density is one. We want $\langle F(s),G(t)\rangle=-1$ for states of the same color. The apparent trace contradiction is avoided because the vectors are not square integrable in norm: the cancellation of mixed moments is coordinate by coordinate, not under an infinite trace.

## 2. Colors, states and coordinates

Fix $m=2^{32}$, $d=m-1$. Use $2m$ colors $i=(a,r)$ in two groups $a\in\{0,1\}$, with $1\le r\le m$. In each group assign the eight triples

$$
(\eta_i,b_i,\sigma_i)\in\{0,1\}\times\{0,1\}\times\{-1,1\}
$$

equally often. The three labels will specify a parity, a child and a sign.

For integers $l\ge0$ put

$$
D_l=d\,2^l,\qquad W_l=\mathbb F_2^{32+l},\qquad
 q_l=\frac1{(l+1)(l+2)},\qquad \lambda_l=\frac2{D_l}.
$$

Let $W$ be the one-point compactification of the disjoint union of the finite discrete $W_l$, with extra point $\infty$. For example, identify the union with the positive reciprocals $1/n$ and $\infty$ with zero. A state $s=(i,x)$ consists of a color and $x\in W$. Give $S$ the sum of the discrete color metric and this metric on $W$. Draw the color uniformly, independently of $x$; give $W_l$ probability $q_l$, uniformly within it, and give $\infty$ zero probability. The telescoping sum $\sum_l q_l=1$ and the positive mass of every isolated point give a full-support law $\mu$.

Our coordinates are the vertices of two forests, one per group. Each consists of $d$ disjoint rooted infinite binary trees with children labeled $0,1$. Identify a vertex with its coordinate unit vector. For each group $a$, in the span of its roots choose regular simplex vectors $v_i$ such that

$$
\sum_{i=(a,r)}v_i=0,\quad
 \langle v_i,v_j\rangle=
 \begin{cases}1&i=j,\\-1/d&i\ne j\end{cases}
 \quad(i,j\text{ in group }a),\quad
 \sum_{i=(a,r)}v_iv_i^{\mathsf T}=\frac md I_a,
 \qquad \|v_i\|_1<3,
$$

where $I_a$ projects onto those roots. Indeed, take the rows of the $m\times d$ Haar contrast matrix multiplied by $\sqrt{m/d}$. Its $d$ columns before scaling are the normalized differences of the two halves of every nontrivial dyadic interval. They form an orthonormal basis of the mean-zero subspace, and the row sums of absolute values after scaling are at most $\sqrt{m/d}\sum_{j\ge1}2^{-j/2}<3$.

For color $i=(a,r)$ use the *other* forest, of group $1-a$. If $l\equiv\eta_i\pmod2$, let $E_i(l)$ contain the edge from each vertex at depth $l$ to its child $b_i$; otherwise let $E_i(l)$ be empty. A nonempty set has $D_l$ edges. For each fixed color all its edges, even across depths, are vertex-disjoint. Write $p_e,c_e$ for the parent and child vectors and put

$$
U_{ie}=p_e+\sigma_i c_e,\qquad V_{ie}=p_e-\sigma_i c_e.
$$

Assign the edges of $E_i(l)$ distinct nonconstant Walsh characters $\chi_{ie}$ of $W_l$ (different colors can reuse characters). There are $|W_l|-1\ge D_l$ choices, of the form $x\mapsto(-1)^{z\cdot x}$ for $z\ne0$. They have mean zero and are orthonormal under the uniform law. With signs $\epsilon_{ie}=\pm1$ to be chosen, define for $x\in W_l$

$$
\begin{aligned}
 F(i,x)&= v_i+\sqrt{\lambda_l/q_l}
          \sum_{e\in E_i(l)}\epsilon_{ie}\chi_{ie}(x)U_{ie},\\
 G(i,x)&=-v_i+\sqrt{\lambda_l/q_l}
          \sum_{e\in E_i(l)}\epsilon_{ie}\chi_{ie}(x)V_{ie}.
 \end{aligned}
$$

At $\infty$ discard the sums. Each vector has finite support and each fixed coordinate function is continuous and bounded, since its nonconstant part involves at most two layers. In contrast, for each active layer the squared norm of either edge sum, including its prefactor, is $2D_l\lambda_l/q_l=4/q_l$. Its contribution to the conditional second moment given the color is therefore four at each active layer.

## 3. Exact two-step cancellation

**Lemma 2.** For any signs and any vertex indices $u,v$,

$$
\int F_v\,d\mu=\int G_u\,d\mu=\int G_u F_v\,d\mu=0.
$$

*Proof.* Centering follows from the character means and the simplex sums. By orthonormality, entry by entry,

$$
2m\int GF^{\mathsf T}\,d\mu
 =-\sum_i v_iv_i^{\mathsf T}
  +\sum_i\sum_{l\ge0}\lambda_l
      \sum_{e\in E_i(l)}V_{ie}U_{ie}^{\mathsf T}.
$$

For each edge there are $m/8$ colors of each sign. Adding the two signs cancels both off-diagonal terms. Thus the edge contributes

$$
\frac m4\lambda_l (p_ep_e^{\mathsf T}-c_ec_e^{\mathsf T}).
$$

At a nonroot vertex the two outgoing edges cancel the incoming edge since $2\lambda_l=\lambda_{l-1}$. At a root the contribution is $(m/4)2\lambda_0=m/d$, canceled by the simplex term. For each entry only finitely many incident edges were used. □

## 4. Simultaneous positivity

For states $s=(i,x),t=(j,y)$ write $N(s,t)=\langle F(s),G(t)\rangle$. For $i=j$, the simplex term is $-1$, the root and edge terms are in opposite forests, and $\langle U_{ie},V_{if}\rangle=0$ even when $e=f$. Thus $N=-1$ on each color square.

If $i,j$ belong to different groups, only mixed root–edge terms survive. Each uses depth zero, at most once per root. Consequently

$$
|N(s,t)|\le\sqrt{\lambda_0/q_0}(\|v_i\|_1+\|v_j\|_1)<12/\sqrt d .
$$

For distinct colors in the same group we have $N=1/d$ plus an edge term. It can occur only for $x\in W_l,\ y\in W_k$ with $|l-k|\le1$, and then equals $B_{ijlk}(x,y)/\sqrt{q_lq_k}$, where

$$
B_{ijlk}(x,y)=\sqrt{\lambda_l\lambda_k}
 \sum_{\substack{e\in E_i(l)\\f\in E_j(k)}}
 \langle U_{ie},V_{jf}\rangle
 \epsilon_{ie}\epsilon_{jf}\chi_{ie}(x)\chi_{jf}(y).
$$

**Lemma 3.** The signs can be chosen so that for all such colors, layers and points,

$$
|B_{ijlk}(x,y)|\le32\sqrt{\log D_l/D_l}.
$$

*Proof.* Draw all signs independently and uniformly. For a fixed test $(i,j,l,k,x,y)$ condition on the signs of color $j$. The remaining expression is a sum of independent fair signs of color $i$ with coefficients of magnitude at most $2\sqrt{\lambda_l\lambda_k}$. Indeed each of the two vertices of $e$ meets at most one edge $f$ of color $j$. The sum of squared coefficients is at most $4D_l\lambda_l\lambda_k\le32/D_l$. Thus

$$
\Pr(|B_{ijlk}(x,y)|>u)\le2\exp(-u^2D_l/64)
$$

by the exponential moment bound $\cosh t\le e^{t^2/2}$. At the stated threshold this is $2D_l^{-16}$. There are at most $4m^2\le16D_l^2$ color pairs, at most three $k$ for each $l$, and at most $|W_l||W_k|\le8D_l^2$ point pairs. The probability of any failure is at most $768\sum_{l\ge0}D_l^{-12}<1$. □

Fix these signs. The normalized edge term is uniformly bounded by

$$
32(l+3)^2\sqrt{\frac{\log(d\,2^l)}{d\,2^l}}
 \le 32\sqrt{\frac{\log d}{d}}\,(l+3)^{5/2}2^{-l/2}<\tfrac12 .
$$

Indeed $(l+3)^{5/2}2^{-l/2}\le64$: check $0\le l\le4$, then its successive ratio is at most $(8/7)^{5/2}/\sqrt2<1$. The bound also tends to zero with $l$. The edge term is therefore continuous, including at infinity: truncating to the finitely many pairs $l,k\le L$ gives continuous functions converging uniformly. The mixed terms live on depth zero in the relevant variable, so $N$ is continuous on $S\times S$.

*Proof of Theorem 1.* The preceding estimates give $p=1+N\ge0$, with zero density within a color. By Lemma 2, integrating $N$ in either variable gives zero, since the vector at the fixed endpoint has finite support. Thus $P$ is Markov and preserves $\mu$. For every $s,t$,

$$
\int N(s,z)N(z,t)\,d\mu(z)
 =\sum_{u\in\operatorname{supp}F(s)}\sum_{v\in\operatorname{supp}G(t)}
   F_u(s)G_v(t)\int G_u(z)F_v(z)\,d\mu(z)=0.
$$

Hence the two-step density equals one. The consecutive-block laws $\mu(ds_0)\prod_{j=1}^n P(s_{j-1},ds_j)$ are consistent on all integer translates and define a stationary chain. The Markov property and $P^2(s,\cdot)=\mu$ make the past through time $n$ independent of the future from $n+2$ on. Adjacent states have distinct colors, so their distance is at least one. □

**AI usage.** OpenAI Dot developed the construction and drafted this note.

## References

1. A. E. Holroyd, T. Hutchcroft and A. Levy. [Mallows permutations and finite dependence](https://doi.org/10.1214/19-AOP1363). Ann. Probab. 48 (2020), 343–379. [Preprint (2017), pp. 40–41](https://arxiv.org/pdf/1706.09526v1#page=40).

2. A. E. Holroyd and T. M. Liggett. [Finitely dependent coloring](https://arxiv.org/pdf/1403.2448#page=4). Forum Math. Pi 4 (2016), e9.

3. M. Longla. [Copulas, $m$-dependence, and Markov chains](https://doi.org/10.1007/s11749-026-01003-0). TEST 35 (2026), 406–439.
