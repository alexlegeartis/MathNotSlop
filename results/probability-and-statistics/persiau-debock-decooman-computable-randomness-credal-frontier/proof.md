# A Unique Limiting Credal Set for Computable Randomness (2020)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every infinite path on a finite alphabet has a unique smallest limiting credal set for computable randomness. The coherent lower expectation represented by this set is the pointwise supremum of the lower expectations for which the path is random, and its arbitrarily small convex enlargements also make the path random. This proves the 2020 conjecture of Persiau, De Bock and de Cooman on ‘almost’ randomness and the corresponding computable-randomness question reposed in 2026. The proof combines a polar-cone decomposition with a finite table of fair rational gains and a comparison of products of computable test supermartingales. Exact attainment is not asserted.

## 1. Original question and notation

Persiau, De Bock and de Cooman, in [*Computable randomness is about more than probabilities* (2020)](https://doi.org/10.1007/978-3-030-58449-8_12), ask in §6, pp. 181–183 ([preprint pp. 10–12](https://arxiv.org/pdf/2005.00471v1#page=12)), whether every infinite sequence on a finite alphabet is computably random for a unique most informative coherent lower expectation in an approximation sense. The question is restated in the conference version, [§8, p. 185](https://users.ugent.be/~jdbock/documents/FP-2020-SUM-paper.pdf#page=14), as proving that

> every path $\omega$ is ‘almost’ computably random for a unique maximally informative coherent lower expectation.

The authors already know that an exact most informative randomness model need not exist in the binary case. Their conjecture concerns a coherent lower expectation that is approached arbitrarily closely by randomness models. In the 2026 follow-up, [author PDF, p. 21](https://users.ugent.be/~jdbock/documents/FP-2025-JCSS-paper.pdf#page=21), Persiau, de Cooman and De Bock return to the arbitrary finite-alphabet question for several notions of randomness. We address their original notion of computable randomness only.

Let $\mathcal X$ be a nonempty finite alphabet of size $d$, and let


$$
\Delta=\left\{p\in[0,1]^d:\sum_{x\in\mathcal X}p_x=1\right\}
$$


be the probability simplex. A gamble is any real function $f$ on $\mathcal X$, identified with its vector of values. Every coherent lower expectation on this finite alphabet is represented by a unique nonempty compact convex set $C\subseteq\Delta$, called a credal set. Its lower and upper expectations are


$$
\underline E_C(f)=\min_{p\in C}p\cdot f,\qquad
  h_C(f)=\max_{p\in C}p\cdot f=-\underline E_C(-f),
$$


where $p\cdot f=\sum_x p_x f(x)$. This is the lower-envelope representation recalled in §2 of the original paper. We impose no computability assumption on $C$.

Write $\mathcal X^*$ for the set of finite words, including the empty word $\varnothing$, and $\omega_{1:n}$ for the first $n$ letters of an infinite path $\omega$. A nonnegative computable test supermartingale for $C$ is a computable function $M:\mathcal X^*\to[0,\infty)$ with $M(\varnothing)=1$ and


$$
h_C\big(x\mapsto M(sx)\big)\le M(s)\qquad(s\in\mathcal X^*).
$$


Here $sx$ is concatenation. A path is computably random for $C$ if every such test is bounded along its prefixes, as in Definition 3 of the preprint (Definition 5 of the conference paper). Proposition 4 of the preprint (Proposition 6 of the conference paper) shows that testing only recursive positive rational strict test supermartingales suffices. Recursive rational means that one algorithm returns the exact rational test value at each finite word. We use this equivalence only to choose a positive recursive rational witness of nonrandomness; the constructed tests satisfy the ordinary non-strict inequality.

## 2. Result

Fix an infinite path $\omega$. Let $\mathcal F_\omega$ be the family of nonempty compact convex $C\subseteq\Delta$ for which $\omega$ is computably random, and put $C_\omega=\bigcap_{C\in\mathcal F_\omega} C$. For any credal set $C$ and $0<\epsilon<1$, write $C^\epsilon=(1-\epsilon)C+\epsilon\Delta$.

**Theorem.** The set $C_\omega$ is a nonempty compact convex set, and $C_\omega^\epsilon\in\mathcal F_\omega$ for every $0<\epsilon<1$. The coherent lower expectation $\underline E_{C_\omega}$ is the pointwise supremum of all lower expectations for which $\omega$ is computably random. More precisely,


$$
0\le \underline E_{C_\omega}(f)-\underline E_{C_\omega^\epsilon}(f)
  =\epsilon\big(\underline E_{C_\omega}(f)-\min_{x\in\mathcal X}f(x)\big)
  \le 2\epsilon\|f\|_\infty .
$$


In the Hausdorff metric on the nonempty compact convex subsets of $\Delta$, the closure of $\mathcal F_\omega$ consists exactly of the sets containing $C_\omega$.

In particular, $C_\omega$ is the unique least almost-random credal set: every positive thickening of it within $\Delta$ makes the path random. The result is not an assertion of attainment or of effective computability of $C_\omega$.

The central idea is to turn a successful test against a slightly enlarged intersection of finitely many credal sets into finitely many computable tests, one against each constituent set. A convex-geometric decomposition of normalized gains produces a finite table of strictly fair rational gains. The table suffices for a computable strategy even when the credal sets are not computable. A product inequality then compares its individual capital processes with the original test. Compactness gives the result for all randomness models.

## 3. Common intersection and monotonicity

The vacuous model $\Delta$ belongs to $\mathcal F_\omega$ because its tests cannot increase. The family is upward closed: if $C\subseteq D$, then every test for $D$ is a test for $C$.

Let $p$ be a subsequential limit of the empirical distributions of $\omega$. The original paper's running-average bound (preprint Corollary 12, conference Corollary 14) with the selection process constantly equal to one gives $p\cdot f\le h_C(f)$ for every $C\in\mathcal F_\omega$ and every real gamble $f$. The corollary expressly permits noncomputable gambles. By separation, $p\in C$; hence $p\in C_\omega$. The intersection is compact and convex.

## 4. Finite-intersection enlargement

Let $C_1,\dots,C_m\in\mathcal F_\omega$ with $m\ge1$, and set $C=\bigcap_i C_i$, nonempty by §3. We show that $C^\epsilon\in\mathcal F_\omega$ for $0<\epsilon<1$. Suppose not. Using the positive rational test equivalence, let $M$ be a positive recursive rational test for $C^\epsilon$ unbounded on $\omega$. At each word $s$ set


$$
g_s(x)=M(sx)/M(s)-1,\qquad a_s=\max_x g_s(x).
$$


Then $g_s>-1$ coordinatewise. When $a_s>0$, define $u_s=g_s/a_s$ and $c=\epsilon/(1-\epsilon)>0$. Since


$$
0\ge h_{C^\epsilon}(g_s)
    =(1-\epsilon)h_C(g_s)+\epsilon a_s,
$$


we have $\max u_s=1$, $h_C(u_s)\le-c$. For any maximizer $x_*$, the model includes $p'=(1-\epsilon)p+\epsilon e_{x_*}$ for $p\in C$, where $e_{x_*}$ is the corresponding point mass. Consequently $1\ge p'\cdot(1+g_s)\ge\epsilon(1+a_s)$, so a fixed rational $A>\epsilon^{-1}$ bounds all positive $a_s$.

### 4.1 Uniform clipping

There is a positive integer $L$ such that every real vector $u$ with $\max u=1$ and $h_C(u)\le-c$ satisfies $h_C(v)\le-c/2$ for $v=\max(u,-L)$, componentwise. Otherwise for each integer $j$ choose a violating $u_j$, $v_j=\max(u_j,-j)$, and $p_j\in C$ with $p_j\cdot v_j>-c/2$. Along a common subsequence assume $p_j\to p\in C$ and $u_j(x)\to w_x\in[-\infty,1]$ for every $x$. When $w_x=-\infty$, also $v_j(x)\to-\infty$, so $p_x=0$: all other contributions to $p_j\cdot v_j$ are bounded above in total by 1. In finite-limit coordinates $v_j\to w_x$; divergent coordinates eventually contribute nonpositively. Hence


$$
-c/2\le\limsup_j p_j\cdot v_j
  \le \sum_{x:w_x>-\infty} p_xw_x
  =\lim_j p\cdot u_j\le-c,
$$


a contradiction. The equality uses $p_x=0$ in the divergent coordinates.

Fix $L$. The normalized clipped gains $v_s=\max(u_s,-L)$ lie in the compact set $V=\{v\in[-L,1]^d:h_C(v)\le-c/2\}$ and are rational. If there are no positive $a_s$, $M$ is nonincreasing and cannot witness nonrandomness; hence we may proceed with $V\ne\varnothing$.

### 4.2 A finite rational table of fair gains

For a credal set $K$, let $P(K)=\{t p:t\ge0,\ p\in K\}$ and $D(K)=P(K)^\circ=\{w:h_K(w)\le0\}$, where the negative polar consists of vectors whose inner product with all vectors of the cone is nonpositive. The cone $P(K)$ is convex by normalizing sums of vectors of positive total mass. It is closed: if $t_np_n\to z$, with $t_n\ge0$, $p_n\in K$, then $t_n=\sum_x(t_np_n)_x\to t=\sum_x z_x$. If $t=0$, then $z=0$; otherwise $p_n\to z/t\in K$. For the same reason $\bigcap_iP(C_i)=P(C)$. By the bipolar theorem,


$$
D(C)=\overline{D(C_1)+\dots+D(C_m)}.
$$


Indeed the polar of the sum is the intersection of summand polars, namely $P(C)$, and taking the polar again closes the sum.

For any $v\in V$, $v+(c/4)\mathbf1\in D(C)$, where $\mathbf1$ is the constant-one vector. Approximate this vector within supremum norm $c/32$ by $\sum_iw_i^0$ with $w_i^0\in D(C_i)$. Choose rational $w_i$ within supremum norm $c/(128m)$ of $w_i^0-(c/(64m))\mathbf1$. Since $h_{C_i}$ is 1-Lipschitz in the supremum norm, $h_{C_i}(w_i)\le-c/(128m)<0$; and


$$
\sum_iw_i(x)>v(x)+c/4-c/32-3c/128>v(x)+c/8
$$


for each coordinate $x$. Fix a rational $0<\delta<c/16$. The strict inequalities $\sum_iw_i(x)>v'(x)+\delta$ give an open neighborhood of $v$ in $V$. Compactness yields a finite subcover by such neighborhoods, associated with a finite ordered table of rational tuples $(w_1,\dots,w_m)$. Each vector is strictly fair against its corresponding $C_i$, and some tuple in the table has coordinatewise surplus $\delta$ for any $v\in V$. Let $B\ge1$ be a rational bound on all entries in absolute value.

The table's existence is nonconstructive, but it contains finitely many rationals and is therefore a finite part of the test programs. Given the rational $v_s$ the program can choose the first tuple satisfying the finitely many rational inequalities. A zero default if no tuple passes ensures a total procedure; the cover proves that the default is never needed for inputs $v_s$. No oracle for the credal sets is used.

### 4.3 Product dominance

Choose rational $\eta>0$ with $\eta AB\le1/2$ and $\eta A m B^2\le\delta$. For each $i$ define the recursive rational test $N_i(\varnothing)=1$ by holding capital fixed when $a_s\le0$, and otherwise using the tuple selected for $v_s$ to set


$$
N_i(sx)=N_i(s)(1+\eta a_s w_i(x)).
$$


The multiplier lies in $[1/2,3/2]$, and $h_{C_i}(w_i)\le0$ implies the supermartingale property. Thus these are positive computable tests for the respective $C_i$. For $|z|\le1/2$ one has $\log(1+z)\ge z-z^2$ (the difference is zero at 0 and has derivative $z(1+2z)/(1+z)$, with the sign of $z$ on this interval). When $a_s>0$,


$$
\begin{aligned}
 \sum_i\log\frac{N_i(sx)}{N_i(s)}
 &\ge\eta a_s\sum_i w_i(x)-\eta^2a_s^2mB^2\\
 &\ge\eta a_s v_s(x)\ge\eta g_s(x)\\
 &\ge\eta\log(1+g_s(x))=\eta\log\frac{M(sx)}{M(s)}.
\end{aligned}
$$


The second inequality uses the surplus $\delta$; the third uses clipping $v_s\ge u_s$; the fourth is $\log(1+t)\le t$ for $t>-1$. For $a_s\le0$ the left side is zero and the right side is nonpositive. Summing along the prefixes of any word gives $\prod_i N_i(s)\ge M(s)^\eta$. Each $N_i$ is bounded along $\omega$, yet $M^\eta$ is not. This contradiction proves the finite-intersection enlargement result.

## 5. The global frontier and coherence

Let $D\subseteq\Delta$ be nonempty compact convex with $C_\omega\subseteq\operatorname{int}_\Delta D$, where the interior is relative to the simplex. If $D=\Delta$ it is a randomness model. Otherwise the complement of $\operatorname{int}_\Delta D$ in $\Delta$ is compact and covered by the relatively open complements of sets in $\mathcal F_\omega$. A finite subcover gives a nonempty compact intersection $C=\bigcap_i C_i$ in $\operatorname{int}_\Delta D$, at positive Euclidean distance from the complement. Since $\Delta$ has finite diameter, $C^\epsilon\subset D$ for sufficiently small $\epsilon>0$. By §4 and upward closure, $D\in\mathcal F_\omega$.

Now $C_\omega\subseteq\operatorname{int}_\Delta C_\omega^\epsilon$ for any $0<\epsilon<1$: given $p\in C_\omega$, all $q\in\Delta$ sufficiently close to $p$ satisfy $q_x\ge(1-\epsilon)p_x$ at each positive coordinate of $p$ (each has a positive margin $\epsilon p_x$); the zero coordinates satisfy this automatically. Then $(q-(1-\epsilon)p)/\epsilon\in\Delta$. Thus every $C_\omega^\epsilon$ is a randomness model, including when $C_\omega$ lies on the boundary of the simplex. Its lower expectation is $(1-\epsilon)\underline E_{C_\omega}(f)+\epsilon\min_x f(x)$, giving the asserted uniform bound. Every $C\in\mathcal F_\omega$ contains $C_\omega$, so $\underline E_C\le\underline E_{C_\omega}$. The enlargements approach the latter as $\epsilon\downarrow0$, proving the supremum identity and its coherence.

Hausdorff limits of randomness models contain $C_\omega$; conversely for any compact convex $D\supseteq C_\omega$, $D^\epsilon\supseteq C_\omega^\epsilon$ is a randomness model and $D^\epsilon\to D$ in the Hausdorff metric. For a positive radius $\rho$, the simplex-clipped Euclidean thickening $D^{[\rho]}=\{q\in\Delta:\operatorname{dist}(q,D)\le\rho\}$ is compact convex and contains $D$ in its relative interior. If $D$ contains $C_\omega$, every such thickening is a randomness model. Conversely, if all are, their intersection is $D$, so $D\supseteq C_\omega$. This proves uniqueness of the least almost-random credal set. The one-letter alphabet is included (its simplex is a singleton).

## 6. Related work and scope

The original 2020 paper establishes the binary nonattainment example by reference to [de Cooman and De Bock (2017)](https://arxiv.org/pdf/1703.00931v1#page=8). Proposition 12 (p. 8) and the subsequent discussion (p. 9) of that paper prove the binary finite-intersection and approximation results; its expanded treatment, [*Randomness is inherently imprecise*](https://doi.org/10.1016/j.ijar.2021.06.018), Proposition 32 ([author PDF p. 27](https://users.ugent.be/~jdbock/documents/GdC-2021-IJAR-paper.pdf#page=27)), also proves closure under finite intersections of binary interval forecasts. These are antecedents of the present result, not new contributions. Likewise the 2020 paper's §7, Proposition 16 of the preprint, proves an intersection property for the expectation intervals of any one gamble. That coordinatewise statement does not furnish a coherent lower expectation simultaneously for all gambles.

The finite-alphabet question remained explicit in [Persiau's 2024 thesis, §9, p. 57](https://users.ugent.be/~jdbock/documents/FP-2024-PhD-thesis.pdf#page=77), where the discussion of smallest credal sets distinguishes work treating only binary states. The three authors' 2026 [*A comparative study of the smallest probability intervals for which a binary sequence is random*](https://doi.org/10.1016/j.jcss.2025.103734) defines almost-randomness via all strictly positive, clipped outward interval enlargements (Definition 3, p. 5 of the author PDF), recalls the binary result (Proposition 6, p. 11), and reposes the arbitrary-finite-alphabet question in its final discussion (p. 21). The present theorem answers that linked question for computable randomness. It does not answer the corresponding questions for the other randomness notions compared there.

The 2021 [six-type binary study](https://doi.org/10.1007/978-3-030-86772-0_32), the [2022 binary stationary/nonstationary comparison](https://doi.org/10.1016/j.ijar.2022.10.002), and the [2025 binary Martin-Löf and Schnorr test generalization](https://doi.org/10.1016/j.ic.2025.105328) concern distinct matters. We do not claim first use of polar cones, binary interval intersection arguments, or approximate randomness. The contribution is the complete, simultaneous finite-alphabet result for computable randomness.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
