# Neutral Family Spectra with Shared Founders (2012)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The original question

Remark 2.3 of [Champagnat, Lambert and Richard (2012)](https://arxiv.org/pdf/1209.6205v1#page=8), pp. 8--9 of the September 2012 preprint (arXiv:1209.6205v1), allows general birth and spontaneous mutation events. In particular, a birth may replace both the mother's and the child's types with either one common new type or two different new types. The authors ask whether their results for the two original models, written in a unified notation, extend to this broader class.

> "whether $\ldots$ they hold for all linear birth and death processes with mutations." [Champagnat, Lambert and Richard (2012)](https://arxiv.org/pdf/1209.6205v1#page=8), Remark 2.3.

Their Proposition 3.1, equation (6), gives an exact expectation for the frequency spectrum, and Propositions 3.4--3.6 give almost-sure limits and large-size asymptotics. We refute the universal extension and replace these spectrum formulas for the general independent constant-probability model. We do not assert extensions of the separate oldest- and largest-family extreme-value theorems.

## The corrected mean spectrum

Start with one individual. Each individual independently gives birth at rate $b>0$, dies at rate $d\geq0$, and experiences spontaneous mutation at rate $\theta\geq0$. Each mutation introduces a type not previously present. At a birth, independently of the past, exactly one of the following occurs:

-   with probability $p_0$, both individuals retain the mother's previous type;

-   with probability $p_1$, only the daughter receives a new type;

-   with probability $p_S$, both receive the same new type;

-   with probability $p_D$, they receive distinct new types.

The four probabilities are nonnegative and sum to one; in [Champagnat, Lambert and Richard (2012)](https://arxiv.org/pdf/1209.6205v1#page=8), Remark 2.3 the probability $p_2$ is $p_S+p_D$. All types are neutral: event rates do not depend on the type. The process is nonexplosive, since the total population is dominated by a rate-$b$ Yule process and the total rate of events is proportional to the population size.

Let $Z(t)$ be the total number alive, with growth rate $r=b-d$. Write $C(u)$ for the number of carriers at elapsed time $u$ of a type founded by one individual. Because no mutation can reintroduce a previously used type, $C$ is an ordinary linear birth--death process with rates 

$$
B=bp_0,\qquad D=d+\theta+b(p_S+p_D),\qquad k=B-D.
$$

 A daughter-only mutation leaves the number of carriers unchanged; a double mutation removes one carrier. A type founded by a pair has size distributed as the sum of two independent copies $C_1(u)+C_2(u)$. Define 

$$
h_1=\theta+bp_1+2bp_D,\qquad h_2=bp_S.
$$

 These are the rates per living individual of new types with one and two founders, respectively, and $r-k=h_1+2h_2$.

Let $P_i(u)=\Pr(C(u)=i)$, $Q_i(u)=\Pr(C_1(u)+C_2(u)=i)$, for integers $i\geq0$. With 

$$
W(u)=1+B\int_0^u e^{kv}\,dv,\qquad
s(u)=\frac{e^{ku}}{W(u)},\qquad x(u)=W(u)^{-1},
$$

 the probabilities are 

$$
P_0=1-s,\quad P_i=sx(1-x)^{i-1}\ (i\geq1),
\qquad Q_i=\sum_{j=0}^i P_jP_{i-j}.
$$

 The argument $u$ is suppressed on the right. These include the degenerate cases $k=0$ and $B=0$ (using $0^0=1$). Indeed the generating function $1-e^{ku}(1-z)/[1+(W(u)-1)(1-z)]$ solves the usual backward equation $\partial_u G=BG^2-(B+D)G+D,\ G(0,z)=z$; expansion gives the stated probabilities.

For $0\leq a\leq t$, let $M_t^{i,a}$ count types with exactly $i\geq1$ living carriers at time $t$ that were founded at most $a$ time units earlier. The ancestral type is included when $a=t$. Let $M_t$ count all extant types.

::: theorem
**Theorem 1.** For every $t>0$ and $0\leq a\leq t$, 

$$
{\mathbb E}M_t^{i,a}
=e^{rt}\int_0^a e^{-ru}\bigl(h_1P_i(u)+h_2Q_i(u)\bigr)\,du+
\mathbf{1}_{a=t}P_i(t).
\qquad\text{(1)}
$$

 In particular, 

$$
{\mathbb E} M_t=s(t)+e^{rt}\int_0^t e^{-ru}
\bigl((r-k)s(u)-h_2s(u)^2\bigr)\,du.
\qquad\text{(2)}
$$

 The unified expected frequency spectrum of [Champagnat, Lambert and Richard (2012)](https://arxiv.org/pdf/1209.6205v1#page=8) holds for all $i,a,t$ in this model if and only if $h_2=0$.
:::

::: proof
*Proof.* At a founding event at time $v$, the subsequent size of the new type has law $P_i(t-v)$ or $Q_i(t-v)$, according to its number of founders, by the branching property. The two distinct types from a $p_D$ event each have law $P_i(t-v)$. They can be counted separately by linearity of expectation. The conditional intensities of these events are their respective rates times $Z(v-)$. Applying the counting-process compensator identity to the conditional expectations and using ${\mathbb E}Z(v)=e^{rv}$ shows that the expected count of size-$i$ types founded in $dv$ is 

$$
e^{rv}\bigl(h_1P_i(t-v)+h_2Q_i(t-v)\bigr)\,dv.
$$

 Nonnegativity permits integration and summation by Tonelli's theorem. Integrate over $v\in[t-a,t]$ and add the ancestral type when appropriate to obtain (1). No type is counted twice because new types have fresh labels. Summing over $i$ and using $\sum_{i\geq1}Q_i=2s-s^2$ gives (2).

In the notation above the integrand in equation (6) of [Champagnat, Lambert and Richard (2012)](https://arxiv.org/pdf/1209.6205v1#page=8) is $e^{r(t-u)}(r-k)P_i(u)$. The difference from the corrected integrand is $e^{r(t-u)}h_2(Q_i(u)-2P_i(u))$. As $u\downarrow0$, $P_1\to1$, $P_2\to0$, $Q_1\to0$, and $Q_2\to1$. Thus for $h_2>0$ the difference is strictly positive for $i=2$, and strictly negative for $i=1$, throughout a sufficiently small positive age interval. If $h_2=0$ it vanishes identically. ◻
:::

The discrepancy is also strictly negative in the total-family mean (2) for $h_2>0$. It does not require either a non-supercritical or a degenerate population. Take $b=4,d=1,\theta=1/10,p_0=4/5,p_1=1/10,p_S+p_D=1/10$. Then $r=3,B=16/5,D=3/2,k=17/10$. Varying $p_S$ while keeping $p_S+p_D$ fixed changes the spectrum, despite identical total-population and single-founder clonal laws. The rates used in the original unified formulas therefore cannot distinguish these models.

## Almost-sure limits

Suppose $r>0$, and let $M_t(a)$ count all extant types of age at most $a$. For $a\geq t$ use the all-age interpretation, including the ancestral type. Define for $0\leq a\leq\infty$ 

$$
J_i(a)=\int_0^a e^{-ru}(h_1P_i(u)+h_2Q_i(u))\,du,\qquad
J(a)=\sum_{i\geq1}J_i(a),\qquad J=J(\infty).
$$

 These finite constants satisfy $J(a)=\int_0^a e^{-ru}((r-k)s(u)-h_2s(u)^2)\,du$. Let $V=\lim_{t\to\infty}e^{-rt}Z(t)$, the usual birth--death martingale limit. For completeness, the first two moment equations give 

$$
{\mathbb E}(e^{-rt}Z(t))=1,\qquad
{\mathbb E}(e^{-2rt}Z(t)^2)=1+(b+d)(1-e^{-rt})/r.
$$

 Hence the martingale converges almost surely and in $L^2$. Its Laplace transform follows from the one-founder generating function with $B=b,D=d,k=r$: it has mass $d/b$ at zero and, conditional on being positive, is exponentially distributed with rate $r/b$. Extinction also has probability $d/b$, so $V>0$ almost surely on survival, as in [Champagnat, Lambert and Richard (2012)](https://arxiv.org/pdf/1209.6205v1#page=8), Proposition 2.2.

::: theorem
**Theorem 2.** Almost surely, simultaneously for integers $i\geq1$ and all $0\leq a\leq\infty$, 

$$
e^{-rt}M_t^{i,a}\ \longrightarrow\ VJ_i(a),\qquad
e^{-rt}M_t(a)\ \longrightarrow\ VJ(a).
$$

 If $h_1+h_2>0$, then $J>0$, and on survival $M_t^{i,a}/M_t\to J_i(a)/J$.
:::

::: proof
*Proof.* Fix a finite $a$. For $t>a$, condition on the complete forest at time $t-a$. Descendant trees of its $Z(t-a)$ living individuals evolve independently. Every type founded after $t-a$ remains within one such tree, including types with two founders (both descend from one birth). Consequently the new size-$i$ counts are independent with a common distribution, say that of $Y_i(a)$, conditional on the past. The count excludes the root's original type. By (1), its mean is $e^{ra}J_i(a)$; its second moment is finite since it is bounded by the descendant population at age $a$. The same holds for the all-size count $Y(a)$.

At deterministic times $t_j=jh>a$, where $h>0$ is fixed, the conditional variance formula yields 

$$
{\mathbb E}\bigl(e^{-rt_j}M_{t_j}^{i,a}
-e^{-r(t_j-a)}Z(t_j-a)J_i(a)\bigr)^2
=e^{-2rt_j}{\mathbb E}Z(t_j-a)\operatorname{Var}Y_i(a)
\leq C_a e^{-rt_j}.
$$

 The same estimate holds for $M_{t_j}(a)$. Chebyshev's inequality, Borel--Cantelli, and martingale convergence prove the claimed limits along each such mesh.

To interpolate, let $A(t)$ count all births, deaths and spontaneous mutations up to time $t$, and put $\lambda=b+d+\theta$. The compensated count $L(t)=A(t)-\lambda\int_0^t Z(s)\,ds$ has second moment $\lambda\int_0^t e^{rs}\,ds$. Doob's inequality and Borel--Cantelli on the intervals $[0,n+1]$ show $e^{-rt}L(t)\to0$ almost surely; the probabilities of $\sup_{s\leq n+1}|L(s)|>\epsilon e^{rn}$ are summable for each $\epsilon>0$. Also 

$$
e^{-rt}\int_0^t Z(s)\,ds
=\int_0^t e^{-ru}\,e^{-r(t-u)}Z(t-u)\,du\longrightarrow V/r
$$

 by pathwise dominated convergence, since the normalized population is globally bounded along each convergent path. Thus $e^{-rt}A(t)\to\lambda V/r$.

For $t_j\leq t\leq t_j+h$, at most three type indicators change at each event, and at most two types age out of the window per founding event between $t_j-a$ and $t_j-a+h$. At the fixed mesh endpoints there are almost surely no events; this holds for all of the countably many meshes and window lengths used below. Therefore 

$$
|M_t^{i,a}-M_{t_j}^{i,a}|
\leq3[A(t_j+h)-A(t_j)]
+2[A(t_j-a+h)-A(t_j-a)].
$$

 The analogous bound holds for the all-size count. Multiplying by $e^{-rt_j}$, its limiting upper bound is $(\lambda V/r)(3+2e^{-ra})(e^{rh}-1)$, which tends to zero as $h\downarrow0$. The additional difference between the normalizations $e^{-rt}$ and $e^{-rt_j}$ is bounded by the normalized mesh count times $1-e^{-rh}$. Take the countable meshes $h=1/m$, first also restricting $a$ to nonnegative rationals and intersecting the resulting probability-one events for all $i$. Monotonicity in $a$ and the continuity of the integrals extend the limits to all finite $a$.

Finally, an extant type older than $a$ must have had a carrier at time $t-a$, since a type cannot be reintroduced. Thus there are at most $Z(t-a)$ such types. The normalized upper bound tends to $e^{-ra}V$. Let $a\to\infty$ through integers to obtain the all-age limits. When mutations occur at positive rate, the integrand defining $J$ is strictly positive near zero; dividing the limits gives the asserted fraction. With no mutations $J=0$, and we make no assertion involving the ratio $J_i/J$. ◻
:::

## The large-size coefficient

Assume $k>0$ and $h_1+h_2>0$, so $r>k$ and $B>0$. Write 

$$
\nu=r/k>1,\quad
I_i=\int_0^\infty e^{-ru}P_i(u)\,du,\quad
K_i=\int_0^\infty e^{-ru}Q_i(u)\,du,\quad
c_\nu=\Gamma(\nu+1)B^{\nu-1}k^{-\nu}.
$$



::: theorem
**Theorem 3.** As $i\to\infty$, 

$$
I_i\sim c_\nu i^{-\nu-1},\qquad
K_i\sim \left(2+\frac{k}{B}(\nu-1)\right)c_\nu i^{-\nu-1}.
$$

 Consequently the coefficient in the limit $J_i(\infty)$ is $c_\nu[h_1+h_2(2+(k/B)(\nu-1))]$, strictly larger than the original coefficient $c_\nu(r-k)$ when $h_2>0$.
:::

::: proof
*Proof.* Change variables to $x=1/W(u)$. Then $e^{ku}=(k+Dx)/(Bx)$, $s=(k+Dx)/B$, and $du=-dx/[x(k+Dx)]$. It follows that 

$$
I_i=B^{\nu-1}\int_0^1 x^\nu(k+Dx)^{-\nu}(1-x)^{i-1}\,dx.
$$

 For $\eta>-1$ and bounded continuous $g$ on $[0,1]$, substitution $y=ix$ and dominated convergence give 

$$
i^{\eta+1}\int_0^1 x^\eta(1-x)^{i-1}g(x)\,dx
\longrightarrow g(0)\Gamma(\eta+1).
$$

 Indeed $(1-y/i)^{i-1}\leq e^{-y/2}$ for $0\leq y\leq i$, $i\geq2$. This proves the first assertion. For $i\geq2$ the convolution formula gives 

$$
Q_i=2(1-s)P_i+(i-1)s^2x^2(1-x)^{i-2}.
$$

 The integral of the first term divided by $I_i$ tends to $2(1-k/B)$. The integral of the second term is 

$$
(i-1)B^{\nu-2}\int_0^1 x^{\nu+1}(k+Dx)^{1-\nu}(1-x)^{i-2}\,dx.
$$

 The same asymptotic (with $i-1$ in place of $i$) shows that its ratio to $I_i$ tends to $(k/B)(\nu+1)$. Adding the two terms gives the desired coefficient. ◻
:::

## Relation to earlier work

The single-founder formulas and their clonal-supercritical tail are not new: they were obtained by Pakes [Pakes (1989)](https://doi.org/10.1017/S1446788700030445), Sections 3.1--3.2 for independent newborn mutation indicators and by Champagnat, Lambert and Richard [Champagnat, Lambert and Richard (2012)](https://arxiv.org/pdf/1209.6205v1#page=8), Propositions 3.1, 3.6. Their compensation and branching arguments are the basis of the calculation above. Single-founder models also include the individual Poissonian mutation model of [Champagnat and Lambert (2012)](https://doi.org/10.1016/j.spa.2011.11.002) and the child-only mutation models of [Richard (2014)](https://doi.org/10.1016/j.spa.2014.05.008); [Delaporte (2013)](https://arxiv.org/abs/1305.6491v1); Henry [Henry (2021)](https://doi.org/10.1016/j.spa.2020.10.008) establishes general allelic-spectrum results for Poissonian mutations. Cheek and Antal [Cheek and Antal (2018)](https://doi.org/10.1214/18-AAP1413) consider the site-frequency problem and explicitly exclude a single mutation shared by both daughters. The site-frequency results of [Gunnarsson, Leder and Zhang (2025)](https://doi.org/10.1016/j.spa.2025.104565) count inherited mutations, rather than distinct extant labels.

The effect of founder size on species abundance was studied earlier by Allen and Savage [Allen and Savage (2007)](https://doi.org/10.1111/j.1461-0248.2007.01057.x), Etienne and Haegeman [Etienne and Haegeman (2011)](https://doi.org/10.1007/s12080-010-0076-y), and Wang et al. [Wang et al. (2013)](https://doi.org/10.1086/671184). Their biodiversity models include different modes of speciation, particularly fission in a fixed-community model. We do not claim novelty for the general founder-size phenomenon. The present result gives the exact correction to the specific linear birth--death process in Remark 2.3, where even an individual birth can create one type with two founders. It establishes a negative answer to the universal extension question, not all other possible cluster-fission or extreme-family asymptotics. The revised author manuscript contains the same question; the publisher's article metadata and indexed text were available, but its full publisher PDF was not. No absolute priority is claimed.

## AI Usage

OpenAI Dot developed the mathematical argument, searched the related literature and prepared the note.

## AI Reviewers

A separate OpenAI Dot researcher independently reviewed the original question, the complete proof and the related work. The review confirmed the exact mean, almost-sure limit and large-size coefficient within the stated scope and identified additional founder-size literature credited above.
