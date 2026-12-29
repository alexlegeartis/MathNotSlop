# Complete convergence of branching-process generation ratios under a finite mean (1993)

Athreya and Vidyashankar conjectured in 1993 that the generation ratios of a supercritical Galton–Watson process converge completely to the offspring mean under a finite first moment alone. We prove this conjecture by bounding the expected number of visits to each multiplicative population interval, uniformly over the initial population. Combined with a summable envelope for independent reproduction rows, this gives a finite expected number of deviations. In fact, the number of within-generation maximal deviations has a uniformly bounded positive exponential moment. The result also holds in the presence of possible extinction, with deviations counted only in generations having positive population.

## The question

Let $(Z_n)_{n\ge0}$ be a Galton–Watson process with offspring distribution $(p_j)_{j\ge0}$ and mean $m>1$. In Remark 2 of ([Athreya–Vidyashankar (1993)](https://doi.org/10.1007/978-1-4615-7909-0_2)), Athreya and Vidyashankar ask whether, under only $1<m<\infty$, their complete-convergence assertion
$$
\sum_{n\ge0}\mathbb P\bigl(Z_{n+1}/Z_n-m\in A\bigr)<\infty
$$
holds for every Borel set $A\subseteq\mathbb R\setminus(-\varepsilon,\varepsilon)$, where $\varepsilon>0$. Their setting has $p_0=0$ and a single initial ancestor. See the [author manuscript, pp. 8–9 (PDF pp. 5–6)](https://static1.squarespace.com/static/5a11ce5b6f4ca3591b471bf2/t/5f53ee866993cf0a0fa5c5f0/1599336071035/Large%2Bdeviation%2Bresults%2Bfor%2Bbranching%2Bprocesses_AV.pdf#page=6). The final conjectural sentence omits the summation sign, but the preceding displayed series specifies complete convergence. We prove that assertion, including when the offspring variance is infinite.

## The result

Let $X$ be a nonnegative integer-valued random variable with $1<m=\mathbb E X<\infty$. Let $X_{n,i}$, $n\ge0,i\ge1$, be independent copies of $X$, and define
$$
Z_0=z,\qquad Z_{n+1}=\sum_{i=1}^{Z_n}X_{n,i}
$$
for a deterministic integer $z\ge0$, with the empty sum equal to zero. Write $\mathbb P_z,\mathbb E_z$ for the corresponding probability and expectation. For $\varepsilon>0$, let
$$
B_{n,\varepsilon}=\left\{Z_n>0,\ 
\max_{1\le h\le Z_n}\left|\sum_{i=1}^h(X_{n,i}-m)\right|>
\varepsilon Z_n\right\},
\qquad
N_\varepsilon=\sum_{n\ge0}\mathbf 1_{B_{n,\varepsilon}}.
$$
At $Z_n=0$ the event is defined to be empty.

**Theorem.**
For every $\varepsilon>0$, there is $\theta>0$, depending only on $\varepsilon$ and the offspring law, such that
$$
\sup_{z\ge0}\mathbb E_z e^{\theta N_\varepsilon}<\infty.
$$
In particular,
$$
\sup_{z\ge0}\sum_{n\ge0}
\mathbb P_z\!\left(Z_n>0,\ \left|Z_{n+1}/Z_n-m\right|>\varepsilon\right)<\infty,
$$
where the ratio is evaluated only on $Z_n>0$.


Taking $p_0=0$ and $z=1$ answers the original question: for a set $A$ separated from zero by $\varepsilon$, use the last inequality with threshold $\varepsilon/2$. The extinction extension counts only generations with positive population. For $z\ge1$, it also implies complete convergence conditional on $Z_n>0$, since $\mathbb P_z(Z_n>0)\ge1-q^z>0$, where $q<1$ is the extinction probability from one ancestor.

## Visits to population intervals

Choose $1<r<\min(m,2)$. By monotone convergence there is a positive integer $L$ with $\mathbb E\min(X,L)>r$. Set $U=\min(X,L)$. The derivative at zero of $\mathbb E e^{-s(U-r)}$ is negative, so there are $s,c>0$ with $\mathbb E e^{-s(U-r)}=e^{-c}$. For every integer $k\ge1$, the exponential Markov inequality gives
$$
\mathbb P_k(Z_1<rk)\le
\mathbb P\!\left(\sum_{i=1}^k U_i<rk\right)\le e^{-ck}.
$$
Conditioning on the first failure of $Z_{n+1}\ge rZ_n$, we obtain
$$
\mathbb P_k\{\exists n\ge0: Z_{n+1}<r Z_n\}
\le\sum_{n\ge0}e^{-cr^n k}
\le \frac{e^{-ck}}{1-e^{-ck(r-1)}}.
$$
Indeed, before a first failure at time $n$ the current population is at least $r^nk$. The final bound uses $r^n\ge1+n(r-1)$ and tends to zero as $k\to\infty$. Choose $K$ so that it is at most $1/2$ for every $k\ge K$.

There is a uniform $\delta>0$ such that, from every positive integer population $k$, the probability of maintaining $Z_{n+1}\ge r Z_n$ at all subsequent times is at least $\delta$. For $k\ge K$ this was just proved. For the finitely many $k<K$, choose $a\ge2$ with $\mathbb P(X=a)>0$ and an integer $t_k$ with $ka^{t_k}\ge K$. The event that every individual has exactly $a$ offspring during these first $t_k$ generations has positive probability; all these generations grow by factor $a>r$. Conditional on this event, the subsequent probability of perpetual $r$-growth is at least $1/2$. The minimum of the resulting finitely many positive bounds and $1/2$ gives $\delta$.

For each $j\ge0$, define
$$
I_j=\{k\in\mathbb N:r^j\le k<r^{j+1}\},\qquad
V_j=\sum_{n\ge0}\mathbf 1_{\{Z_n\in I_j\}},
$$
where $\mathbb N=\{1,2,\ldots\}$. Conditional on a visit to $I_j$, perpetual $r$-growth leaves the interval at the next generation and never returns. Its probability is at least $\delta$. Applying the strong Markov property at successive visit times therefore yields
$$
\sup_{z\ge0}\mathbb P_z(V_j\ge l)\le(1-\delta)^{l-1}
\quad(l\ge1),\qquad
\sup_{z\ge0}\mathbb E_z V_j\le\delta^{-1}.
$$
Empty intervals cause no difficulty. This expected occupation bound will permit summation of the unconditional deviation probabilities.

## A summable bound for reproduction rows

Put $Y=X-m$, $V=|Y|$, and let $Y_i$ be independent copies of $Y$. Define
$$
g_\varepsilon(k)
=\mathbb P\!\left(\max_{1\le h\le k}\left|\sum_{i=1}^hY_i\right|>
\varepsilon k\right),\qquad k\ge1.
$$
We show that $\sum_{j\ge0}\sup_{k\in I_j}g_\varepsilon(k)<\infty$. The supremum over an empty interval is zero.

For every $j$ put $Y^{(j)}=Y\mathbf1_{\{V\le r^j\}}$ and $\mu_j=\mathbb E Y^{(j)}$. Since $\mathbb E Y=0$ and $\mathbb E|Y|<\infty$, choose $J$ such that $|\mu_j|\le\varepsilon/2$ for all $j\ge J$. If none of the first $k$ samples exceeds $r^j$ in absolute value, the original and truncated partial sums coincide. The centering correction at any $h\le k$ has absolute value at most $\varepsilon k/2$. The union bound and Kolmogorov's maximal inequality for the independent centered truncated variables give, for $k\in I_j$, $j\ge J$,
$$
\begin{aligned}
g_\varepsilon(k)
&\le k\mathbb P(V>r^j)+
\frac{4\,\operatorname{Var}(Y^{(j)})}{\varepsilon^2 k}\\
&\le r^{j+1}\mathbb P(V>r^j)+
\frac{4}{\varepsilon^2}r^{-j}\mathbb E[V^2\mathbf1_{\{V\le r^j\}}].
\end{aligned}
$$
For $v\ge0$, ordinary geometric summation gives
$$
\sum_{j\ge0}r^{j+1}\mathbf1_{\{v>r^j\}}
\le\frac{r^2}{r-1}v,\qquad
\sum_{j\ge0}r^{-j}v^2\mathbf1_{\{v\le r^j\}}
\le\frac r{r-1}v.
$$
For the first inequality sum up to the largest exponent with $r^j<v$; for the second begin at the smallest with $r^j\ge v$, using $v^2\le v$ if $v\le1$. Tonelli's theorem and $\mathbb E V<\infty$ now prove the claimed summability. This is the classical geometric-row truncation mechanism of ([Asmussen–Kurtz (1980)](https://pure.au.dk/portal/en/publications/necessary-and-sufficient-conditions-for-complete-convergence-in-t/)), with a bound uniform over each interval.

## Complete convergence and the exponential moment

Let $\mathcal F_n$ be generated by the initial population and all offspring rows with indices $0,\ldots,n-1$. The population $Z_n$ is $\mathcal F_n$-measurable, the next reproduction row is independent of $\mathcal F_n$, and $B_{n,\varepsilon}$ is $\mathcal F_{n+1}$-measurable. Thus its conditional probability given $\mathcal F_n$ is $g_\varepsilon(Z_n)$ on $Z_n>0$ and zero otherwise. By the preceding two sections,
$$
\begin{aligned}
\mathbb E_z N_\varepsilon
&=\sum_{n\ge0}\mathbb E_z[\mathbf1_{\{Z_n>0\}}g_\varepsilon(Z_n)]\\
&\le\sum_{j\ge0}\left(\sup_{k\in I_j}g_\varepsilon(k)\right)\mathbb E_z V_j\\
&\le\delta^{-1}\sum_{j\ge0}\sup_{k\in I_j}g_\varepsilon(k)=:M_\varepsilon<\infty.
\end{aligned}
$$
Here the first conditional expectation is understood as zero at $Z_n=0$. The bound is uniform in $z$, and proves complete convergence.

We finish with the exponential moment. Choose an integer $b>2M_\varepsilon$. For $l\ge1$, let $T_l$ be the first $t\ge1$ with $\sum_{n<t}\mathbf1_{B_{n,\varepsilon}}\ge lb$, or infinity if none exists. These are stopping times for $(\mathcal F_t)$; when $T_l<\infty$ exactly $lb$ deviations have been observed. All future offspring rows are fresh conditionally on $\mathcal F_{T_l}$. The expected number of further deviations is therefore at most $M_\varepsilon$, by the uniform bound started from $Z_{T_l}$. By Markov's inequality, the conditional probability of observing at least another $b$ deviations is at most $M_\varepsilon/b<1/2$. The same estimate applies to the first block from time zero. Induction gives
$$
\sup_z\mathbb P_z(N_\varepsilon\ge lb)\le2^{-l}\qquad(l\ge0).
$$
Choose $\theta>0$ with $e^{\theta b}<2$. Summing over blocks $[lb,(l+1)b)$,
$$
\sup_z\mathbb E_z e^{\theta N_\varepsilon}
\le e^{\theta b}\sum_{l\ge0}(e^{\theta b}/2)^l<\infty.
$$
An extinction transition is handled automatically: if $Z_{T_l}=0$ there are no subsequent deviations. The proof does not assert exponential decay in the generation index.

## Relation to earlier work

Asmussen and Kurtz ([Asmussen–Kurtz (1980)](https://pure.au.dk/portal/en/publications/necessary-and-sufficient-conditions-for-complete-convergence-in-t/)) establish the classical complete-convergence mechanism for deterministic geometrically growing sample sizes, and Nerman ([Nerman (1981)](https://doi.org/10.1007/BF00534830), Propositions 4.1 and 4.3) treats related deterministic lengths and conditional summability in branching processes. Conditional summability almost surely does not by itself imply its expectation is finite. The uniform expected occupation bound in Section 3 supplies precisely this missing step.

Athreya's 1994 single-type paper ([Athreya (1994)](https://doi.org/10.1214/aoap/1177004971)) gives large-deviation rates. Rouault ([Rouault (2000)](https://www.math.bas.bg/pliska/Pliska-13/Pliska-13-2000-015-038.pdf), Theorem 4.1) reproduces the relevant estimate under a higher moment assumption, and Ney and Vidyashankar ([Ney–Vidyashankar (2003)](https://doi.org/10.1214/aoap/1050689589), p. 476) explicitly describe the 1994 reduction to a finite higher moment and discuss weakening this to the first moment. Although we were unable to inspect the full 1994 article, the directly quoted rate theorem does not settle the finite-mean complete-convergence question. The subsequent manuscript of Kuelbs and Vidyashankar ([Kuelbs–Vidyashankar (2008)](https://mason.gmu.edu/~avidyash/Submitted_Memoirs-05-10-2008_changes.pdf), Theorem 2 and Lemma 5) proves unconditional complete convergence of multigeneration reproduction-row maxima under finite moments of order greater than one or additional logarithmic moments. Its fixed single-row case is included in our theorem without these extra assumptions, using the expected occupation argument rather than a new iid truncation inequality. Related asymptotics in ([He (2016)](https://doi.org/10.1017/apr.2016.22)) require additional tail or moment conditions. The available literature therefore supports the scoped distinction above; no absolute priority claim is made. We address only Remark 2 of ([Athreya–Vidyashankar (1993)](https://doi.org/10.1007/978-1-4615-7909-0_2)), not the separate rate and multitype questions.

## AI Usage
OpenAI Dot developed the proof.

## AI Reviewers
A separate OpenAI Dot researcher independently assessed the mathematical proof, exact source question, and scoped priority. No human peer review or proof-assistant verification is claimed.

