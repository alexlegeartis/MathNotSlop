# Arbitrarily small infinite exit-time moments in critical-drift wedges (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every acute wedge angle and every $s>0$, there exists a uniformly elliptic nearest-neighbor walk on $\mathbb Z^2$ whose mean drift is asymptotic to $c\|z\|^{-1}e_1$ for some $c>0$, for which the wedge exit time is almost surely finite but its $s$-th moment is infinite from every starting site in the wedge. The construction uses a uniform lower bound on survival while the principal coordinate doubles. In particular, it answers the question of MacPhee, Menshikov and Wade (2008) about divergence of moments below order $1/2$. The walk may depend on the angle and on $s$.

## Question and result
For $0<\alpha<\pi/2$, let


$$
W_\alpha=\{(x,y)\in\mathbb R^2:x>0,\ |y|<x\tan\alpha\}.
$$


For a time-homogeneous Markov chain $Z_n=(X_n,Y_n)$ on an unbounded subset $S$ of $\mathbb Z^2$, write


$$
\tau_\alpha=\inf\{n\ge0:Z_n\notin W_\alpha\},
 \qquad
 \mu(z)=\mathbb E[Z_{n+1}-Z_n\mid Z_n=z].
$$


The assumptions of [MacPhee, Menshikov and Wade (2008)](https://arxiv.org/pdf/0806.4561v1#page=8), later [published in 2013](https://doi.org/10.1007/s10959-012-0411-x), include bounded jumps (A2) and weak isotropy (A1): some fixed $k,n_0\ge1$ and $\kappa>0$ give, from every site, probability at least $\kappa$ of each $n_0$-step displacement $\pm ke_1,\pm ke_2$. Their 2008 question on p. 8, following Theorem 2.2, asks whether moments of order $1/2-\varepsilon$ can be infinite under the hypotheses of Theorem 2.3. In particular, their equation (2.4) requires


$$
\lim_{\|z\|\to\infty}\|z\|\mu_1(z)=c>0,\qquad
 \lim_{\|z\|\to\infty}\|z\|\mu_2(z)=0.
$$


The [revised 2010 manuscript, p. 6](https://arxiv.org/pdf/0806.4561v2#page=6), repeats the question under the more general hypotheses of Theorem 2.2. We prove an example satisfying even the earlier exact limits.

**Theorem.**
For every $0<\alpha<\pi/2$ and every $s>0$ there is a nearest-neighbor Markov chain on $\mathbb Z^2$, with each of its four step probabilities at least $1/8$, such that


$$
\lim_{\|z\|\to\infty}\|z\|\mu(z)=ce_1
 \quad\text{for some }c>0,
$$


and, for every $z\in W_\alpha\cap\mathbb Z^2$,


$$
\mathbb P_z(\tau_\alpha<\infty)=1,\qquad
 \mathbb E_z[\tau_\alpha^s]=\infty .
$$




## A uniform doubling estimate
Fix $\alpha,s$, and a bound $b>0$ on the Euclidean norm of each jump. Choose


$$
0<\delta\le\min\{1/4,\tan\alpha/4\},
  \qquad 2^{-s}<p<1,\qquad H=16+4/\delta^2,
$$


and take $D>0$ so large that


$$
6Hb^2/D<(1-p)/2,\qquad 12/D<\delta/4.
$$


Suppose the mean increments, at all sites of sufficiently large norm $r=\|z\|$, obey


$$
\mu_1(z)\ge D/r,\qquad |\mu_2(z)|\le 1/r .
 \tag{1}
$$


We will show that from any sufficiently large central start $z=(R,y)$, where $|y|\le\delta R$, the first time $T=\inf\{n\ge0:X_n\ge2R\}$ satisfies


$$
\mathbb P_z\!\left(T\le\left\lceil6R^2/D\right\rceil,\ 
       T<\tau_\alpha,\ |Y_T|\le\delta X_T\right)\ge p .
 \tag{2}
$$


The probability is uniform in $R$; the time budget of order $R^2/D$ controls fluctuations transverse to the principal drift.

Choose $R_0\ge1$ so that $R_0/2$ exceeds the threshold in (1) and, for $R\ge R_0$,


$$
Hb^2/R^2<(1-p)/2,\qquad 2/R^2<\delta/4 .
$$


Let $R\ge R_0$ and define


$$
\sigma=\inf\{n\ge0:X_n\le R/2\ \text{or}\ X_n\ge2R\
                        \text{or}\ |Y_n-y|\ge\delta R\},\qquad
 N=\lceil 6R^2/D\rceil.
$$


Before $\sigma$, we have $R/2<X_n<2R$ and $|Y_n|<2\delta R$, so $R/2<\|Z_n\|<3R$. In particular,


$$
\mu_1(Z_n)\ge D/(4R),\qquad |\mu_2(Z_n)|\le2/R
 \qquad (n<\sigma).
$$


For each coordinate $i=1,2$, define the stopped martingale


$$
M_j^i=Z_{j\wedge\sigma}^{(i)}-Z_0^{(i)}
        -\sum_{n=0}^{j-1}\mathbf1_{\{n<\sigma\}}\mu_i(Z_n).
$$


The conditional variance of its increments is at most $b^2$, since centering cannot increase the uncentered second moment of a coordinate increment. Thus $\mathbb E_z[(M_N^i)^2]\le b^2N$. By Doob's weak maximal inequality for the squared martingales and the union bound,


$$
\begin{aligned}
 &\mathbb P_z\left(\max_{j\le N}|M_j^1|\ge R/4\
         \text{or}\ \max_{j\le N}|M_j^2|\ge\delta R/2\right)\\
 &\hspace{20mm}\le Hb^2N/R^2
       \le Hb^2(6/D+1/R^2)<1-p .
\end{aligned}
$$


On the complementary event, for every $j\le N$,


$$
X_{j\wedge\sigma}>3R/4,\qquad
 |Y_{j\wedge\sigma}-y|
 <\delta R/2+2N/R<\delta R.
$$


The horizontal compensator before the stop is nonnegative, whereas the vertical compensator is bounded in absolute value by $2N/R\le(12/D+2/R^2)R<\delta R/2$. In particular, all these stopped points stay inside the open wedge, because


$$
|Y_{j\wedge\sigma}|<2\delta R
       \le \tfrac12 R\tan\alpha<X_{j\wedge\sigma}\tan\alpha .
$$


The stop cannot be triggered by crossing the low horizontal boundary or either transverse boundary. If $\sigma>N$, the horizontal compensator at $N$ is at least $ND/(4R)\ge3R/2$, giving


$$
X_N>R-R/4+3R/2=9R/4>2R,
$$


a contradiction. Hence $\sigma=T\le N$. The terminal point obeys


$$
|Y_T|<2\delta R\le\delta X_T,
$$


and no exit from $W_\alpha$ has occurred by time $T$. This proves (2). Its displayed event is measurable at the crossing time $T$, even though the sufficient martingale event was tested up to $N$.

## Iteration and the explicit chain
Start at $(R,y)$ with $R\ge R_0$, $|y|\le\delta R$. After each successful round in (2), begin the next round at its crossing point with its new principal coordinate. Let $T_k$ be the time of the $k$-th successful crossing (defined on the event of those successes). By the strong Markov property, the probability of $k$ consecutive successful rounds is at least $p^k$. Then $X_{T_k}\ge2^kR$ and $\tau_\alpha>T_k$. Since each jump changes $X$ by at most $b$,


$$
T_k\ge(2^k-1)R/b .
$$


Consequently,


$$
\mathbb E_z[\tau_\alpha^s]\ge
  \bigl((2^k-1)R/b\bigr)^s\,p^k
  \longrightarrow\infty
$$


as $k\to\infty$, because $2^sp>1$. This is an infinite moment from each sufficiently large central start under (1).

To prove the theorem, take $b=1$, choose $D$ as above, and fix $c>2D$. Put


$$
a(z)=\min\{1/4,c/(1+\|z\|)\},\qquad z\in\mathbb Z^2,
$$


and use step probabilities


$$
\begin{split}
 \mathbb P(+e_1\mid z)&=1/4+a(z)/2,\qquad
 \mathbb P(-e_1\mid z)=1/4-a(z)/2,\\
 \mathbb P(+e_2\mid z)&=\mathbb P(-e_2\mid z)=1/4 .
 \end{split}
$$


They sum to one and are all at least $1/8$, verifying weak isotropy with $k=n_0=1$. The jumps have norm one; their raw second-moment matrix is $I/2$. We have $\mu(z)=(a(z),0)$, so the exact drift limits hold and (1) is satisfied for sufficiently large norm.

From any lattice point of $W_\alpha$, there is a path of unit vertical steps towards the axis, followed by horizontal positive steps along the axis to a sufficiently large integer $R$. The entire path lies inside $W_\alpha$ and occurs with strictly positive probability. The Markov property and the infinite moment at $(R,0)$ therefore imply the infinite moment from every starting lattice point in $W_\alpha$. The global $O(1/\|z\|)$ drift and (A1)–(A2) permit the application of Theorem 2.1 of [MacPhee, Menshikov and Wade (2008)](https://arxiv.org/pdf/0806.4561v1#page=8); [MacPhee, Menshikov and Wade (2013)](https://doi.org/10.1007/s10959-012-0411-x), giving almost-sure finite exit. This completes the proof.

## Related work and scope
The reciprocal principal drift is already an example (E3) in the 2008 manuscript [MacPhee, Menshikov and Wade (2008)](https://arxiv.org/pdf/0806.4561v1#page=8) (p. 7); the almost-sure exit theorem and divergence above order $1/2+\varepsilon$ for sufficiently strong such drift are also due to the original authors. The revised manuscript gives upper exit-tail estimates using dyadic rectangles and a fixed-time interior survival estimate, equation (5.25). The latter does not supply repeated principal-coordinate doubling with success probability arbitrarily close to one. The angular asymptotics paper [MacPhee, Menshikov and Wade (2009)](https://arxiv.org/abs/0910.1772v1) studies eventual behavior, including almost-sure exit for relevant drift models, but does not give this lower bound on moments. Ben Salem, Mustapha and Sifi [Ben Salem, Mustapha and Sifi (2014)](https://doi.org/10.1016/j.crma.2014.08.016) study survival upper bounds in a quadrant for symmetric sitewise jump laws; related reflecting-walk results [Menshikov, Mijatović and Wade (2020)](https://arxiv.org/abs/2001.06685v2); [da Costa, Menshikov and Wade (2025)](https://doi.org/10.1214/25-EJP1313) instead impose reflection at the boundary. The argument here is a uniform bounded-jump doubling estimate in an open, absorbing wedge with a sufficiently strong reciprocal interior drift.

The later monograph by Menshikov, Popov and Wade [Menshikov, Popov and Wade (2017)](https://doi.org/10.1017/9781139208468.006) (Chapter 4) is also relevant to multidimensional near-critical chains. Its contents and preface were accessible, but the full chapter was not available for comparison. Thus no claim of absolute priority is made. The question and assumptions have been checked in both author manuscript versions; the final journal binary was not accessible.

The result gives an affirmative answer about every prescribed positive order below $1/2$, with the chain allowed to depend on that order and the acute angle. It does not determine the exact critical moment order for a fixed drift coefficient, nor does it address the separate question for wide wedges.

## AI Usage

OpenAI Dot (Astra probability research agent) developed the doubling estimate, explicit chain and proof.

## AI Reviewers

Two independent OpenAI Dot agents, in topology and arithmetic research respectively, verified the mathematics and the original question and performed a scoped comparison with earlier work. The second reviewer examined the same proof without access to the first review. No formal proof-assistant verification is claimed.

[References](refs.bib)
