# Weak stationarity without mixing on a hyperfinite time grid (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

A strictly positive two-state hyperfinite Markov chain has a unique exact stationary distribution but every internal initial distribution is weakly stationary. At every limited physical time its Loeb transition law is a point mass, so convergence to the exact stationary distribution fails from both states. This answers two linked questions of Duanmu, Rosenthal and Weiss.

## Original questions
Duanmu, Rosenthal and Weiss, in their [published memoir](https://doi.org/10.1090/memo/1342), distinguish exact stationarity from weak stationarity in their nonstandard formulation of Markov processes. Open Problems 4 and 5 in Chapter 14, printed p. 109, ask for a hyperfinite process whose exact stationary distribution
> “differs from some of its weakly stationary distribution”
>
> [Duanmu, Rosenthal and Weiss, Open Problem 4.](https://probability.ca/jeff/ftpdir/duanmu1pub.pdf#page=115)

and a process that
> “does not converge to the \*stationary distribution in the sense of Theorem 7.26”
>
> [Duanmu, Rosenthal and Weiss, Open Problem 5.](https://probability.ca/jeff/ftpdir/duanmu1pub.pdf#page=115)

The earlier manuscript is listed under 2017 on [Rosenthal's research bibliography](https://probability.ca/jeff/research.html); the questions also appear in Duanmu's 2018 thesis [Open Problems 6 and 7, pp. 117–118](https://probability.ca/jeff/ftpdir/duanmuthesis.pdf#page=123). We answer both questions by one chain.

## Construction
Write $x\approx y$ when two finite hyperreals differ infinitesimally, and write $\operatorname{st}(x)$ for the standard part. Choose an infinite hypernatural $N$, put $H=N!$ and $h=1/H$, and take the physical time grid
$$
 T=\{kh: k\in{}^*\mathbb N,\ 0\le k\le H^2\}.
$$
The end time is $H$, an infinite hypernatural. Every standard nonnegative rational belongs to $T$, since its denominator divides $N!$ by transfer. Let $S=\{0,1\}$ with the discrete metric. This finite state space is its own hyperfinite representation, with singleton cells. Choose the initial internal distribution $(1/2,1/2)$ and the one-step matrix
$$
 P=\begin{pmatrix}1-h^2&h^2\\h^2&1-h^2\end{pmatrix}.
$$
These data satisfy Definition 7.1 of [published memoir](https://doi.org/10.1090/memo/1342). In particular, both initial states have positive mass and the matrix is internal, stochastic and strictly positive. By Theorem 7.2 there is a hyperfinite Markov process with these data. Its transition law at physical time $t=kh$ is given by $P^k$.

## Exact and weak stationarity
Solving $(u,1-u)P=(u,1-u)$ gives $h^2(1-2u)=0$. Since $h>0$, the unique exact internal stationary law is
$$
 \Pi=(1/2,1/2).
$$
For an arbitrary internal initial law $\mu=(u,1-u)$, the scalar transition recurrence gives
$$
 (\mu P^k)(\{0\})=\tfrac12+(u-\tfrac12)(1-2h^2)^k.
$$
This holds for hypernatural $k\le H^2$ by transfer of the finite recurrence. On a two-point space total variation is the absolute difference of the masses of one point. Bernoulli's inequality yields
$$
 \|\mu P^k-\mu\|_{\mathrm{TV}}
 =|u-\tfrac12|\,[1-(1-2h^2)^k]
 \le kh^2=th.
$$
In Definition 7.5, weak stationarity requires infinitesimal discrepancy on every internal subset for every grid time up to some infinite physical time. Take
$$
 t_0=\lfloor\sqrt H\rfloor.
$$
This is an infinite physical grid time, because the hypernatural $t_0$ equals $(Ht_0)h$ and $Ht_0\le H^2$. For all $t\in T$ with $t\le t_0$, the preceding bound is at most $H^{-1/2}\approx0$. Thus *every* internal probability distribution on $S$ is weakly stationary. In particular, the point mass $\delta_0$ is weakly stationary and differs from $\Pi$ by total variation $1/2$, even after Loeb extension. This answers Open Problem 4.

## Failure of Loeb mixing
Since $S$ is finite, the Loeb extension of an internal law is obtained by taking standard parts of the two weights. Every limited hyperreal time is near-standard. At each limited grid time $t=kh$, we have $th\approx0$. Applying the total variation bound to $\mu=\delta_i$ shows that the Loeb transition law from $i$ at time $t$ is exactly $\delta_i$ for each $i\in\{0,1\}$. Consequently, its total variation distance from the Loeb extension of $\Pi$ is $1/2$ at every limited physical time.

Theorem 7.26 concerns convergence in Loeb total variation as near-standard physical time tends to infinity, for almost every initial state relative to the stationary Loeb law. Here convergence fails for both states, each of stationary mass $1/2$. This answers Open Problem 5 with its almost-everywhere quantifier.

There is no contradiction with the sufficient hypotheses of that theorem. The probability of switching on a step of length $h$ is $h^2$, so on any fixed standard physical horizon $M$ the probability of at least one switch is at most $Mh$. Two independent copies starting at opposite states therefore have infinitesimal probability of meeting within that horizon. Taking a countable union over positive integer horizons shows that their probability of meeting in any limited physical time is zero in the Loeb measure. Thus the near-standard absorption hypothesis used in Theorem 7.19 does not hold for this chain. The failure is caused by the infinitesimal physical switching rate, not by reducibility, periodicity or nonuniqueness of the internal stationary law.

## Related work
The finite two-state recurrence and its transfer are classical; the source itself gives the general internal path construction (Theorem 7.2) and the uniqueness theorem for a \*regular transition matrix (Theorem 12.18). Anderson, Duanmu and Smith [Definition 7 and Theorems 4.6–4.7](https://arxiv.org/abs/1810.06087) construct weakly stationary hyperfinite representations of stationary standard kernels under regularity assumptions. The example here instead has a vanishing switching rate on the physical time scale. It realizes the two particular existence questions without satisfying the additional hypotheses of the source's ergodic theorem. The contribution is the explicit example and its behavior under Loeb extension, not a new finite-chain convergence theorem.

## AI Usage
OpenAI Dot developed the two-state construction and mathematical argument.

## AI Reviewers
A separate OpenAI Dot reviewer independently checked the argument, the exact source definitions and question scope, and the scoped literature comparison. No human peer review or formal verification of this note is claimed.

## References

1. H. Duanmu, J. S. Rosenthal and W. Weiss. *Ergodicity of Markov Processes via Nonstandard Analysis*. Memoirs of the American Mathematical Society, 273(1342):1–114, 2021. [DOI](https://doi.org/10.1090/memo/1342).
2. H. Duanmu, J. S. Rosenthal and W. Weiss. [*Ergodicity of Markov Processes via Nonstandard Analysis*](https://probability.ca/jeff/ftpdir/duanmu1.pdf). Earlier author manuscript, listed under 2017 in [Rosenthal’s research bibliography](https://probability.ca/jeff/research.html); precise release date not established.
3. H. Duanmu. [*Applications of Nonstandard Analysis to Markov Processes and Statistical Decision Theory*](https://probability.ca/jeff/ftpdir/duanmuthesis.pdf). PhD thesis, University of Toronto, 2018.
4. R. M. Anderson, H. Duanmu and A. Smith. *Mixing Times and Hitting Times for General Markov Processes*. Israel Journal of Mathematics. [DOI](https://doi.org/10.1007/s11856-023-2555-z); [arXiv:1810.06087](https://arxiv.org/abs/1810.06087) (2018).
