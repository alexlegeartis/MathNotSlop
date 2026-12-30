# Finite MAP descriptions of MMPP/M/1 departures (1998)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026

## Abstract

The stationary departure process of an infinite-buffer MMPP/M/1 queue with an irreducible finite-state modulator has a finite-dimensional Markovian arrival process representation if and only if its input is Poisson (with the empty process understood as the zero-rate boundary case). In the non-Poisson case, a commutator of the two departure observation matrices isolates a signed row at the empty-queue boundary. The row generates observable matrices of arbitrarily large rank. This rules out every finite representation, not just representations with a specified number of phases, and resolves the question reopened by Bean, Green and Taylor in 1998.


## The original question

A Markov-modulated Poisson process (MMPP) is a Cox process whose intensity is governed by a finite-state continuous-time Markov chain. A Markovian arrival process (MAP), in contrast, is a counting process of marked transitions of a finite-state Markov chain; marks can also occur without a change of state. An MMPP is a special case of a MAP.

Olivier and Walrand [1, 2, Theorem 2 of the 1992 report] claimed that the stationary output of an MMPP/M/1 queue admits no finite MAP description unless the input is Poisson. Bean, Green and Taylor [3] identified an algebraic error in that argument, explaining that this

> leaves open the above question of whether the departure process of an MMPP/M/1 can be an MAP.

— Bean, Green and Taylor, [The output process of an MMPP/M/1 queue](https://doi.org/10.1239/jap/1032438394), 1998, p. 998, abstract.

Green's thesis [4, Chapter 3] develops the correction. Bean and Green [5, p. 32] repeat the unresolved question explicitly. We settle the MMPP/M/1 question within the original stationary, stable, irreducibly modulated model. We do not settle the broader MAP/PH/1 conjecture.

## The departure law and finite rank

Let $J$ be the generator of a finite irreducible modulating chain with $d$ phases. Put $\Lambda=\operatorname{diag}(\lambda_1,\ldots,\lambda_d)$, where the arrival rates $\lambda_i\ge0$ are finite. The queue has infinite capacity and a single independent exponential server of rate $\mu>0$. Assume that the joint chain with state $(q,i)$, where $q\ge0$ is the queue length and $i$ is the phase, has a stationary probability row $\pi=(\pi_0,\pi_1,\ldots)$, partitioned into phase blocks of size $d$.

**Theorem.** If the modulation rates are not all equal, the stationary departure process admits no finite-dimensional MAP representation. In fact its mixed observation word moments have infinite realization rank. If the modulation rates are all equal and the common rate is positive, the departure process is Poisson; for common rate zero it is the empty counting process.


Write $D$ for the normalized departure matrix, whose only nonzero blocks are $D_{q,q-1}=I_d$ for $q\ge1$. The actual departure transition-rate matrix is $Q_1=\mu D$. The no-departure matrix $Q_0$ has blocks
$$
\begin{aligned}
(Q_0)_{0,0}&=J-\Lambda,\\
 (Q_0)_{q,q}&=J-\Lambda-\mu I_d\quad(q\ge1),\\
 (Q_0)_{q,q+1}&=\Lambda\quad(q\ge0),
\end{aligned}
$$
and all other blocks zero. The full queue generator is $Q=Q_0+\mu D$. These are the standard observation matrices [4, Eq. (3.2.1)]. Their row sums of absolute values are uniformly bounded, so the matrices act continuously on row $\ell^1$ and column $\ell^\infty$.

The matrix $e^{Q_0t}$ is the transition kernel for evolution without departures, with a departure treated as killing. This follows, for example, by uniformization at a constant rate larger than every total exit rate. Let $\mathbf 1$ denote the column of ones of the appropriate dimension. For $s\ge0$ and positive $t_0,\ldots,t_s$ the joint density of exactly $s$ consecutive departures, with final gap $t_s$ censored at the end of the observation interval, is
$$
F_s(t_0,\ldots,t_s)
   =\pi e^{Q_0t_0}Q_1e^{Q_0t_1}\cdots Q_1e^{Q_0t_s}\mathbf 1.\tag{1}
$$
For $s=0$ this is a void probability. The product follows by evolving over each no-event interval, multiplying by the observed transition-rate matrix at each departure, and summing the final hidden state. The all-gap observation criterion is classical; see [4, Eq. (4.1.1)].

Suppose the same counting process has a finite MAP representation with matrices $\widetilde Q_0,\widetilde Q_1$ of size $h$ and initial probability row $\widetilde\pi$. Equality of the counting-process finite-dimensional distributions implies equality of the path laws, since these are simple, locally finite counting processes with right-continuous paths, determined by their values at rational times. Consequently the corresponding functions in (1) are equal. More explicitly, on a fixed time horizon the joint densities of the ordered event times with exactly $s$ events agree almost everywhere. They are continuous, so agree everywhere on the open simplex of positive gaps with that horizon as their sum. Varying the horizon covers the whole positive orthant. The boundedness of the matrices implies analyticity in the gap variables. Taking mixed partial derivatives at zero and dividing by $\mu$ for every departure factor yields
$$
\pi W(Q_0,D)\mathbf1
  =\widetilde\pi W(\widetilde Q_0,\widetilde Q_1/\mu)\mathbf1\tag{2}
$$
for every word $W$ in the two letters. Indeed, each word consists of successive powers of $Q_0$ separated by single $D$'s; the powers may be zero. The empty word is included.

It follows by linearity that, for every two finite families of noncommutative polynomials $P_i,R_j$, the matrix
$$
H_{ij}=\pi P_i(Q_0,D)R_j(Q_0,D)\mathbf1\tag{3}
$$
has rank at most $h$. On the finite representation side it factors into a matrix with $h$ columns and a matrix with $h$ rows. This finite realization principle needs no positivity or irreducibility of the representing matrices. We now construct matrices in (3) of arbitrarily large rank.

## A boundary row

From now on assume the rates are not all equal. At least one rate is positive. The joint queue chain is irreducible, since phase moves can occur at every level, a positive-rate arrival can increase the level, and service can decrease it. Hence every stationary coordinate is strictly positive.

For any row $v=(v_0,v_1,\ldots)\in\ell^1$,

$$
 (vD)_l=v_{l+1},
$$

and

$$
 (vQ_0)_0=v_0(J-\Lambda),\qquad
 (vQ_0)_l=v_l(J-\Lambda-\mu I_d)+v_{l-1}\Lambda
 \quad(l\ge1).
$$

Consequently the commutator is entirely supported at level zero:
$$
v(Q_0D-DQ_0)=\delta_0(v_0\Lambda-\mu v_1),\tag{4}
$$
where $\delta_l u$ denotes the row with phase block $u$ at level $l$ and zero blocks elsewhere. For positive $l$ the two products have identical $l$-th blocks; at $l=0$ their difference is $v_0\Lambda-\mu v_1$. Applying (4) to $v=\pi D^n$ gives
$$
\pi D^n(Q_0D-DQ_0)=\delta_0u_n,\qquad
 u_n=\pi_n\Lambda-\mu\pi_{n+1}.\tag{5}
$$
The stationary flow out of the set of levels $0,\ldots,n$ equals the flow into it. These flows are precisely arrivals at level $n$ and services at level $n+1$. Thus
$$
\pi_n\Lambda\mathbf1=\mu\pi_{n+1}\mathbf1,\qquad
 u_n\mathbf1=0.\tag{6}
$$
Equivalently, stationarity can be tested against the bounded column $\mathbf1_{\{q\le n\}}$.

Let $\mathcal A$ be the distinct intensity values and set

$$
 G_a=\{i:\lambda_i=a\},\qquad
 S_n(a)=\sum_{i\in G_a}\pi_{n,i}.
$$

We claim that for some $n$, at least one group has nonzero mass under the signed row $u_n$. Otherwise for every $a\in\mathcal A$ and every $n$,
$$
S_{n+1}(a)=(a/\mu)S_n(a),\tag{7}
$$
which makes $S_n(a)=(a/\mu)^nS_0(a)$. If $a=0$, this contradicts positivity at $n=1$.

If all rates are positive, fix distinct values $a,b$. We show that the ratios $S_n(a)/S_n(b)$ are bounded above and below by positive constants uniform in $n$. Let

$$
 c_0=\max_i\{-J_{ii}+\lambda_i+\mu\}.
$$

For $J_{ij}>0$, stationarity at state $(n,j)$ balances total exit flow with nonnegative incoming flows, one of which is $\pi_{n,i}J_{ij}$. As the exit rate is at most $c_0$,

$$
 \pi_{n,j}\ge (J_{ij}/c_0)\pi_{n,i}.
$$

Chaining along a positive-rate phase path from $i$ to $j$ gives $\pi_{n,j}\ge c_{ij}\pi_{n,i}$ with $c_{ij}>0$ independent of $n$. Finitely many phases give a common lower constant $c>0$ for all ordered pairs, proving the claimed group comparability. But (7) would give

$$
 \frac{S_n(a)}{S_n(b)}
   =(a/b)^n\frac{S_0(a)}{S_0(b)},
$$

which tends to zero or infinity. This is impossible.

Fix a row $u=u_n$ and write $C(a)=\sum_{i\in G_a}u_i$, not all zero. Since $\sum_a C(a)=0$ by (6), some positive rate has nonzero group mass. Set $a_*=\max\{a>0:C(a)\ne0\}$. Then, for $k\ge1$,
$$
u\Lambda^k\mathbf1=\sum_{a\in\mathcal A}C(a)a^k,\qquad
 a_*^{-k}u\Lambda^k\mathbf1\longrightarrow C(a_*)\ne0.\tag{8}
$$
In particular $u\Lambda^k\mathbf1\ne0$ for every sufficiently large integer $k$.

## Triangular matrices of unbounded rank

Set $V_k=(\delta_0u)Q_0^k$. Equation (5) expresses $V_k$ as $\pi P_k(Q_0,D)$, with $P_k=D^n(Q_0D-DQ_0)Q_0^k$. The matrix $Q_0$ has no downward block and at each multiplication can raise the level by at most one. Hence $V_k$ is supported on levels $0,\ldots,k$ and its block at level $k$ is exactly $u\Lambda^k$, since reaching $k$ requires taking the up block at every step. On the other hand, $D^\ell\mathbf1=\mathbf1_{\{q\ge\ell\}}$, and therefore
$$
V_kD^\ell\mathbf1=0\quad(\ell>k),\qquad
 V_kD^k\mathbf1=u\Lambda^k\mathbf1.\tag{9}
$$
Choose any $N\ge1$ and increasing integers $k_1,\ldots,k_N$ so large that all corresponding values in (8) are nonzero. The matrix

$$
 H=\bigl(\pi P_{k_i}(Q_0,D)D^{k_j}\mathbf1\bigr)_{i,j=1}^N
$$

is lower triangular with nonzero diagonal, by (9). It has rank $N$. Equation (3) would require $N\le h$ for every $N$, a contradiction. This proves the nonconstant-rate assertion in the theorem.

It remains to identify the Poisson case. If the rates are all equal to a positive constant $\lambda$, the input is ordinary Poisson of that rate, and Burke's theorem [6] gives Poisson departures in equilibrium. If all rates vanish, the stationary queue is empty. Conversely, for nonconstant rates, the stationary phase law assigns positive mass to each phase, and the events of staying in any fixed phase throughout an interval of positive length have positive probability. The integrated conditional arrival intensity on that interval therefore has positive variance. The unconditional arrival count has variance equal to its mean plus this positive variance, so it is not Poisson.

## Related work and scope

The earlier claimed conclusion is Olivier and Walrand's [1, 2]. In their Eq. (18) a modulating generator was dropped from powers of a noncommuting sum. Green [4, Eq. (3.2.7), p. 20] shows that the corresponding expression for the cube includes an additional term. Proposition 3.1 of the thesis gives finite candidate matrices satisfying a restricted necessary identity, and p. 26 demonstrates that these matrices need not reproduce the full output law. This does not exclude other finite representations. Bean and Green [5] subsequently characterize when a MAP is itself Poisson. Chakravarthy's review [7] explicitly records the unresolved departure question.

There is an earlier two-phase result due to Tian [8, §5.8, pp. 74–78]. His thesis describes the output as not generally an MMPP with two phases (or a MAP), but the calculation there compares the marginal interdeparture Laplace transform, typically a rational function with cubic denominator in Eq. (5.58), with a two-phase MMPP. This obstructs a two-phase representation, not an arbitrary finite MAP with more phases. Tian's subsequently published article [9] states the restricted two-phase conclusion in its abstract. We credit this result and the earlier broader claim; the proof above instead treats the entire joint law and arbitrary finite dimensions.

Yonekura et al. [10, §5.1, Eq. (15)], Bean, Green and Taylor [11], and Zhang, Heindl and Smirni [12] use finite output approximations in queueing networks. Hautphenne et al. [13, p. 2] list the ability to describe queue departures as MAP among the open questions. These approximations and marginal descriptions are consistent with the exact nonexistence proved here.

Finite linear realization and the rank formulation for rational arrival processes are established tools. Asmussen and Bladt [14, Theorem 1.1] give a two-matrix description even for the broader class of rational arrival processes; Buchholz and Telek [15, §4, Theorem 5] use observability and controllability ranks to characterize minimal finite descriptions and in §6 treat finite approximations of queue outputs. The new ingredient here is the queue-boundary commutator and the stationary within-level comparison that makes its arbitrarily high-level components observable. Neither the general realization framework nor Burke's theorem is claimed as new. No conclusion is asserted about arbitrary non-Poisson MAP input or nonexponential service.

## AI Usage
OpenAI Dot developed the commutator and mixed-observation rank argument and prepared the mathematical proof.

## AI Reviewers
A separate OpenAI Dot agent independently reviewed the exact mathematical proof, the source statement and scope, and the related literature.

## References

1. C. Olivier and J. Walrand, *On the existence of finite dimensional filters for Markov modulated traffic*, UCB/ERL memorandum M92/48, 15 May 1992. [Berkeley report](https://digicoll.lib.berkeley.edu/record/134677/files/ERL-92-48.pdf).
2. C. Olivier and J. Walrand, On the existence of finite-dimensional filters for Markov-modulated traffic, *J. Appl. Probab.* **31** (1994), 515–525. [doi:10.2307/3215042](https://doi.org/10.2307/3215042).
3. N. Bean, D. Green and P. Taylor, The output process of an MMPP/M/1 queue, *J. Appl. Probab.* **35** (1998), 998–1002. [doi:10.1239/jap/1032438394](https://doi.org/10.1239/jap/1032438394).
4. D. A. Green, *Departure processes from MAP/PH/1 queues*, PhD thesis, University of Adelaide, 1999. [Full thesis](https://digital.library.adelaide.edu.au/server/api/core/bitstreams/133dbd13-d030-4564-8a13-cf6123b3497a/content).
5. N. G. Bean and D. A. Green, When is a MAP Poisson?, *Math. Comput. Modelling* **31** (2000), 31–46. [doi:10.1016/S0895-7177(00)00070-4](https://doi.org/10.1016/S0895-7177(00)00070-4).
6. P. J. Burke, The output of a queuing system, *Oper. Res.* **4** (1956), 699–704. [doi:10.1287/opre.4.6.699](https://doi.org/10.1287/opre.4.6.699).
7. S. R. Chakravarthy, The batch Markovian arrival process: A review and future work, in A. Krishnamoorthy, N. Raju and V. Ramaswami (eds.), *Advances in Probability Theory and Stochastic Processes*, Notable Publications, 2001, 21–49. [Institutional record](https://digitalcommons.kettering.edu/industrialmanuf_eng_facultypubs/18/); [author text](https://www.researchgate.net/publication/313148312_The_batch_Markovian_arrival_process_A_review_and_future_work).
8. W. Tian, *Analytical Models and Efficient Dimensioning Algorithms for Communication Systems in Randomly Changing Traffic Environments*, PhD thesis, North Carolina State University, 2008. [Thesis, §5.8](https://repository.lib.ncsu.edu/server/api/core/bitstreams/3a9629ea-9566-46bb-b3be-ace4edda77da/content#page=85); [full-text copy](https://www.academia.edu/166119533/Analytical_Models_and_Efficient_Dimensioning_Algorithms_for_Communication_Systems_in_Randomly_Changing_Traffic_Environments).
9. W. Tian, Analysis and efficient provisioning of access networks with correlated and bursty arrivals, *Int. J. Commun. Syst.* **27** (2014), 551–570. [doi:10.1002/dac.2706](https://doi.org/10.1002/dac.2706).
10. M. Yonekura, K. Nakagawa, K. Onda and S. Saito, Approximation analysis for the average sojourn time in a network with bursty input traffic, *IEICE Trans. Commun. (Japanese Edition)* **J85-B** (2002), 1021–1030. [Article](https://cn.ics.saitama-u.ac.jp/en/management/paper/post_print_media/644.pdf).
11. N. G. Bean, D. A. Green and P. G. Taylor, Approximations to the output process of MAP/PH/1 queues, in A. S. Alfa and S. R. Chakravarthy (eds.), *Advances in Matrix-Analytic Methods for Stochastic Models*, Notable Publications, 1998, 151–170. [Expanded treatment in Green's thesis](https://digital.library.adelaide.edu.au/server/api/core/bitstreams/133dbd13-d030-4564-8a13-cf6123b3497a/content#page=86).
12. Q. Zhang, A. Heindl and E. Smirni, Characterizing the BMAP/MAP/1 departure process via the ETAQA truncation, *Stochastic Models* **21** (2005), 821–846. [doi:10.1081/STM-200056221](https://doi.org/10.1081/STM-200056221); [Author manuscript](https://www.cs.wm.edu/~exsmir/docs/mam5.pdf).
13. S. Hautphenne, Y. Kerner, Y. Nazarathy and P. Taylor, *The Second Order Terms of the Variance Curves for Some Queueing Output Processes*, 2013, [arXiv:1311.0069v1](https://arxiv.org/abs/1311.0069v1).
14. S. Asmussen and M. Bladt, Point processes with finite-dimensional conditional probabilities, *Stochastic Process. Appl.* **82** (1999), 127–142. [doi:10.1016/S0304-4149(99)00006-X](https://doi.org/10.1016/S0304-4149(99)00006-X).
15. P. Buchholz and M. Telek, On minimal representations of Rational Arrival Processes, *Ann. Oper. Res.* **202** (2013), 35–58. [doi:10.1007/s10479-011-1001-5](https://doi.org/10.1007/s10479-011-1001-5); [2011 author manuscript](https://www.researchgate.net/publication/227072004_On_minimal_representations_of_Rational_Arrival_Processes).
