# Selection of quasi-stationary distributions by empirical resurrection (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every finite killed Markov chain, the empirical occupation measure of its ordinary resurrection process converges almost surely. When the states reachable from the sampled initial state are transient, the support of the limiting measure is a polytope computed from the leading Jordan coefficient of the Green matrix. Unless this polytope is a point, the law is equivalent to relative Lebesgue measure on its interior. A contractive system of distributional equations determines the entire law. In particular, repeated Perron values and nontrivial Jordan blocks can lead either to deterministic nontrivial mixtures or to continuously distributed quasi-stationary distributions. This answers Tough's finite-state selection question.

## Original question

Let $S$ be a finite state space and $P$ a substochastic matrix on $S$. The missing row probability is assigned to an absorbing cemetery state. Start the killed chain with distribution $\mu$ on $S$. Upon killing, instead of counting the cemetery visit, draw a new initial state from the empirical distribution of all past noncemetery visits and run an independent killed chain from that state. Repeat. If $Y_0,Y_1,\ldots$ denotes the resulting sequence, its empirical occupation measure is
$$
\widehat\mu_n=\frac1n\sum_{k=0}^{n-1}\delta_{Y_k}.
$$
This is the ordinary resurrection process defined by Tough [1, (1.1)–(1.4)]. It has no additional renewals from $\mu$ after the initial sample. A quasi-stationary distribution (QSD) is a probability row vector $\nu$ such that $\nu P=r\nu$, where $r>0$; its conditional distribution given survival is then $\nu$ at every time.

Tough poses the selection question for reducible killed processes in the 2021 preprint [1, p. 7, before Corollary 3.4] and reiterates it in the published article:

> “it is an open problem to determine which QSDs (if any at all) will be obtained”

[Oliver Tough, p. 6, section “Approximation of the QLDs of reducible killed Markov processes”, ECP 27 (2022), paper 35](https://doi.org/10.1214/22-ECP475); also [arXiv:2112.02941v1, p. 7](https://arxiv.org/pdf/2112.02941v1#page=7).

We answer the full finite-state question for the ordinary process, without assumptions of irreducibility, distinct Perron values or diagonalizability. We do not address general state spaces or the different reinforced path process with extra renewals studied in [1].

## The selection polytope

Condition on the actual initial state $Y_0=i$. Let $S_i$ be the set of all states reachable from $i$ through positive transition probabilities, including $i$. Let $P_i$ be the restriction of $P$ to $S_i$. It is enough to work on this set, since all subsequent excursions remain in it. All vectors below are row vectors, except for the all-ones column $\mathbf1$.

Suppose first that $\rho(P_i)<1$, where $\rho$ denotes spectral radius. Define the Green matrix, its Perron value, and its leading Jordan coefficient by
$$
R=R_i=(I-P_i)^{-1}=\sum_{k\ge0}P_i^k,\qquad
\lambda=\rho(R)=\frac{1}{1-\rho(P_i)},
$$
$$
A=A_i=\lim_{t\to\infty}t^{-d}e^{-\lambda t}e^{tR}
=\frac{(R-\lambda I)^d\Pi}{d!}.
\tag{1}
$$
Here $\Pi$ is the spectral projection for $\lambda$, and $d+1$ is the largest Jordan block size at $\lambda$. The eigenvalues of $R$ are $(1-z)^{-1}$ for eigenvalues $z$ of $P_i$. The bound $|1-z|\ge 1-\rho(P_i)$ proves the formula for $\lambda$, with equality at the real Perron value of $P_i$. The real part of every other eigenvalue of $R$ is strictly less than $\lambda$. Thus the Jordan expansion proves (1); in particular $A\ne0$, $A\ge0$ entrywise, and
$$
RA=AR=\lambda A.
\tag{2}
$$
For each $j\in S_i$ write $a_j=e_jA$, the $j$th row of $A$. Define the compact polytope
$$
K_i=\operatorname{conv}
\left\{\frac{a_j}{a_j\mathbf1}:j\in S_i,\ a_j\ne0\right\}.
\tag{3}
$$
It is nonempty and lies in the probability simplex.

**Theorem 1.** If $\rho(P_i)<1$, then conditional on $Y_0=i$, the empirical measures $\widehat\mu_n$ converge almost surely to a probability vector $L_i$ satisfying $L_iP_i=\rho(P_i)L_i$. Its law has support exactly $K_i$. If $K_i$ is a singleton, $L_i$ is deterministic. Otherwise its law is mutually absolutely continuous with Lebesgue measure on the relative interior of $K_i$, and gives the relative boundary mass zero.

When $0<\rho(P_i)<1$, $L_i$ is a QSD. When $\rho(P_i)=0$, it is only a zero-eigenvalue probability vector, not a QSD: survival for all finite times is impossible. The case $\rho(P_i)=1$ is described below.

For an arbitrary initial distribution $\mu$, the limiting law is the mixture of the conditional laws with weights $\mu(i)$, extending each vector by zero outside $S_i$. In particular the correct support is the union of the supports for the sampled initial states, not the convex hull of all QSDs accessible from the support of $\mu$.

### Two examples

For $0<r<1$, $p,q>0$ and $p+q<1-r$, consider
$$
P=\begin{pmatrix}r&p&q\\0&r&0\\0&0&r\end{pmatrix},\qquad i=1.
$$
The QSDs of Perron value $r$ are all mixtures of $\delta_2$ and $\delta_3$. But
$$
R=\frac{I}{1-r}+
\frac1{(1-r)^2}\begin{pmatrix}0&p&q\\0&0&0\\0&0&0\end{pmatrix}.
$$
The second summand is nonzero and has square zero. Hence $d=1$, $A$ equals the second summand, and the limit is $(p\delta_2+q\delta_3)/(p+q)$ almost surely.

Now replace the first diagonal entry $r$ by $r_1<r$ with $0\le r_1$ and $p+q<1-r_1$. Then $d=0$ and $A$ has rows proportional to $\delta_2$, $\delta_3$ and a positive mixture of those two vectors. Hence $K_i$ is the entire interval of mixtures of $\delta_2$ and $\delta_3$. The law is equivalent to Lebesgue measure on the open interval and has no endpoint atoms. Starting the same chain instead at state $2$ or $3$ gives the respective deterministic Dirac QSD.

## Excursions as a branching population

For each $j\in S_i$ let $V^{(j)}$ be the random visit-count vector of an independent killed excursion started at $j$, including its initial state and excluding the cemetery. Its coordinates are nonnegative integers, $V_j^{(j)}\ge1$, and $\mathbb EV^{(j)}=e_jR$. Its length has an exponentially bounded tail uniformly over $j$, since powers of the finite matrix $P_i$ decay exponentially. In particular the vectors have finite second moments.

Let $C_0$ be the visit-count vector of the first excursion starting at $i$. Condition on $C_0$. This finite vector has at least one individual of type $i$. At the end of each later excursion the count vector $C$ is increased by an independent $V^{(j)}$ where $j$ is chosen with probability $C_j/(C\mathbf1)$. This is precisely the excursion urn of Aldous, Flannery and Palacios [2].

We use the classical branching-process embedding of urns [3, 4]. Start a pure-birth population $Z(t)$ with counts $C_0$. Each individual of type $j$ has an independent rate-one clock and at each ring gives birth to a group of new individuals with count vector $V^{(j)}$, independent of the past. The parent stays. The type of the next ringing clock has the desired size-biased distribution, so the sequence of population vectors at births can be coupled to the above count vectors.

The process is nonexplosive. Let $B$ be the maximum expected offspring-group size and let $\tau_N$ be the first time the population size reaches or exceeds $N$. The compensator of the stopped total population has drift at most $BZ(t)\mathbf1$ before $\tau_N$. Gronwall's inequality gives $\mathbb E[Z(t\wedge\tau_N)\mathbf1]\le C_0\mathbf1 e^{Bt}$, including the overshoot at the stopping time. Therefore $\mathbb P(\tau_N\le t)\le C_0\mathbf1 e^{Bt}/N$. Since every birth increases the population, explosion by a finite time has probability zero.

Every individual stays permanently and its clock rings infinitely often. Since an offspring group always contains a new individual of the parent's type, the count of any type once present tends to infinity. Moreover, every $j\in S_i$ has $\mathbb P(V_j^{(i)}>0)>0$, by reachability. Repeated independent rings from the original individual of type $i$ show that all types in $S_i$ eventually appear almost surely. Thus no full-support initialization is needed.

## Leading Jordan limit

Define the compensated row-vector martingale
$$
N(t)=Z(t)-C_0-\int_0^t Z(s)R\,ds.
$$
The predictable compensator of its trace quadratic variation is bounded by $cZ(s)\mathbf1\,ds$ for a constant $c$, since the offspring groups have uniformly bounded second moments. The first-moment bound just proved ensures integrability on every finite interval. The mean equation gives $\mathbb E Z(t)=C_0e^{tR}$. By the Jordan expansion,
$$
\mathbb E[Z(t)\mathbf1]\le c(1+t)^de^{\lambda t}
\tag{4}
$$
with a constant depending on $C_0$ and $R$. These estimates can first be justified for the stopped counting process; the nonnegative jump integrands and the first-moment bound permit passage to the unstopped process.

In particular, for any real $b>\lambda/2$, the martingale
$$
M_b(t)=\int_0^t e^{-bs}\,dN(s)
$$
is bounded in $L^2$: its second moment is bounded by a constant times $\int_0^\infty(1+s)^de^{-(2b-\lambda)s}\,ds$. It converges both almost surely and in $L^2$. Doob's inequality also bounds $\mathbb E\sup_{s\ge0}\|M_b(s)\|^2$.

We show the joint leading limit
$$
t^{-d}e^{-\lambda t}Z(t)\longrightarrow W
=(C_0+M_\lambda(\infty))A
=\lim_{t\to\infty}e^{-\lambda t}Z(t)A
\tag{5}
$$
almost surely and in $L^2$.

Variation of constants gives
$$
Z(t)=C_0e^{tR}+\int_0^t dN(s)e^{(t-s)R}.
\tag{6}
$$
On the generalized $\lambda$-eigenspace, expand the matrix exponential as
$$
e^{uR}\Pi
=e^{\lambda u}\sum_{h=0}^d\frac{u^h}{h!}(R-\lambda I)^h\Pi.
$$
After division by $e^{\lambda t}t^d$, the term of order $h$ in the stochastic convolution is the product of $t^{h-d}(R-\lambda I)^h\Pi/h!$ (on the right) with the row vector
$$
\int_0^t (1-s/t)^h\,dM_\lambda(s).
$$
For $h=0$ this integral is $M_\lambda(t)$. For $h\ge1$, integration by parts gives
$$
\frac ht\int_0^t (1-s/t)^{h-1}M_\lambda(s)\,ds.
$$
The weights have total mass one and place asymptotically zero mass on every fixed finite interval. These averages therefore converge to $M_\lambda(\infty)$ almost surely and in $L^2$, using the $L^2$ maximal bound. It follows that all terms with $h<d$ vanish and the term $h=d$ converges to $M_\lambda(\infty)A$.

For all other eigenvalues $\zeta$, choose one real $b$ with
$$
\max\bigl(\lambda/2,\max_{\zeta\ne\lambda}\operatorname{Re}\zeta\bigr)
<b<\lambda.
$$
If there are no other eigenvalues, omit this step. On each such generalized eigenspace the terms in the convolution are constant matrix multiples of
$$
e^{bt}\int_0^t k(t-s)\,dM_b(s),\qquad
k(u)=e^{(\zeta-b)u}u^h
$$
for nonnegative integers $h$. Both $|k(0)|$ and $\int_0^\infty|k'(u)|\,du$ are finite. Integration by parts bounds the integral in norm by the sum of those two constants times $\sup_{s\ge0}\|M_b(s)\|$. After division by $e^{\lambda t}t^d$, these terms vanish almost surely and in $L^2$. The deterministic term in (6) converges after scaling to $C_0A$ by (1).

Finally, (2) gives $d(Z(t)A)=\lambda Z(t)A\,dt+dN(t)A$, hence
$$
e^{-\lambda t}Z(t)A=C_0A+M_\lambda(t)A.
\tag{7}
$$
This proves (5). In particular $W$ has mean $C_0A$ and lies in the closed convex cone
$$
C=\operatorname{cone}\{a_j:j\in S_i\},
\tag{8}
$$
since the left side of (7) is in that cone at every time. The proof of (5) applies to any deterministic finite initial population on $S_i$ with the same $R,\lambda,d,A$. Write $W^{(j)}$ for the limit from a single individual of type $j$. It is supported in $C$ and has mean $a_j$ and finite second moment.

### Nonvanishing and convergence in ordinary time

If $a_j=0$, nonnegativity and the mean give $W^{(j)}=0$ almost surely. If $a_j\ne0$, let $q_j=\mathbb P(W^{(j)}=0)<1$. By (7) and the branching property at time $t$,
$$
W=e^{-\lambda t}
\sum_{v\text{ present at }t} W_v^{(\operatorname{type}(v))},
\tag{9}
$$
where conditional on the past the summands are independent single-individual limits. In the process started at a single $j$, the event that the sum is zero implies that all the $Z_j(t)$ copies of $W^{(j)}$ are zero, since there can be no cancellation. Hence $q_j\le\mathbb E q_j^{Z_j(t)}\to0$. Thus $W^{(j)}\ne0$ almost surely.

Some type with nonzero $a_j$ appears in finite time almost surely in the process started from $C_0$. Identity (9) holds also at this appearance time: it is a stopping time at a birth (or time zero), and the independent exponential clocks and marks give the strong branching property there. Consequently $W\ne0$ almost surely. Normalizing (5) now gives
$$
\frac{Z(t)}{Z(t)\mathbf1}\longrightarrow
L_i=\frac{W}{W\mathbf1}.
\tag{10}
$$
At the successive birth times this is the convergence of the normalized accumulated counts at completed excursions.

Let $\ell_n$ denote the length of the $n$th excursion. Its uniform exponential tail, even conditional on the past, implies $\ell_n/n\to0$ almost surely by Borel–Cantelli. The total number of visits after $n$ completed excursions is at least $n$, so adding a partial next excursion changes the empirical measure in total variation by at most $\ell_{n+1}/n\to0$. This proves convergence along all ordinary visit times, not only completed excursions. Since every row of $A$ is a left eigenvector of $R$ at $\lambda$, (2), (8) and (10) imply $L_iP_i=(1-1/\lambda)L_i$. This is the asserted QSD when $\rho(P_i)>0$. If $\rho(P_i)=0$ the matrix is nilpotent, and this limit is a zero-eigenvalue vector with no QSD interpretation.

## The law on the selection polytope

The normalized base of the cone $C$ in (8) is $K_i=\{w\in C:w\mathbf1=1\}$. Write its distinct extreme vertices as $p_1,\ldots,p_k$. Choose a representative type $j_h$ for each vertex, so $a_{j_h}/(a_{j_h}\mathbf1)=p_h$. We first identify the possible limits of a population initiated by a representative type.

By (2),
$$
\lambda a_{j_h}=\sum_{j\in S_i}R_{j_hj}a_j.
\tag{11}
$$
After normalization by row sums the right side is a convex combination equal to the extreme point $p_h$. Thus, whenever $R_{j_hj}>0$ and $a_j\ne0$, the row $a_j$ belongs to the ray through $p_h$. A zero row cannot reach a nonzero row, by the same identity and nonnegativity. Because the positive entries of $R$ describe reachability, all descendants of $j_h$ with nonzero rows therefore contribute along the ray through $p_h$. This proves that $W^{(j_h)}=T_hp_h$ for some random scalar $T_h>0$ almost surely.

The law of $T_h$ has a density positive at every $x>0$. Indeed, at the initial individual's first ring, at time $E$ with exponential distribution of rate one, the parent and its offspring have independent future limits by branching. Equation (9) gives
$$
T_h\overset{\mathrm d}=e^{-\lambda E}D_h,
\tag{12}
$$
where $D_h$ is a sum of independent scalar limits given the offspring counts, and is independent of $E$. Each offspring group contains a new individual of the original type, so the sum contains at least two independent copies of $T_h$ (including the parent's). Were the essential supremum of $T_h$ finite, say $m>0$, both copies could exceed $3m/4$ simultaneously with positive probability. Independently the exponential multiplier could exceed $2/3$, a contradiction. Thus $T_h$ and $D_h$ are unbounded in essential supremum.

The multiplier in (12) has density $\lambda^{-1}u^{1/\lambda-1}$ for $0<u<1$. Conditioning on $D_h$ shows that
$$
f_h(x)=\frac{x^{1/\lambda-1}}{\lambda}
\,\mathbb E\!\left[D_h^{-1/\lambda}\mathbf1_{\{D_h>x\}}\right],
\qquad x>0,
\tag{13}
$$
is a density of $T_h$. It is finite and positive for each $x>0$ because $D_h^{-1/\lambda}\le x^{-1/\lambda}$ on that event and $\mathbb P(D_h>x)>0$.

Now let $\sigma$ be the first time that every representative type is present in the population started from $C_0$. We proved above that $\sigma<\infty$ almost surely. Choose one individual of each representative type. Conditional on the history at $\sigma$ and the future limit contributions of all unchosen individuals, (9) shows that the normalized limit has the law of the normalization of
$$
b+\sum_{h=1}^k T_hp_h,\qquad b\in C,
\tag{14}
$$
where the scalar variables for the chosen individuals are independent and have the positive densities (13). The common multiplier $e^{-\lambda\sigma}$ cancels on normalization. The identities of these individuals can, for example, be chosen by their order of birth; the choices depend only on the past.

Let $V=\operatorname{span}C$, $r=\dim V$ and let $C^\circ$ denote the relative interior of $C$. The linear map $\mathbb R^k\to V$ taking $(t_h)$ to $\sum_h t_hp_h$ is surjective and maps the open positive orthant onto $C^\circ$. Indeed, a positive combination of all the extreme generators lies in the relative interior because every nonzero supporting functional has positive value on at least one generator. Conversely, from an interior point one can subtract a sufficiently small positive multiple of $\sum_h p_h$ and remain in $C$.

It follows that the law of $\sum_h T_hp_h$ is equivalent to Lebesgue measure on $C^\circ$. To see this directly, split the domain into the kernel of the linear map and a linear complement and apply Fubini in these coordinates. For every point of the image of the open orthant, its fiber intersects that orthant in a nonempty relatively open subset of the fiber. Its relative volume is positive, with zero-dimensional volume interpreted as counting measure. The strictly positive product density of $(T_h)$ thus induces a positive density almost everywhere on $C^\circ$, and vanishes outside it.

Conditional on $b$ in (14), the law of the translated vector is therefore equivalent to Lebesgue measure on $b+C^\circ\subset C^\circ$. The normalization $w\mapsto w/(w\mathbf1)$ sends $C^\circ$ onto $K_i^\circ$, the relative interior of $K_i$. Use the coordinates $(s,p)\mapsto sp$ with $s>0$ and $p\in K_i^\circ$. The volume element on $V$ is a positive constant times $s^{r-1}\,ds\,dp$, where $dp$ denotes relative Lebesgue measure on the hyperplane in $V$ defined by $p\mathbf1=1$. For every $p\in K_i^\circ$, one has $sp\in b+C^\circ$ for all sufficiently large $s$, since $p-b/s\in C^\circ$ for large $s$. Tonelli's theorem therefore implies that a set of directions has positive conditional probability precisely when it has positive relative Lebesgue measure in $K_i^\circ$. No direction on the relative boundary occurs. Mixing over $C_0$, the history and $b$ preserves this equivalence. If $K_i$ is a singleton, all normalization maps in the argument simply take that value. This proves Theorem 1.

## A unique distributional prescription

The selection polytope determines exactly which QSDs can be approached, but the law within it need not be uniform. The full law is determined by the following finite system. For every $j\in S_i$, by branching at the first ring,
$$
W^{(j)}\overset{\mathrm d}=
e^{-\lambda E}
\left(W_0^{(j)}+\sum_{l\in S_i}
\sum_{h=1}^{V_l^{(j)}}W_h^{(l)}\right).
\tag{15}
$$
Here $E$ is exponential of rate one and independent of $V^{(j)}$; conditional on $E,V^{(j)}$, the limit variables on the right are independent copies of the corresponding single-individual limits. Together with the prescribed means $\mathbb EW^{(j)}=a_j$, the system has a unique solution with finite second moments.

To prove uniqueness, use the standard quadratic Wasserstein contraction method for urn limit equations [4, 5]. For two families of probability laws with these means and finite second moments, let $\delta_j$ be the squared Wasserstein distance between the corresponding laws. Couple copies optimally and independently. The differences are centered, so the squared norm of the sum has expectation equal to the sum of the squared norms. The distances between the respective right-hand sides of (15) are thus bounded componentwise by $H\delta$, where
$$
H=\frac{I+R}{1+2\lambda},\qquad
\rho(H)=\frac{1+\lambda}{1+2\lambda}<1.
$$
Choose $q$ with $\rho(H)<q<1$ and $w=(I-H/q)^{-1}\mathbf1$. Then $w>0$ and $Hw=q(w-\mathbf1)\le qw$. The map in (15) contracts the complete metric
$$
\max_j \frac{W_2(F_j,G_j)}{\sqrt{w_j}}
$$
on the families $(F_j)$ of laws with prescribed means and finite second moments by a factor at most $\sqrt q$. It preserves those means by $(I+R)A=(1+\lambda)A$ and preserves finite second moments by the offspring moment bound. Iteration from point masses at $a_j$ therefore converges to the unique solution.

Given the first excursion counts $C_0$, the law of $L_i$ is the law of the normalization of $\sum_j\sum_{h=1}^{C_{0,j}}W_h^{(j)}$ with independent copies. Averaging over $C_0$ completes the distributional description.

## The case of nonkilling classes

For completeness, suppose $\rho(P_i)=1$. This case falls outside the almost-sure killing assumption, but the ordinary process is still defined. Let $D$ be the union of the closed stochastic communicating classes reachable from $i$. This set is nonempty: a finite irreducible substochastic diagonal block with Perron value one is stochastic and has no exits. The restriction of $P_i$ to $S_i\setminus D$ has spectral radius less than one. In particular finite excursions cannot hit $D$, and the probability that a finite excursion exceeds length $n$ is uniformly at most $ce^{-cn}$ (with possibly different constants in the two positions).

From $i$ the probability of an infinite excursion is some $p_0>0$. At each restart after $n$ finite excursions, the original state $i$ still has at least one occurrence in the past, so the conditional probability of an infinite next excursion is at least $p_0/H_n$, where $H_n$ is the total occupation count. On the event that every excursion is finite, the uniform exponential tail and Borel–Cantelli imply that all sufficiently late lengths are $O(\log n)$, hence $H_n=O(n\log n)$ almost surely. The sum of the conditional probabilities then diverges. Conditional Borel–Cantelli, applying the events of an infinite excursion only until the first such event, shows that some excursion is infinite almost surely.

The infinite excursion ultimately enters one of the classes in $D$. Its own empirical measure converges by the finite-state ergodic theorem to that class's stationary probability vector; the earlier finite visits are negligible. Each reachable closed stochastic class can already be reached in the first excursion with positive probability, so each such stationary law occurs with positive probability. There are no other limits in this case.

## Related Work

The visit-count urn with mean matrix $(I-P)^{-1}$ and convergence for the irreducible killed chain are classical results of Aldous, Flannery and Palacios [2, §3]. The continuous-time embedding [3] and polynomial-exponential growth of reducible branching systems [4, 6, 7] are also established methods. Janson's recent triangular-urn theorem [7, Remarks 1.12 and 2.3] addresses triangular replacement matrices rather than arbitrary irreducible diagonal blocks. The self-contained leading-term analysis above allows repeated Perron values and defective eigenvalues without extra assumptions on initial counts. It is the selection polytope and the relative Lebesgue law that are the focus of our result.

For the weighted reinforcement process, Benaïm, Berah and Germain [8, Hypotheses 2–3 and Theorems 7, 8, 10] prove convergence and selection under assumptions of distinct maximal-class Perron values and full initial support. Their weak-reinforcement result selects the largest Perron QSD in its setting; the strong-reinforcement regime can select other QSDs. We do not claim new results in those cases or extend their general weighted theorem. This also distinguishes the earlier weighted two-class question of Benaïm, Cloez and Panloup [9, Remark 3.6] from the ordinary scheme considered here. The equal-Perron examples above illustrate why the unweighted process with an actual sampled initial state calls for a different description.

Zhang [10, Assumption 2.3(b) and Theorem 2.3, p. 7] requires a strictly positive right eigenvector at the leading eigenvalue and obtains convergence and, under additional hypotheses, absence of atoms of the class weights. His conjecture following Theorem 2.3 asks for densities supported on $(0,1)$ for those weights and a weaker moment assumption. This is a close antecedent. Our theorem gives the joint relative Lebesgue equivalence and exact support in the specific occupation-urn problem, including the defective case excluded by the positive-eigenvector hypothesis. It does not settle Zhang's general urn conjecture or his weaker moment condition. Other reducible urn results, such as the balanced one-child model of Abraham, Dhersin and Ycart [11], treat different replacement laws. Janson, Mailler and Villemonais [12] study fluctuations for balanced measure-valued urns; these excursion urns need not be balanced.

Smoothing equations and their contraction uniqueness at fixed mean and finite variance are classical; compare Janson [4, proof of Theorem 3.9(iii)] and Mailler [5, (3.4), Remark 3.5, p. 388]. Mailler also establishes density and full support of real or complex large-eigenvalue projections of balanced irreducible urns [5, Theorem 2.10]. No novelty is claimed for the general fixed-point method. Here the extreme-ray property (11), the scalar positive density (13), and the translated-cone argument (14) determine the law of normalized occupations, with its precise polytope rather than just a Perron eigenspace.

## AI Usage

OpenAI Dot developed the spectral and branching argument, the exact support and density proof, and the distributional characterization, and checked related literature.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the original question, the spectral and branching arguments, the support and distributional conclusions, and relevant prior work.

## References

1. Tough, O. *Stochastic approximation of the paths of killed Markov processes conditioned on survival*. Electronic Communications in Probability 27 (2022), 1–13. [doi:10.1214/22-ECP475](https://doi.org/10.1214/22-ECP475). [arXiv:2112.02941v1](https://arxiv.org/abs/2112.02941v1).
2. Aldous, D., Flannery, B., and Palacios, J. L. *Two applications of urn processes: the fringe analysis of search trees and the simulation of quasi-stationary distributions of Markov chains*. Probability in the Engineering and Informational Sciences 2 (1988), 293–307. [doi:10.1017/S026996480000084X](https://doi.org/10.1017/S026996480000084X).
3. Athreya, K. B., and Karlin, S. *Embedding of urn schemes into continuous time Markov branching processes and related limit theorems*. The Annals of Mathematical Statistics 39 (1968), 1801–1817. [doi:10.1214/aoms/1177698013](https://doi.org/10.1214/aoms/1177698013).
4. Janson, S. *Functional limit theorems for multitype branching processes and generalized Pólya urns*. Stochastic Processes and their Applications 110 (2004), 177–245. [doi:10.1016/j.spa.2003.12.002](https://doi.org/10.1016/j.spa.2003.12.002).
5. Mailler, C. *Balanced multicolour Pólya urns via smoothing systems analysis*. ALEA, Latin American Journal of Probability and Mathematical Statistics 15 (2018), 375–408. [doi:10.30757/ALEA.v15-16](https://doi.org/10.30757/ALEA.v15-16).
6. Kesten, H., and Stigum, B. P. *Limit theorems for decomposable multi-dimensional Galton-Watson processes*. Journal of Mathematical Analysis and Applications 17 (1967), 309–338. [doi:10.1016/0022-247X(67)90155-2](https://doi.org/10.1016/0022-247X(67)90155-2).
7. Janson, S. *Almost sure and moment convergence for triangular Pólya urns*. 2024. [arXiv:2402.01299v2](https://arxiv.org/abs/2402.01299v2).
8. Benaïm, M., Berah, T., and Germain, P. *Selection principles for quasi-stationary distributions and reinforcement processes*. 2026. [arXiv:2606.25857v3](https://arxiv.org/abs/2606.25857v3).
9. Benaïm, M., Cloez, B., and Panloup, F. *Stochastic approximation of quasi-stationary distributions on compact spaces and applications*. The Annals of Applied Probability 28 (2018), 2370–2416. [doi:10.1214/17-AAP1360](https://doi.org/10.1214/17-AAP1360). [arXiv:1606.06477](https://arxiv.org/abs/1606.06477).
10. Zhang, L.-X. *Convergence of randomized urn models with irreducible and reducible replacement policy*. 2022. [arXiv:2204.04810v1](https://arxiv.org/abs/2204.04810v1).
11. Abraham, R., Dhersin, J.-S., and Ycart, B. *Strong convergence for urn models with reducible replacement policy*. Journal of Applied Probability 44 (2007), 652–660. [doi:10.1239/jap/1189717535](https://doi.org/10.1239/jap/1189717535).
12. Janson, S., Mailler, C., and Villemonais, D. *Fluctuations of balanced urns with infinitely many colours*. Electronic Journal of Probability 28 (2023), 1–72. [doi:10.1214/23-EJP951](https://doi.org/10.1214/23-EJP951).
