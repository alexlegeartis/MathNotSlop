# Independence of limits in interacting reinforced urns (2003)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question

Paraphrase of [Paganoni and Secchi (2003), Example 2, p. 8](https://www.mate.polimi.it/biblioteca/add/qmox/mox23.pdf#page=8): Are the limiting proportions of the two urns independent, both for constant reinforcement and for a general common bounded reinforcement law? The accepted 2004 manuscript repeats the question in Example 3.2, p. 9. The source establishes convergence, uncorrelatedness, time selection and marginal limits.

# Model and result {#model-and-result .unnumbered}

Each of two urns, called I and II, has black and white masses that are initially strictly positive real numbers. At each integer step draw a color from each urn, independently conditional on the past, with probabilities proportional to its current color masses. Independently of these draws and of the past, sample a nonnegative random reinforcement mark $M$ with a fixed distribution $\mu$ supported on $[0,K]$ for some finite $K$.

Urn I receives mass $M$ of the color it drew. Urn II receives mass $M$ of its own drawn color if urn I drew black, and is unchanged otherwise. This is the model of Example 2 in ([Paganoni and Secchi (2003)](https://www.mate.polimi.it/biblioteca/add/qmox/mox23.pdf)). In particular the marks used for the two updates are *the same* whenever both updates occur. The black fractions in the two urns are bounded martingales and have almost-sure limits $Z$ and $Y$, respectively. Their product is also a bounded martingale, so $\mathbb E[ZY]=\mathbb E[Z]\mathbb E[Y]$, as already proved in the source.

## Theorem

The limits $Z$ and $Y$ are independent for every choice of strictly positive initial black and white masses in both urns if and only if

$$
\operatorname{supp}\mu\subseteq\{0,a\}\quad\text{for some }a\ge0.
$$

In particular a constant positive reinforcement gives independent limits, while every bounded reinforcement law with two distinct positive support points gives dependent limits for some positive initial compositions.

For the necessity it will suffice to assume independence for a rather small family of initial compositions. We choose the initial total mass in urn II to equal the initial black mass in urn I, split urn II equally between its two colors, and vary the white mass in urn I. This choice makes the effect of the common reinforcement marks on the variance of the second fraction particularly simple.

## A single positive reinforcement size {#a-single-positive-reinforcement-size .unnumbered}

If $\mu=\delta_0$, the limits are deterministic. Otherwise suppose that the only possible positive reinforcement is $a>0$, occurring with probability $p>0$. When urn I has initial black and white masses $B,W>0$, the conditional probability of a positive black update at step $n+1$ is at least $pB/(B+W+na)$. Hence such updates occur infinitely often almost surely: the conditional probability of avoiding all of them over a given future interval is bounded by the product of one minus these deterministic bounds, and that product tends to zero as the interval grows.

Construct the process with independent sequences of uniform random variables for the two urns and an independent mark sequence. Given the entire history of urn I, including its marks, the independent draws used by urn II at the infinitely many positive black updates make it an ordinary Pólya urn with deterministic reinforcement $a$. All other steps leave urn II unchanged. Its limiting fraction therefore has the same conditional law for every such history. As $Z$ is a function of that history, $Z$ and $Y$ are independent.

## Embedding a color mass in continuous time {#embedding-a-color-mass-in-continuous-time .unnumbered}

Let $m=\mathbb E M>0$ and $\nu=\mathbb E M^2$. For $x>0$ define a continuous-time mass process $X_x(t)$ starting at $x$. At each event it waits an exponential time of rate equal to its current mass $z$, then jumps from $z$ to $z+M$ with a fresh mark of distribution $\mu$. Zero marks are allowed and count as events without changing the mass. Equivalently, if $(E_j)$ are independent unit-mean exponential variables independent of the marks $(M_j)$, the successive holding times are

$$
\frac{E_{j+1}}{x+\sum_{i=1}^{j}M_i},\qquad j\ge0.
$$

Their sum is infinite almost surely: it dominates $\sum_{j\ge0} E_{j+1}/(x+jK)$, whose expectation series diverges and whose centered series converges almost surely by summable variances. Thus the process does not explode.

Superposing two independent processes started at $x$ and $y$ gives a process distributed as $X_{x+y}$. Indeed the minimum of the two exponential clocks has rate equal to the sum of the masses, the winning clock is chosen proportionally to its mass, and the mark is fresh and independent. This works for arbitrary positive real masses. It is the usual continuous-time urn embedding of Athreya and Karlin ([Athreya and Karlin (1968)](https://doi.org/10.1214/aoms/1177698013); [Pemantle (2007)](https://doi.org/10.1214/07-PS094)).

The generator on the functions $z$ and $z^2$ is respectively $mz$ and $2mz^2+\nu z$. Consequently

$$
\begin{aligned}
 \mathbb E X_x(t)&=xe^{mt},\qquad (1)\\
 \mathbb E[(e^{-mt}X_x(t))^2]
 &=x^2+\frac{\nu}{m}x(1-e^{-mt}).\qquad (2)
\end{aligned}
$$

To justify these identities without any additional moment assumption, stop at the $n$-th event. The stopped generator integral equations give uniform bounds on the first and second moments on compact time intervals by Gronwall's inequality. The stopped masses and the nonnegative generator integrands increase to their unstopped counterparts as $n\to\infty$. Monotone convergence gives the two integral equations without stopping, and solving them yields (1)--(2).

By the Markov property and (1), $e^{-mt}X_x(t)$ is a martingale. Equation (2) bounds its second moment uniformly in time. It converges almost surely and in $L^2$ to a nonnegative variable $A_x$ with $\mathbb E A_x=x$. The superposition property gives

$$
A_{x+y}\ \stackrel{\mathrm{law}}{=}\ A_x+\widetilde A_y,
$$

where the two terms on the right are independent and $\widetilde A_y$ has the law of $A_y$.

We also need $A_x>0$ almost surely. Set $p_x=\mathbb P(A_x=0)$. Superposition implies $p_{x+y}=p_xp_y$, so $p_x$ is nonincreasing. If $p_1=0$ then, for any $x>0$, choose an integer $n$ with $nx\ge1$ to see that $p_x^n=p_{nx}\le p_1=0$. Otherwise all $p_x>0$ and $-\log p_x$ is additive and nondecreasing. Hence $p_x=e^{-cx}$ for some finite $c>0$ (strict positivity of $c$ follows from $\mathbb E A_1=1$). The first-event decomposition is

$$
A_x=e^{-m\tau}A'_{x+M},
$$

where $\tau$ has exponential rate $x$, independent of the mark $M$, and the conditional future limit $A'_{x+M}$ is independent of $\tau$ given $M$. It implies $p_x=\mathbb E p_{x+M}=p_x\mathbb E e^{-cM}$. This is impossible when $m>0$ and $c>0$. We conclude that $p_x=0$ for every $x>0$.

For $\lambda\ge0$ define $F_x(\lambda)=\mathbb E e^{-\lambda A_x}$. Superposition makes $F_x(\lambda)$ multiplicative in $x$ and $1-F_x(\lambda)\le\lambda x$ gives continuity at $x=0$. Thus

$$
F_x(\lambda)=F_1(\lambda)^x.\qquad (3)
$$

Since $A_1>0$ almost surely, $F_1$ is continuous, strictly decreasing from one to zero, with range $(0,1)$ for $\lambda\in(0,\infty)$.

## Extracting the limiting black mass {#extracting-the-limiting-black-mass .unnumbered}

For initial black and white masses $B,W>0$ of urn I, construct independent processes $X_B$ and $X_W$. At their interleaved event times the winning color and its fresh mark give the update of urn I. Independently generate the color draw for urn II at each black event, using the same mark for the reinforcement. The exponential-race property proves that this interleaved process has exactly the required discrete-time law, and unused white-event draws of urn II may be omitted. This also realizes the selected black times and their iid marks, already established in Lemma 3.1 of ([Paganoni and Secchi (2003)](https://www.mate.polimi.it/biblioteca/add/qmox/mox23.pdf)).

The first limit is

$$
Z=\frac{A_B}{A_B+A_W}.
$$

Choose urn II initially with black and white masses $B/2,B/2$ and denote its limit by $Y_B$. Its updates are determined by the black-event marks and independent color draws; it is independent of the white mass trajectory under this construction.

Suppose that independence holds for every positive initial composition. Fix $B$ and take $W=N$, a positive integer. By superposition we may couple the white limit as the sum $A_N^{\mathrm{white}}$ of $N$ independent variables with the law of $A_1$, independent of the fixed pair $(A_B,Y_B)$. The strong law, using $\mathbb E A_1=1$, gives $A_N^{\mathrm{white}}/N\to1$ almost surely. In this coupling

$$
\frac{N A_B}{A_B+A_N^{\mathrm{white}}}\longrightarrow A_B
$$

jointly with $Y_B$. The left-hand variable is independent of $Y_B$ for each $N$ by the supposition. Independence is preserved by joint weak convergence, as follows by testing bounded continuous product functions. We have proved

$$
A_B\text{ and }Y_B\text{ are independent for every }B>0.
 \qquad (4)
$$

No convergence of the expectations of the rescaled fractions is needed.

## The second urn and the common sequence of marks {#the-second-urn-and-the-common-sequence-of-marks .unnumbered}

Let $M_j$, $j\ge1$, be the black-event marks of urn I. Their law is iid with distribution $\mu$. Set

$$
S_0=B,\quad S_j=B+\sum_{i=1}^{j}M_i,\qquad
 k(b,u)=1-\left(\frac{u}{b+u}\right)^2
       =\frac{b(b+2u)}{(b+u)^2}
$$

for $b>0$, $u\ge0$, and define

$$
V_B=\prod_{j=1}^\infty k(S_{j-1},M_j),
 \qquad h(B)=\mathbb E V_B.
$$

The product is positive almost surely: by the strong law $S_j/j\to m$, the marks are bounded by $K$, and therefore $\sum_j(M_j/S_j)^2<\infty$. Every individual factor is positive. For almost every mark sequence the convergence of the product is uniform on compact subsets of $B\in(0,\infty)$, since for $B\ge b>0$ the squared ratios are bounded by $K^2/(b+\sum_{i\le j}M_i)^2$, a summable sequence. Dominated convergence gives continuity and strict positivity of $h$. The same majorant with $b=1$ shows that the sum of squared ratios tends to zero as $B\to\infty$, whence

$$
h(B)\longrightarrow1\qquad(B\to\infty).\qquad (5)
$$

Given the black-event mark sequence, the total mass in urn II after its $j$-th update is precisely $S_j$. If its fraction before that update is $z$, write $r_j=M_j/S_j$. Its new fraction is $z'=z+r_j(U-z)$, with $U$ Bernoulli of parameter $z$. A direct calculation gives

$$
\mathbb E[z'(1-z')\mid z,(M_i)]=(1-r_j^2)z(1-z).
$$

This is the classical variance recurrence for a Pólya urn with time-dependent deterministic reinforcement; see ([Pemantle (2007)](https://doi.org/10.1214/07-PS094)). Iteration and bounded convergence, conditional on the marks, yield

$$
\mathbb E[Y_B(1-Y_B)\mid(M_j)_{j\ge1}]=\tfrac14 V_B.
$$

The color draws of urn II are independent also of the black holding times, so the same identity holds conditional on the entire black trajectory. Defining $G_B(\lambda)=\mathbb E(e^{-\lambda A_B}V_B)$, we deduce from (4) that

$$
G_B(\lambda)=h(B)F_B(\lambda)\quad(B>0,\lambda\ge0).
 \qquad (6)
$$

## Separating the possible mark sizes {#separating-the-possible-mark-sizes .unnumbered}

The first-event decomposition now applies to the joint variables $A_B,V_B$. If $\tau$ is the first event time of rate $B$ and $M$ its independent mark, the future process starts at $B+M$, with its future normalized mass and product sharing the marks of that process. Thus

$$
\begin{aligned}
 F_B(\lambda)&=\mathbb E F_{B+M}(\lambda e^{-m\tau}),\\
 G_B(\lambda)&=\mathbb E[k(B,M)G_{B+M}(\lambda e^{-m\tau})].
 \end{aligned}
$$

Put $c_B(u)=k(B,u)h(B+u)-h(B)$. Substitute (6) into the second equation and subtract $h(B)$ times the first. The variable $e^{-m\tau}$ has density $\beta t^{\beta-1}$ on $(0,1)$, where $\beta=B/m$. Using (3), for every $\lambda>0$ we obtain

$$
\begin{aligned}
 0&=\int_0^1\beta t^{\beta-1}
       \int c_B(u)F_1(\lambda t)^{B+u}\,\mu(du)\,dt\\
 &=\beta\lambda^{-\beta}\int_0^\lambda
       s^{\beta-1}F_1(s)^B\int c_B(u)F_1(s)^u\,\mu(du)\,ds.
 \end{aligned}
$$

All inner factors are bounded and the possible singularity at zero is integrable. The integrand is continuous for $s>0$. Differentiating the zero indefinite integral and canceling its positive factor gives

$$
\int c_B(u)F_1(\lambda)^u\,\mu(du)=0
 \qquad(\lambda>0).\qquad (7)
$$

As $F_1$ ranges over $(0,1)$, equation (7) is the vanishing Laplace transform of the finite signed measure $c_B(u)\mu(du)$ on $[0,K]$. For a direct justification take $F_1(\lambda)=e^{-n}$ for each integer $n\ge1$; the $n=0$ integral also vanishes by letting $\lambda\downarrow0$. Polynomials in $e^{-u}$ are dense in the continuous functions on $[0,K]$ by the Weierstrass approximation theorem and the continuous injective change of variables $u\mapsto e^{-u}$. Hence the signed measure vanishes. Continuity of $c_B$ extends the equality from $\mu$-almost every point to the support of $\mu$. Therefore

$$
k(B,u)h(B+u)=h(B)
 \quad\text{for every }B>0,\ u\in\operatorname{supp}\mu .
 \qquad (8)
$$

Choose any $a>0$ in that support. Iteration of (8) telescopes:

$$
\begin{aligned}
 h(B)
 &=h(B+na)\prod_{j=0}^{n-1}
          \frac{(B+ja)(B+(j+2)a)}{(B+(j+1)a)^2}\\
 &=h(B+na)\frac{B(B+(n+1)a)}{(B+a)(B+na)}.
 \end{aligned}
$$

By (5), letting $n\to\infty$ gives $h(B)=B/(B+a)$. This must hold for *every* positive support point $a$, which is impossible if there are two distinct such points. The converse was proved at the beginning, completing the proof of the theorem.

## A two-valued reinforcement law {#a-two-valued-reinforcement-law .unnumbered}

For the concrete law $\mu=(\delta_1+\delta_2)/2$, dependence occurs for finite positive initial masses: indeed the first black mass $B$ can be chosen from $\{1,2,3,4\}$, with urn II initially split as $(B/2,B/2)$ and sufficiently large integer white mass in urn I. To see the finite localization, put $g(B)=\mathbb E[A_B V_B]/B$. The first-event identities and $\mathbb E e^{-m\tau}=B/(B+m)$ give

$$
g(B)=\mathbb E\left[\frac{B+M}{B+m} k(B,M)g(B+M)\right],
 \qquad h(B)=\mathbb E[k(B,M)h(B+M)].
$$

If $g=h$ at $B=1,2,3,4$, subtract the recurrences at $B=1$ and $2$. Since $M=1,2$ with equal probability and $m=3/2$, the two terms must agree: $k(B,1)h(B+1)=k(B,2)h(B+2)=h(B)$ for $B=1,2$. But the single mark of size two at $B=1$ gives $k(1,2)=5/9$, while the successive two unit marks give $k(1,1)k(2,1)=(3/4)(8/9)=2/3$. Both products must multiply $h(3)>0$ to give $h(1)$, a contradiction. Thus for some $B$ in this finite set, $g(B)\ne h(B)$ and $A_B,Y_B$ cannot be independent, by the conditional variance identity. If the original limits were independent for arbitrarily large integer $W$, the preceding convergence argument along that subsequence would imply independence of $A_B,Y_B$. Therefore all sufficiently large integer $W$ at this $B$ give dependence. This locates a finite family of counterexamples without asserting the classification for each individually prescribed composition.

# Relation to the literature {#relation-to-the-literature .unnumbered}

The source already proves convergence, uncorrelatedness, the almost-sure finiteness of selected black times for positive initial black mass, and the iid nature and marginal distributions of the selected reinforcements. The continuous-time embedding and the conditional variance calculation used here are also classical ([Athreya and Karlin (1968)](https://doi.org/10.1214/aoms/1177698013); [Pemantle (2007)](https://doi.org/10.1214/07-PS094)). Aletti, May and Secchi ([Aletti, May and Secchi (2007)](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/on-the-distribution-of-the-limit-proportion-for-a-twocolor-randomly-reinforced-urn-with-equal-reinforcement-distributions/84D4E317AFD775FAF9E6B716E73BC311)) characterize the marginal limit law for a single randomly reinforced urn with equal reinforcement distributions; the present theorem concerns the joint law, not that marginal problem. Fortini, Petrone and Sporysheva ([Fortini, Petrone and Sporysheva (2018)](https://doi.org/10.1016/j.spa.2017.06.008)), Eq. (10), identify the original model as an example of their notion of partial conditional identity in distribution, and their Proposition 7.1 detects dependence in a different Gaussian predictive model through a common random product. We credit that related method. Our argument uses a specific coupling and the first-event equations to isolate each mark size in the urn pair and obtain the exact universal independence classification. No conclusion concerning independence at each separately fixed initial composition, the source's neutral-to-the-right process, or earlier marginal results is claimed.

## AI Usage

OpenAI Dot developed the large-initial-mass limit coupling, the joint Laplace-transform argument, and the resulting classification of the common mark laws.

## AI Reviewers

An independent OpenAI Dot mathematical research agent checked the complete proof, the precise 2003 report and 2004 manuscript formulation, the earlier selected-update and marginal results, and scoped priority. The final revised proof was independently checked again after archive-access recovery; no human or formal verification is claimed.
