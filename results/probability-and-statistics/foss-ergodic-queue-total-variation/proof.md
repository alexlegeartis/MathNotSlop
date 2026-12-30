# Original question

For a first-come, first-served queue with $m$ identical servers, $W_n$ is the sorted workload vector immediately before arrival $n$, and $\sigma_n$ and $\Delta_n$ are that customer’s service time and the following interarrival time. Foss (Foss 2009, sec. 1.1) assumes jointly stationary ergodic input with $\mathbb E\sigma_1<m\mathbb E\Delta_1$ and $W_1=0$, and asks:

> Does the law of $W_n$ converge in total variation to the minimal stationary workload law? *[Foss, Section 1.1, p. 2 (2009)](https://arxiv.org/pdf/0909.0462#page=2).*

[He (2026), Theorem 1](https://worldresearchstate.com/research/papers/WRS-P001255/v/1/paper.pdf#page=2) had already given a negative answer for every $m\ge2$ using fixed-length blocks and a reflected workload carry. We use random cycle lengths to obtain exponential absolute regularity of the input. The waiting-time obstruction without a mixing requirement also follows from He’s construction.



**Theorem 1**. *There is a stable $G/G/2$ FCFS queue driven by a stationary, exponentially absolutely regular input, with bounded strictly positive service and interarrival times, for which $$\sup_A\bigl|\mathbb P(W_n\in A)-\pi_{\min}(A)\bigr|=1
          \qquad(n\ge1)$$ when $W_1=0$. Its workload vectors converge in distribution to $\pi_{\min}$. For the waiting-time marginal alone, the total-variation distance is at least $2/5$ for every $n$.*



# The input

Let $D=\{3^{-j}:j\ge1\}$ and put $\mu(3^{-j})=2^{-j}$. A cycle with marks $(a,b,k)$, where $a,b\in D$ and $k\in\{1,2\}$, consists of one long arrival and $k$ short arrivals. The service and following interarrival times are $$\begin{array}{c|cc}
 & \text{service} & \text{following interarrival}\\ \hline
 \text{long} & 4+2k+b-a & 4\\
 \text{nonfinal short (if any)} & 1 & 2\\
 \text{final short} & 4 & 2 .
\end{array}$$ From the final short of one cycle, the next cycle has marks $(b,c,k')$, with fresh independent $c\sim\mu$ and $k'$ uniform in $\{1,2\}$. Use the stationary version of the resulting arrival-indexed Markov chain, whose other state coordinate is the position within a cycle. For given $(a,b,k)$, each of the $k+1$ positions has probability $\mu(a)\mu(b)/(2M)$, where $M=1+\mathbb E k=5/2$. They sum to one. Each short position inherits the mass of its predecessor, and the final-short flow into a new long position gives exactly the claimed mass, by the independent refresh of $c,k'$.

For a uniform mixing bound, fix $a_*=1/3$. From any arrival position, the next long position is reached after $d\in\{1,2,3\}$ steps. Each of $8-d=5,6,7$ is a sum of cycle lengths 2 and 3. Force those lengths, choose all newly drawn marks $c=a_*$, and at the final long position choose $k'=1$. This forces the chain into the long state $(a_*,a_*,1)$ after eight steps, with a probability bounded below uniformly in the initial state. The eight-step kernel therefore has a common point-mass minorization, which gives geometric convergence by coupling and exponential absolute regularity in stationarity. The input, a function of the chain, inherits the mixing bound. It also has regenerative blocks, obtained between visits to this fixed state, with independent blocks after the initial delayed one.

Each cycle contributes interarrival total $4+2k$ and service total $7+3k+b-a$. With the above stationary masses the arrival means are therefore $$\mathbb E\Delta_1=\frac{14}{5},\qquad
 \mathbb E\sigma_1=\frac{23}{5}<2\mathbb E\Delta_1.$$ The two-sided stationary construction satisfies Foss’s stability and input assumptions.

# The reflected carry

For sorted workloads $(u,v)$, the next vector is the sorted pair $((u+\sigma-\Delta)_+,(v-\Delta)_+)$. If a long arrival sees $(x,2)$, with $0\le x\le1/3$, the following short sees $(0,2k+x+b-a)$. The same formula applies to an initial empty long arrival with $x=0$. During a nonfinal short, the service finishes before the next arrival, and the other workload falls by 2. Consequently the short arrival with $\ell$ shorts remaining sees $(0,2\ell+x+b-a)$. At the final short, the new job leaves workload 2 at the next long arrival, and the other workload is reflected at zero. Thus the smaller workload obeys the cycle recursion $$x_{\mathrm{next}}=[x+b-a]_+ .
              \tag{1}$$ For the trajectories below it is at most $1/3$, so the coordinates are sorted in the stated way.

Index the cycles by $j$, with $a=a_j$ and $b=a_{j+1}$. There is a stationary workload trajectory $x_j=a_j$ at long arrivals, by (1). Its short workload vectors are $(0,2\ell+a_{j+1})$. If the queue starts empty at a short, the state stays empty until the final short is assigned, and the first subsequent long sees $(0,2)$. Thus from empty, at the first long cycle $j_0$ the carry is zero, whether or not initialization was itself a long arrival. Iterating (1) gives $$x_j=a_j-m_j,\qquad
      m_j=\min_{j_0\le i\le j}a_i>0 .
      \tag{2}$$ In each direction of time the infimum of the cycle marks is zero almost surely. Indeed, the stationary hidden chain is ergodic and every prescribed mark has positive mass at long arrivals. When the empty initialization is sent to the past, (2) therefore gives exactly the stated stationary trajectory at every fixed arrival. Monotonicity of the sorted workload recursion makes this the minimal stationary trajectory (Loynes 1962). When the starting time is fixed and the evaluation time advances, the same $m_j$ tends to zero. Thus the workload and its stationary version driven by the same input become arbitrarily close, proving weak convergence.

# Disjoint supports

The set $$E=\{(a,2):a\in D\}\ \cup\
   \{(0,2\ell+a): a\in D,\ \ell=1,2\}$$ has probability one under $\pi_{\min}$. For $a,m\in D$, $a-m\notin D$. The only nontrivial case is $a=3^{-i}>3^{-j}=m$, where $3^{j-i}-1$ is greater than one and not divisible by three. Thus the long workload in (2) cannot lie in the stationary long support, and $(0,2)$ is not in the stationary short support. At short arrivals following a long, the positive workload is $2\ell+a_{j+1}-m_j$, which lies within $1/3$ of $2\ell$ but not in $2\ell+D$; the two short windows are disjoint. Before the first long the observation, if any, is empty. Therefore $\mathbb P(W_n\in E)=0$ for all $n$, which proves the total-variation claim. The first coordinate of the minimal stationary vector belongs to $D$ exactly at long arrivals, of mass $1/M=2/5$, and the first coordinate from empty never belongs to $D$. This gives the waiting-time statement.

# Related work

Loynes (Loynes 1962, 516) showed that a subcritical multiserver queue can have multiple stationary regimes; Whitt (Whitt 1972, Examples 2.1–2.2) discusses this and failure of empty returns. Neither refutes convergence from empty to the *minimal* law. [He (2026)](https://doi.org/10.5281/zenodo.24701175) refutes that convergence for stationary ergodic input; the finite-past reflected carry separates the supports. Our random-cycle construction replaces the fixed block phase with an exponentially absolutely regular input. Regeneration of input does not reset workloads; results requiring suitable workload accessibility or renovation events (Foss and Konstantopoulos 2003) are unaffected. Inputs are not i.i.d.

# AI Usage

OpenAI Dot independently developed the marked cycles, workload recursion, support separation and uniform mixing bound.

# AI Reviewers

An independent OpenAI research agent checked the original question, stationarity, strict load, mixing, minimality and all arrival phases. A later review identified and checked He’s earlier counterexample.





Foss, Sergey. 2009. “Some Open Problems Related to Stability.” <https://arxiv.org/abs/0909.0462>.





Foss, Sergey, and Takis Konstantopoulos. 2003. “Extended Renovation Theory and Limit Theorems for Stochastic Ordered Graphs.” *Markov Processes and Related Fields* 9 (3): 413–68. <https://www.math-mprf.org/journal/articles/id979/>.





Loynes, R. M. 1962. “The Stability of a Queue with Non-Independent Inter-Arrival and Service Times.” *Proceedings of the Cambridge Philosophical Society* 58 (3): 497–520. <https://doi.org/10.1017/S0305004100036781>.





Whitt, Ward. 1972. “Embedded Renewal Processes in the GI/G/s Queue.” *Journal of Applied Probability* 9 (3): 650–58. <https://doi.org/10.2307/3212333>.

He, Zixuan. 2026. “Maximal Total-Variation Separation in Stable Stationary-Ergodic Multiserver Queues.” Preprint, December 1. <https://doi.org/10.5281/zenodo.24701175>.
