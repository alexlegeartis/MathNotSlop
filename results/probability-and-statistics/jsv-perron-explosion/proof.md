# Original question

Let $G$ be a finite undirected simple graph with adjacency matrix $A$. At state $x\in\mathbb Z_{\ge0}^{V(G)}$, coordinate $i$ increases by one at rate $e^{U_i(x)}$, where $$U_i(x)=\alpha x_i+\beta (Ax)_i,$$ and decreases by one at rate $1$ if $x_i>0$. Write $\lambda_1(G)$ for the largest adjacency eigenvalue, and $d_{\min}(G)$ for the minimum degree. In the case $$\alpha<0,\qquad
 \alpha+\beta d_{\min}(G)\le0<\alpha+\beta\lambda_1(G)$$ Janson, Shcherbakov and Volkov asked for the explosion behavior.

> “We conjecture that $\xi(t)$ always is explosive in this case, but leave this as an open problem.” *[Janson–Shcherbakov–Volkov, Remark 6.2 and (6.2) (2018)](https://arxiv.org/pdf/1810.01229v1#page=16)*

This is Remark 6.1 and (6.2) in the published version (Janson, Shcherbakov, and Volkov 2019). The same case was restated by Shcherbakov (Shcherbakov 2023, sec. 4.5).

# The supercritical phase

Let $T$ denote the lifetime of the minimal continuous-time Markov chain, that is, the limit of its successive jump times.



**Theorem 1**. *If $\alpha<0$ and $\theta=\alpha+\beta\lambda_1(G)>0$, then there exist $t_0>0$ and $p>0$ depending only on $G,\alpha,\beta$ such that, for every initial state $x$ and integer $k\ge0$, $$\mathbb P_x(T>kt_0)\le(1-p)^k .$$ In particular, explosion occurs almost surely from every initial state.*



#### A lower bound on the birth rate at every state.

Choose a connected component $C$ attaining $\lambda_1(G)$. The different components evolve without interaction: construct their chains independently and stop the joint chain at the first component’s explosion. Before that time the joint chain has the stated rates. It suffices to obtain the uniform bound on $C$. Let $v$ be its strictly positive Perron eigenvector and put $$M=\sum_{i\in C}v_i,\qquad v_*=\min_{i\in C}v_i,\qquad
 S(x)=\sum_{i\in C}v_i x_i,\qquad b=\theta/M .$$ The symmetry of the adjacency matrix gives the identity $\sum_{i\in C}v_i U_i(x)=\theta S(x)$. At least one $U_i(x)$ is at least $bS(x)$. Hence the total birth rate $B(x)=\sum_{i\in C}e^{U_i(x)}$ satisfies $B(x)\ge e^{bS(x)}$ at every state. This uses a projection along $v$, not an assumption about the direction in which the process escapes.

#### A uniformly likely explosion interval.

Consider the auxiliary chain on $C$ having only births, at the same rates. Each jump raises $S$ by at least $v_*$. After $k$ births its mean holding time, conditional on its state, is at most $e^{-bk v_*}$. Thus its lifetime $\sigma$ has expectation at most $K=(1-e^{-bv_*})^{-1}$, uniformly in its starting state. At $t_0=2K$, Markov’s inequality gives $\mathbb P_x(\sigma\le t_0)\ge1/2$.

Now add independent rate-one Poisson clocks of proposed deaths, one per coordinate, ignoring a proposal if the coordinate is zero. Take these clocks independent of the randomness used to generate births. Up to the first proposal the original chain agrees with the birth-only chain when they use the same birth randomness. The event of no proposal before $t_0$ has probability $e^{-|C|t_0}$ and is independent of the birth-only lifetime. Consequently the original lifetime is at most $t_0$ with probability at least $p=e^{-|C|t_0}/2>0$ from every state on $C$.

At each deterministic time $kt_0$, conditional on survival and its current state, the chain has the same lifetime bound from that state. The Markov property gives the asserted geometric bound by induction. The minimum of the component lifetimes satisfies the same upper bound.

# Related work

Shcherbakov–Volkov’s regular-graph argument already used exponentially growing aggregate rates along the subsequent birth trajectory, with unweighted population size (Shcherbakov and Volkov 2015, Theorem 4(3)). Their star-graph analysis is also model-specific. Janson–Shcherbakov–Volkov used the leading adjacency eigenvector to prove transience and suggested that the process might escape along that direction in the open regime. The weighted sum above bounds the rate without any control of the escape direction. Together with their nonexplosion theorem when $\alpha<0$ and $\alpha+\beta\lambda_1(G)\le0$, this completes the explosion classification for $\alpha<0$.

# AI Usage

OpenAI Dot developed the Perron-weighted rate bound and the uniform no-death interval argument, and checked the original conjecture and its restatement in the later survey.

# AI Reviewers

An independent OpenAI research agent checked the proof and its scope against the original conjecture.





Janson, Svante, Vadim Shcherbakov, and Stanislav Volkov. 2019. “Long Term Behaviour of a Reversible System of Interacting Random Walks.” *Journal of Statistical Physics* 175: 71–96. <https://doi.org/10.1007/s10955-019-02244-0>.





Shcherbakov, Vadim. 2023. “Probabilistic Models Motivated by Cooperative Sequential Adsorption.” *Markov Processes and Related Fields* 29 (4): 573–604. <https://doi.org/10.61102/1024-2953-mprf.2023.29.4.006>.





Shcherbakov, Vadim, and Stanislav Volkov. 2015. “Long Term Behaviour of Locally Interacting Birth-and-Death Processes.” *Journal of Statistical Physics* 158: 132–57. <https://doi.org/10.1007/s10955-014-1122-8>.




