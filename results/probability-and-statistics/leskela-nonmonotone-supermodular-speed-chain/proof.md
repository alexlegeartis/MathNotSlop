# The question

In Problem 3 of (Leskelä 2022, 215), Leskelä asks whether a stationary ergodic continuous-time Markov intensity can fail stochastic monotonicity while satisfying the speed order in his equation (2). Namely, if $0<c_1\le c_2$, the finite-dimensional random vector of intensities at speed $c_2$ should be smaller in supermodular order than the corresponding vector at speed $c_1$. The question concerns all finite time vectors, not merely bivariate correlations or the monotonicity of a single queue’s workload.

A real function is supermodular when its value at the coordinatewise minimum and maximum of two vectors sums to at least the sum of its values at the vectors themselves. A stochastic order comparison for transition laws is with respect to the ordinary numerical order of the intensity states.



**Theorem 1**. *Let $A_t$ and $B_t$ be independent stationary Bernoulli-$1/2$ refresh processes. Their refresh times are Poisson with respective rates $2$ and $1$, and every refresh draws an independent fair bit. Then $$\lambda(t)=1+2A_t+B_t$$ is an irreducible stationary ergodic continuous-time Markov chain on four positive states. It is not stochastically monotone, but for every $0<c_1\le c_2$ it satisfies the full finite-dimensional supermodular speed order.*





*Proof.* The four states $1,2,3,4$ correspond respectively to $(0,0),(0,1),(1,0),(1,1)$. At stationarity each has probability $1/4$, and the chain is irreducible. The instantaneous rate from state $2$ to $4$ is $1$, because the first bit refreshes at rate $2$ and draws 1 with probability $1/2$. From state $3$ to $4$ the rate is $1/2$. Hence at small positive time the upper-tail probability of state $4$ is greater starting from state $2$ than from $3$. This disproves stochastic monotonicity.

For the speed order, first consider a single refresh bit. At a finite ordered list of observation times, condition on all refresh boundaries between them. Times in each block with no intervening refresh share one independent fair bit. Couple the sets of boundaries at speeds $c_1,c_2$ by superposing an independent Poisson process of the additional rate. The higher speed splits some blocks into smaller ones. Replacing the shared fair bit of a block by independent fair bits on two subblocks weakens the expected value of any supermodular test. Indeed, condition on every other bit, and regard the test as a function $\phi(a,b)$ of the two subblock labels. Supermodularity gives $$\phi(0,0)+\phi(1,1)\ge\phi(0,1)+\phi(1,0).$$ The difference between the expected values with one shared label and two independent labels is exactly one quarter of the difference in this inequality. Repeat over all the block splits, then take expectations over the coupled boundaries. This proves the comparison for a single refresh process at every finite list of observation times (repeated times can be grouped together).

For the weighted sum, condition on the sampled vector of the second bit. The original test of $(1+2A_i+B_i)_i$ is supermodular as a function of the first-bit vector, because the coordinatewise affine maps are increasing. Replace the first process at speed $c_1$ by the one at speed $c_2$ using the preceding comparison. Similarly condition on the new first-bit vector and replace the second process. Independence justifies both conditional comparisons. This proves the required order for $\lambda$. ◻



# Related work and scope

Miyoshi and Rolski (Miyoshi and Rolski 2004) and other queueing work establish sufficient speed-order conditions. Kulik’s bivariate lag-order results for nonmonotone chains (Kulik 2004) do not by themselves give the all-finite-dimensional order requested in Problem 3. The recent result of Shmalo (Shmalo 2026) gives finite-state counterexamples to the distinct speed-monotonicity conjecture about stationary workload (Leskelä’s Problem 1) and does not establish the supermodular speed order of Problem 3. We do not claim a new resolution of Problem 1. The present four-state construction resolves Problem 3; no three-state construction or general characterization is claimed. Classical independent refresh coupling and supermodularity are credited. Targeted priority searches did not locate the exact four-state construction or equivalent full-dimensional result, without asserting absolute priority.

# AI Usage

OpenAI Dot mathematics research agent developed the independent-refresh construction and conditional supermodular comparison. Coordinating OpenAI Dot checked the transition-rate obstruction, exact original scope and proof, then prepared this note.

# AI Reviewers

Separate coordinating and independent AI research review checked the mathematical proof and distinguished earlier bivariate and workload results. No human or formal proof-assistant verification claimed.





Kulik, Rafał. 2004. “Monotonicity in Lag for Non-Monotone Markov Chains.” <https://mysite.science.uottawa.ca/rkulik/papers/PEIS2004.pdf>.





Leskelä, Lasse. 2022. “Ross’s Second Conjecture and Supermodular Stochastic Ordering.” *Queueing Systems* 100: 213–15. <https://doi.org/10.1007/s11134-022-09824-0>.





Miyoshi, Naoto, and Tomasz Rolski. 2004. “Ross-Type Conjectures on Monotonicity of Queues.”





Shmalo, Yitzchak. 2026. “Finite-State Counterexamples to Ross’s Second Queueing Conjecture.” <https://arxiv.org/abs/2609.25084>.




