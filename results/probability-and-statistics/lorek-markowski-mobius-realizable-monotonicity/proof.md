# Original question

For a partially ordered finite state space $E$, let $C(x,y)=1_{\{x\le y\}}$ be its zeta matrix. A kernel $P$ is Möbius-down or Möbius-up monotone if respectively $C^{-1}PC$ or $(C^{\mathsf T})^{-1}PC^{\mathsf T}$ has nonnegative entries. Stochastic monotonicity means that the transition laws at comparable states are stochastically ordered. Realizable monotonicity requires one random increasing map $F:E\to E$ for which $F(x)$ has law $P(x,\cdot)$ for every $x$. These classes are denoted by $\mathcal M_\downarrow,\mathcal M_\uparrow,
\mathcal S,\mathcal R$, respectively. Lorek and Markowski ask:

> “Does there exist a chain $X$, state space $E$, and partial ordering $\preceq$ such that $X\in \mathcal M_\downarrow\cap\mathcal M_\uparrow\cap\mathcal S
> \setminus\mathcal R$?” *Lorek and Markowski, Open Problem 1, [§5, p. 500](https://openreview.net/pdf?id=5aWXrNXK0A#page=16) (Lorek and Markowski 2017)*

# A cover counterexample



**Theorem 1**. *Such a chain exists. Its kernel can be chosen symmetric with strictly positive entries on a poset of 14 elements.*



#### The kernel.

Start with the poset $G$ having four states $a_0,a_1,b_0,b_1$ and the strict comparisons $a_i<b_j$ for all $i,j\in\{0,1\}$. In a disjoint second poset $H$, there are two lifts $x^0,x^1$ of each $x\in G$. Its only strict comparisons are $$a_i^s < b_j^{\,s\oplus (ij)},\qquad i,j,s\in\{0,1\},$$ where $\oplus$ is addition modulo two. Along three base comparisons the bit stays the same and along the fourth it flips. Add a universal bottom $\hat 0$ and top $\hat 1$ to $G\sqcup H$. Let $P$ fix these two extrema. A base state chooses either of its two lifts with probability $1/2$ each; a lifted state projects to its base state or stays put with probability $1/2$ each. Let $J$ have every entry $1/14$, and put $Q=\tfrac34P+\tfrac14J$. This is a strictly positive symmetric stochastic matrix, hence irreducible and aperiodic with uniform invariant law.

#### The three monotonicities.

For a comparable base pair, choose a uniform bit $s$ and use the two lifts specified by their comparison. For a comparable lifted pair, use a common coin to project both or leave both in place. A pair involving an extremum is automatic because $P$ fixes it. These pairwise couplings prove stochastic monotonicity of $P$. The kernel $J$ chooses a common uniform output, so $Q$ is also stochastically monotone.

For the Möbius conditions, let $C_0,C_1$ be the zeta matrices of $G,H$, and $K(x,y)=1_{\{y\text{ is a lift of }x\}}$, with rows in $G$ and columns in $H$. Then $C_0K=KC_1$ and $C_1K^{\mathsf T}=K^{\mathsf T}C_0$. Indeed each base predecessor of the projection of $y\in H$ has exactly one lift weakly below $y$; dually each base successor of the projection of $y$ has exactly one lift weakly above $y$. This includes the state itself. Thus the interior block $$P'=\begin{pmatrix}0&K/2\\K^{\mathsf T}/2&I/2\end{pmatrix}$$ commutes with $\operatorname{diag}(C_0,C_1)$. It is doubly stochastic, so $P=\operatorname{diag}(1,P',1)$ also commutes with the full $C$: its interior action preserves the all-ones row from the new bottom and the all-ones column to the new top. Transposing and using symmetry gives $PC^{\mathsf T}=C^{\mathsf T}P$. Thus both Möbius conjugates of $P$ equal $P$.

Finally write $J=\boldsymbol1 u^{\mathsf T}$, where $u$ is uniform. Since $Ce_{\hat1}=C^{\mathsf T}e_{\hat0}=\boldsymbol1$, the two conjugates of $J$ are $e_{\hat1} u^{\mathsf T}C$ and $e_{\hat0} u^{\mathsf T}C^{\mathsf T}$, both nonnegative. The same conditions hold for their convex mixture $Q$.

#### Obstruction to a common update.

An increasing map cannot send all four base states to their respective two-point fibers. If it did, with bits $s_i$ for $a_i$ and $t_j$ for $b_j$, the three untwisted comparisons would give $s_0=t_0,\ s_0=t_1,\ s_1=t_0$, while the fourth would require $s_1\ne t_1$. Hence for any random increasing map, $$\sum_{x\in G}\mathbb P\{F(x)\in\{x^0,x^1\}\}\le 3.$$ But for $Q$ each summand would be $3/4+(1/4)(2/14)=11/14$, whose sum $22/7$ exceeds 3. Thus $Q\notin\mathcal R$. We make no claim that 14 states are necessary.

# Related Work

Fill and Machida (Fill and Machida 2001, Theorem 2.9 and Examples 4.5–4.6) already separate stochastic and realizable monotonicity with cyclic posets and indicator inequalities. Here the two-way covering identities give the additional Möbius properties required by Lorek and Markowski. Lorek’s later work on Siegmund duality (Lorek 2018) supplies related criteria; his 2026 chapter (Lorek 2026), by its abstract, concerns explicit transient probabilities.

# AI Usage

OpenAI Dot developed the two-sheeted cover construction, its commutation with both zeta matrices and the fiber inequality, and checked the definitions and exact published problem.

# AI Reviewers

A separate OpenAI research agent checked the original scope, both Möbius identities including the extrema, the ordered pair couplings, and the fiber obstruction after uniform mixing.





Fill, James Allen, and Motoya Machida. 2001. “Stochastic Monotonicity and Realizable Monotonicity.” *Annals of Probability* 29 (2): 938–78. <https://doi.org/10.1214/aop/1008956698>.





Lorek, Paweł. 2018. “Siegmund Duality for Markov Chains on Partially Ordered State Spaces.” *Probability in the Engineering and Informational Sciences* 32 (4): 495–521. <https://doi.org/10.1017/S0269964817000341>.





———. 2026. “Transient Probabilities in Partially Ordered Markov Models: Duality-Based Methods.” In *Transient, Steady-State, and Ruin Probabilities of Markov and Gambling Models*, 844:41–69. Contemporary Mathematics. American Mathematical Society. <https://doi.org/10.1090/conm/844/16769>.





Lorek, Paweł, and Piotr Markowski. 2017. “Monotonicity Requirements for Efficient Exact Sampling with Markov Chains.” *Markov Processes and Related Fields* 23 (3): 485–514. <https://math-mprf.org/journal/articles/id1474/>.




