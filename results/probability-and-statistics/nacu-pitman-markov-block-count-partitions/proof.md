# Proof

# The classification

Let $\Pi_n$ be the restriction to $[n]$ of an infinite exchangeable partition and $K_n=|\Pi_n|$. Nacu [@nacu p. 3] asks for the Markov-count classification; Pitman [@pitman Problem 4.3.4] asks whether $K_n$ Markov and tending to infinity forces the Gibbs form of Theorem 4.6. The Markov property below is in the natural filtration of $K$ alone.

::: theorem
The count process is Markov if and only if the partition belongs to the union of these classes:

1.  Exchangeable Gibbs partitions: the EPPF has the form $p(n_1,\ldots,n_k)=V_{n,k}\prod_i W_{n_i}$ with positive weights $W_j$, $W_1=1$, and a consistent nonnegative array $V$.

2.  Paintboxes with at most one positive atom, of arbitrary random mass $P\in[0,1]$, and remaining dust.

3.  Mixtures of the pure-dust paintbox and dust-free paintboxes with at most two positive atoms.

The weights in the first family can be normalized to $W_j=(1-\alpha)_{j-1}$ for $\alpha<1$, or $W_j=1$ for the limiting type $\alpha=-\infty$. The classes may overlap.
:::

In particular $K_n\to\infty$ leaves only the Gibbs family and the one-atom family with $P<1$ almost surely. For $P=1/2$, the number of blocks divided by $n$ converges to $1/2$ almost surely, but the EPPF satisfies $p(3,1)=1/16>0=p(2,2)$, ruling out Gibbs form with positive weights. Hence the exact question of Pitman has a negative answer. The no-dust case with $K_n\to\infty$ is affirmative.

# From count histories to singleton extension

Use $p(\lambda)$ for the probability of any particular partition with block sizes $\lambda=(n_1,\ldots,n_k)$ (EPPF). Let $q(n,k)$ be the conditional probability that $K_{n+1}=k+1$ given $K_n=k$, chosen arbitrarily on impossible states.

An increment pattern of the count process corresponds to the gaps $d_1,\ldots,d_k$ between consecutive block minima, including the last gap (the boundary is $n+1$). Let $R_{d,b}$ count partitions with that gap pattern and ordered block sizes $b_1,\ldots,b_k$ in order of appearance. If $R_{d,b}>0$, the prefix sums of $b$ dominate those of $d$, since all elements preceding a new minimum must belong to preceding blocks. Equality $b=d$ forces contiguous interval blocks uniquely. Thus $R$ is triangular with diagonal one in descending lexicographic order, as in Nacu's increment inversion [@nacu].

Apply the Markov property to the probability of each pattern followed by a new singleton. It gives $$\sum_bR_{d,b}\{p(b,1)-q(n,k)p(b)\}=0$$ for every $d$, including impossible patterns. Invert $R$ to obtain $$p(\lambda,1)=q(n,k)p(\lambda).\label{single}$$ Conversely, this identity gives the Markov property by conditional expectation.

# Appending arbitrary blocks

EPPF consistency is $p(\lambda)=\sum_i p(\lambda+e_i)+p(\lambda,1)$. Inductively, for every $m\ge1$, $$p(\lambda,m)=c_m(n,k)p(\lambda).\label{append}$$ The base $m=1$ is [\[single\]](#single){reference-type="eqref" reference="single"}. Applying consistency to $(\lambda,m)$ and then [\[single\]](#single){reference-type="eqref" reference="single"} gives $$p(\lambda,m+1)=(1-q(n+m,k+1))p(\lambda,m)-\sum_i p(\lambda+e_i,m).$$ The induction hypothesis on both terms, and consistency on $\lambda$, yield $$c_{m+1}(n,k)=(1-q(n+m,k+1))c_m(n,k)
 -(1-q(n,k))c_m(n+1,k).$$ No division by a possibly zero EPPF has occurred.

# Possible supports

By Kingman's paintbox representation [@pitman], let $M$ be the essential supremum of the number of positive atoms. Every block-size composition with $k\le M$ has positive EPPF: assign the $k$ blocks to distinct positive atoms on an event of positive probability. Suppose $2\le M<\infty$, and compare $\lambda=(2,\ldots,2)$ and $\lambda'=(M+1,1,\ldots,1)$, both with $M$ blocks and total $2M$. If positive dust and at least two atoms coexist with positive probability, then $p(\lambda',2)>0$ but $p(\lambda,2)=0$, contradicting [\[append\]](#append){reference-type="eqref" reference="append"}. Hence whenever dust is positive there is at most one positive atom. It follows that $p(\lambda,1)=0$: realizing $\lambda$ uses all $M$ atoms and no dust. If exactly one positive atom coexists with dust with positive probability, then $p(\lambda',1)>0$, again a contradiction. For finite $M\ge2$, therefore, the only dust-positive paintbox is pure dust.

For $M\le1$ this yields class 2. There is only one possible block-size shape at each $(n,k)$: all singletons or one nonsingleton and the rest singletons. Thus [\[single\]](#single){reference-type="eqref" reference="single"} holds. For $M=2$ the allowed laws are class 3. All-distinct histories are unique; after a repeat with $K_n=2$, both atoms are already represented and no new block can occur. The $K_n=1$ history is unique as well. Consequently the count is Markov for this entire class.

# Gibbs factorization when at least three atoms are possible

Suppose $M\ge3$, including $M=\infty$. Define $$r(a,b)=\frac{p(a+1,b-1)}{p(a,b)},\qquad a\ge1,\ b\ge2.$$ Using [\[append\]](#append){reference-type="eqref" reference="append"} to add any other blocks in the same order, transferring one element from a block of size $b$ to one of size $a$ multiplies the probability by this same ratio whenever the total number of blocks is at most $M$; all relevant probabilities are positive. Comparing direct transfer from $c$ to $a$ in the triple $(a,b,c)$ with transfers $b\to a$ followed by $c\to b$, for $b,c\ge2$, gives $$r(a,b)r(b-1,c)=r(a,c).$$ Set $f(a)=r(a,2)>0$, so $r(a,b)=f(a)/f(b-1)$ and by symmetry $f(1)=1$. Define $W_1=1$ and $W_{a+1}=f(a)W_a$. Compositions of a given total and number of positive parts are connected by unit transfers, therefore the ratio of their EPPFs is the ratio of their products of weights. This proves $p(\lambda)=V_{n,k}\prod_iW_{n_i}$ for $k\le M$. For finite $M$ and $k>M$, only the all-singleton shape can have positive probability, so the same factorization extends by setting $V_{n,k}=0$ for $n>k$ and $V_{n,n}=p(1^n)$.

Consistency for two blocks gives that $f(a)+f(b)$ depends only on $a+b$. Hence $f(a+1)-f(a)=f(2)-1=c$ is constant, and $f(a)=1+(a-1)c>0$ implies $c\ge0$. If $c=0$, the $W_j$ are all one. If $c>0$, write $\alpha=1-1/c<1$ and absorb the factor $c^{n-k}$ into $V$; the weights become $(1-\alpha)_{j-1}$. The resulting usual Gibbs recursions and mixture characterization are those of Gnedin--Pitman [@gnedin]. The degenerate one-block and singleton laws are included. Every Gibbs EPPF satisfies [\[single\]](#single){reference-type="eqref" reference="single"}, establishing the converse and the theorem.

Indeed the count in class 2 is the number of dust observations plus one if the atom was sampled, so the strong law proves the claimed limit. Without dust, $K_n\to\infty$ requires infinitely many atoms and the Gibbs classification gives Pitman's representation.

#### Scope and prior.

Nacu's finite inversion and Gnedin--Pitman's Gibbs classification are prior. Earlier sufficientness postulates [@bacallado] also assume a separate rule for joining an existing block, which is not imposed here. The new implication uses only the count history and handles zero-probability shapes explicitly. We classify infinite exchangeable partitions, not arbitrary finitely exchangeable or partially exchangeable laws.

#### AI Usage.

OpenAI Dot derived the singleton-to-all-block extension, support exclusions and transfer-ratio factorization.

#### AI Reviewers.

Independent mathematical and primary-source review checked the entire classification, including zero-probability states and dust exceptions.
