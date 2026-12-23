# Original conjecture

For a connected simple locally finite graph $G$, consider the discrete-time branching walk in which every particle independently has a fixed offspring law and its children independently take one simple random walk step. Following Müller, write $\rho_e(G)$ for the infimum of $\rho(F)$ over all infinite connected induced $F\subseteq G$ with finite inner vertex boundary. The spectral radius is the exponential return rate of simple random walk on $F$. Our example also works if one uses the walk on $G$ killed on exiting $F$ to measure this radius.

Müller asked (Müller 2007, Conjecture 5.2, p. 26), in the first version entitled *Strong recurrence for branching Markov chains* (the published version states it as Conjecture 3.28 (Müller 2008, 598)):

> Let $G$ be a graph with bounded degrees. The BRW $(G,\mu)$ with constant offspring distribution is strongly recurrent if $m>1/\rho_e(G)$.

Here $m$ is the mean offspring number, and strong recurrence means almost-surely infinitely many visits to the root. Benjamini and Müller (Benjamini and Müller 2012, sec. 4.2, Conjecture 4.4) restated the criterion as an equivalence.



**Theorem 1**. *For every integer $D\ge3$ there is a single connected simple $D$-regular graph $G_D$ with $\rho_e(G_D)=1$ such that, for every fixed offspring law with no zero offspring and finite mean $$1<m\le r_D:=\frac{D}{2\sqrt{D-1}},$$ the simple branching random walk on $G_D$ is weakly recurrent. That is, its probability of infinitely many visits to the root is strictly between zero and one. For every such $D$, the same result holds on a tree of maximum degree $D$.*



Since $r_D>1$, Theorem <a href="#thm:main" data-reference-type="ref" data-reference="thm:main">1</a> refutes the proposed strict implication. For $D=3$, one may take offspring support $\{1,2\}$ with mean $21/20$. The upper implication for $m>r_D$ on all graphs of maximum degree $D$ is already due to Müller (Müller 2008, Corollary 3.24 and Remark 3.25). The point here is that the worst-case threshold persists even when $\rho_e(G)=1$, and that weak recurrence, rather than local transience, occurs up to and including the endpoint.

# Avoidable vertices in every cone

Let $T_D$ be the $D$-regular tree rooted at $o$ and let $P$ be its simple-walk kernel. For a given target vertex, write $F(z)$ for the first-hit generating function from a neighbor, ignoring paths without a hit. The radial walk decreases with probability $1/D$ and increases with probability $(D-1)/D$ before the hit. First hits at time $2k+1$ correspond to Dyck paths of length $2k$ and a final down step, so $$F(z)=\frac{z}{D}C\!\left(\frac{z^2(D-1)}{D^2}\right),
 \qquad
 C(u)=\sum_{k\ge0}C_k u^k=\frac{1-\sqrt{1-4u}}{2u}.$$ In particular $F(r_D)=1/\sqrt{D-1}$ and $r_DF(r_D)=D/[2(D-1)]<1$. Successive first hits along the unique route to a vertex $v$ give $F(z)^{d(o,v)}$, and the first return from $v$ has generating function $zF(z)$. Renewal at $v$ gives, including at the endpoint $z=r_D$, $$\label{eq:green}
 \sum_{n\ge0}z^nP^n(o,v)=
 \frac{F(z)^{d(o,v)}}{1-zF(z)}.$$ All series are nonnegative for $z\in[0,r_D]$. For a branching walk of mean $m$, the left side with $z=m$ is the expected total number of visits to $v$ from $o$, by the first-moment recursion for the generation counts.

Enumerate the rooted descendant cones of $T_D$, repeating each infinitely often. In the $j$th listed cone, choose a vertex $u_j$ far enough from $o$ that the right side of <a href="#eq:green" data-reference-type="eqref" data-reference="eq:green">[eq:green]</a> at $r_D$ is at most $2^{-j-2}$. Choose depths strictly increasing. Mark one edge $u_jv_j$ to a child of $u_j$. Every branching walk on $T_D$ with $m\le r_D$ therefore avoids every $u_j$ with probability at least $3/4$, by summing expected visits. In the same event it avoids each $v_j$, since the unique route from $o$ to $v_j$ passes through $u_j$. Its visits to $o$ are finite almost surely by <a href="#eq:green" data-reference-type="eqref" data-reference="eq:green">[eq:green]</a>.

# Finite traps visible to every finite-boundary restriction

Subdivide each marked edge by $s_j$. Take a finite cubic prism with one edge subdivided, of size going to infinity with $j$, and call its unique degree-two vertex $w_j$. Let $H_j$ be the Cartesian product of this graph with $K_{D-2}$. All its vertices have degree $D$ except the $D-2$ copies of $w_j$, which have degree $D-1$. Join $s_j$ to these copies. This gives a connected simple $D$-regular graph $G_D$. Until the original branching walk on $T_D$ first visits an endpoint of a marked edge, its dynamics can be coupled identically with those on $G_D$. In particular the event avoiding all $u_j$ gives finite root visits in $G_D$ with probability at least $3/4$.

Now fix an infinite connected induced $F$ with finite inner boundary. Project each inserted vertex and each decoration $H_j$ to $u_j$, retaining each original vertex. The boundary projects into a finite ball of $T_D$. The set $F$ contains infinitely many original vertices: deleting all original vertices leaves only finite components, and a finite set of original vertices is adjacent to only finitely many of them. Take an original vertex of $F$ beyond the projected boundary in rooted depth. The entire descendant cone, with its subdivisions and decorations on descending edges, lies in $F$. Indeed, a first exit from $F$ on a route within that cone would require a boundary point whose projection lies outside the chosen ball. By the enumeration, $F$ thus contains $H_j$ of unbounded sizes.

On $H_j$ the killed kernel from $G_D$ has the constant-function Rayleigh quotient $$1-\frac{D-2}{D\,|H_j|},$$ since $D-2$ edges lead out of the decoration. Its top eigenvalue is at least this quotient. The kernel killed outside $F$ has at least that return rate, by restriction and by the positive-probability routes to and from the decoration. Ordinary SRW on $F$ has entrywise probabilities at least those of this killed kernel. Both return rates are at most one, so unbounded $|H_j|$ proves that both rates are one, and hence $\rho_e(G_D)=1$.

For the tree version, attach a pendant path of length tending to infinity at each $s_j$ instead. The degree is at most $D$, and every finite-boundary $F$ contains such paths of unbounded length. The same constant-function Rayleigh quotient, using the original vertex degrees as reversible weights, is one minus the reciprocal of the total degree weight in the path. This again tends to one.

# Why recurrence has positive probability

For any $m>1$, some finite decoration $H_j$ has killed spectral radius greater than $1/m$. Its finite irreducible kernel has a site $y$ and a (possibly even) time $L$ with $m^L P_{H_j}^{L}(y,y)>1$. Descendants at $y$ every $L$ generations whose intervening paths stay in $H_j$ form an ordinary supercritical branching process. Starting at $o$, there is positive probability to send a first-child lineage to $y$ along a fixed finite route and then to have this embedded process survive.

Survival gives particles at $y$ at arbitrarily late sampled times. Along successive such times separated by more than the length of a fixed path from $y$ to $o$, let a selected particle try to send a first-child lineage along that path. At each finite trial time the conditional success probability is bounded below by the same positive constant; the failure product shows that infinitely many eligible trials with only finitely many successes have probability zero. Thus infinite root visits have positive probability, completing the proof of weak recurrence.

# Related work

Müller (Müller 2008, Example 3.19) already refuted the unbounded-degree version by attaching infinite rays throughout an exploding-degree skeleton. We use the related idea of high-radius decorations, but sparse anchors in every cone allow a bounded-degree comparison walk to avoid them with positive probability. The standard tree Green formula includes the critical endpoint, and the finite decorations preserve regularity. Bertacchi and Zucca (Bertacchi and Zucca 2011, Examples 4.32–4.33) use local changes in branching rates or offspring to obtain nonstrong local survival. In contrast, the offspring law here is spatially constant and only the unweighted graph is modified. We do not address Müller’s separate conjecture about boundaries transient for the branching walk.

# AI Usage

OpenAI Dot developed the sparse-anchor construction, the comparison up to first contact, and the regular finite decorations. It derived the endpoint Green estimate and checked the exact original threshold and the existing universal upper bound.

# AI Reviewers

An independent OpenAI review checked the exact original question, the spectral-radius argument for every finite-boundary restriction, the critical Green calculation, and the Cartesian-product decoration.





Benjamini, Itai, and Sebastian Müller. 2012. “On the Trace of Branching Random Walks.” *Groups, Geometry, and Dynamics* 6 (2): 231–47. <https://ems.press/journals/ggd/articles/11173>.





Bertacchi, Daniela, and Fabio Zucca. 2011. “Recent Results on Branching Random Walks.” arXiv:1104.5085. <https://arxiv.org/abs/1104.5085>.





Müller, Sebastian. 2007. “Strong Recurrence for Branching Markov Chains.” arXiv:0710.4651v1. <https://arxiv.org/abs/0710.4651v1>.





———. 2008. “Recurrence for Branching Markov Chains.” *Electronic Communications in Probability* 13: 576–605. <https://doi.org/10.1214/ECP.v13-1424>.




