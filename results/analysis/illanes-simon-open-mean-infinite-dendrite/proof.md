Illanes and Simón studied open means on continua (Illanes and Simón 2003). Their examples include finite simple $n$-ods and the Cantor fan, which is not locally connected. They asked whether an open mean exists on a dendrite other than a finite tree; see Charatonik (Charatonik 2003, Question 3.48, p. 69) and Illanes (Illanes 2007, Problem 16, p. 282). A dendrite is a compact, locally connected metric continuum containing no simple closed curve. In particular an infinite tree completed at its ends can be a dendrite even though a cone over a Cantor set is not.



**Theorem 1**. *The compact regular ternary tree with branch heights tending to one admits an open mean $D\times D\to D$. In particular, its second symmetric product $F_2(D)$ admits an open retraction onto the copy of $D$ consisting of singletons.*





*Proof.* Put $G=(\mathbb Z/3\mathbb Z)^{\mathbb N}$ with the product topology, and let $K_n\subset G$ consist of the sequences whose first $n$ digits vanish, so $K_0=G$. Set $h_n=1-2^{-n}$ for $n\ge0$. At height $s\in[0,1)$ put $$\ell(s)=|\{n\ge0:h_n<s\}|,\qquad H_s=K_{\ell(s)},\qquad H_1=\{0\}.$$ In $G\times[0,1]$ identify $(a,s)$ with $(b,s)$ exactly when $a-b\in H_s$. Denote the quotient by $D$ and write $q(a,s)=[a,s]$. This is the compact completion of the rooted ternary tree: a word of length $n$ labels a vertex at height $h_n$, and its three one-digit extensions label its three children at $h_{n+1}$. Give the edges length $h_{n+1}-h_n$. The resulting completion is compact, since its finite truncations at height $h_n$ are $2^{-n}$-dense. It is a real tree: two radial arcs share precisely their segment from the root to their last common prefix, and the remaining portions give the unique joining geodesic. The map $q$ into this metric model is continuous: agreement of the first $n$ digits makes two equal-height points at most $2(1-h_n)$ apart, and a height change has its usual length. The quotient and metric topologies coincide by compactness. Metric balls in a real tree are connected, so $D$ is a dendrite. Distinct infinite words give distinct endpoints at height one; hence $D$ is not a finite tree.

Define $$m([a,s],[b,t])=\left[(a+b)/2,\min(s,t)\right].$$ Halving means multiplication by $2$ in each copy of $\mathbb Z/3\mathbb Z$. The operation is well defined since $H_s,H_t\subseteq H_{\min(s,t)}$, and each of these subgroups is invariant under halving. It is symmetric and fixes the diagonal. It is continuous because its lift to $(G\times[0,1])^2$ is continuous and the quotient onto $D^2$ is a closed surjection.

To prove openness, let $U,V$ be open neighborhoods of $[a,s],[b,t]$, put $u=\min(s,t)$ and $c=(a+b)/2$. First suppose $u<1$. If $s<1$, the compact fiber $(a+H_s)\times\{s\}$ lies in $q^{-1}U$, so $(a+H_s)\times I$ lies in $q^{-1}U$ for some relative-open interval $I$ about $s$. If $s=1$, use $(a+K_N)\times I$ instead, choosing $N\ge\ell(u)$ as large as needed. Choose a cylinder $(b+B)\times J\subset q^{-1}V$ in the same way, and write $A$ for the subgroup in the first cylinder. Both $A$ and $B$ lie in $H_u$, and at least one equals $H_u$, since at least one input has height $u<1$. Consequently $$(a+A+b+B)/2=c+H_u.$$ Independently, $\{\min(i,j):i\in I,\ j\in J\}$ contains a relative-open interval $L$ about $u$: at unequal heights one may keep the higher input fixed, and at equal heights one may vary both together. Shrink $L$ so that $H_v\subseteq H_u$ for all $v\in L$. This is possible even at a branching height: $H$ retains the larger subgroup at the branch vertex and becomes smaller just above it. The set $(c+H_u)\times L$ is open and saturated for $q$, so its image is an open neighborhood of $[c,u]$ contained in $m(U\times V)$.

If $u=1$, both inputs are endpoints. Use a common sufficiently deep cylinder subgroup $K_N$ at both, and height intervals with lower ends above $h_N$. Their averaged addresses fill $c+K_N$ and their minimum heights include an interval $(1-\varepsilon,1]$ on which $H_v\subseteq K_N$. This again gives an open saturated tube. Hence $m$ is open everywhere. Its induced map on unordered pairs is open too: lift an open subset of $F_2(D)$ to $D^2$ and apply $m$. ◻



The use of a ternary alphabet lets the unknown digits of either address fill every branch independently of the other address. The proof does not assert that every dendrite or every finite tree admits an open mean.

#### AI Usage.

OpenAI Dot developed the prefix-tree construction, including the cylinder proof at a branching height and the separate argument for two endpoints.

#### AI Reviewers.

An independent OpenAI Dot review checked the quotient tree, the height convention at branch vertices, the two endpoint cases and the passage to unordered pairs. No proof-assistant verification is claimed.





Charatonik, Janusz J. 2003. “Selected Problems in Continuum Theory.” *Topology Proceedings* 27 (1): 51–78. <https://topology.nipissingu.ca/tp/reprints/v27/tp27107.pdf>.





Illanes, Alejandro. 2007. “Hyperspaces of Continua.” In *Open Problems in Topology II*, edited by Elliott Pearl. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50032-6>.





Illanes, Alejandro, and Likin C. Simón. 2003. “Means with Special Properties.” *Houston Journal of Mathematics* 29 (2): 313–24. <https://math.uh.edu/~hjm/Vol29-2.html>.




