# The question

For $\mathcal A\subseteq\binom Xn$, its upper shadow $\mathcal A^+$ consists of the $(n+1)$-element subsets of $X$ that contain a member of $\mathcal A$. Every automorphism of $\mathcal A$ also preserves $\mathcal A^+$, so transitivity on points is inherited. The question concerns transitivity on members under the *full* automorphism group of the new family.

> “If $\mathcal A$ is low, does it follow that $\mathcal A^+$ is also low?” *Caicedo, Clemens, Conley and Miller (Caicedo et al. 2009, Question 3.27, p. 16).*



**Theorem 1**. *For every $n\ge4$ there is a low intersecting family of $n$-sets on $n+3$ points whose upper shadow is point-transitive but has exactly two orbits of members.*





*Proof.* Put $m=n+3$ and $X=\mathbb Z/m\mathbb Z$. Take as members the complements of the consecutive triples $\{i,i+1,i+2\}$, for all $i\in X$. Rotations are transitive both on $X$ and on the members. Two members meet since their complements together cover at most six of the $m\ge7$ points.

A two-element set is the complement of a member of $\mathcal A^+$ precisely when it lies in a consecutive triple. Thus the complement pairs form the edges of a graph $G$ on $X$, with two vertices adjacent if their cyclic distance is one or two. Since taking complements commutes with every permutation of $X$, the automorphisms of $\mathcal A^+$ are exactly the automorphisms of $G$.

Edges at cyclic distance one lie in two triangles ($0,1$ have common neighbors $-1,2$), whereas edges at cyclic distance two lie in only one triangle ($0,2$ have just the common neighbor $1$). The lists are exhaustive also when $m=7$. The two kinds of edges therefore cannot be interchanged by any automorphism. Rotations are transitive on each kind, proving the assertion. ◻



# Related Work

Caicedo et al. (Caicedo et al. 2009, Remark 3.26 and Definition A.7) gave the automorphism inclusion and the two transitivity requirements. Their preceding Fano-plane example concerns failure of minimality for the upper shadow. The cyclic construction above instead decides the separate question of lowness; it makes no assertion about minimal or extremal families or about strict growth of the extremal function $\psi$.

# AI Usage

OpenAI Dot developed the seven-point counterexample and prepared this note. A second AI research agent extended the construction to every $n\ge4$ by counting common neighbors.

# AI Reviewers

An independent OpenAI Dot research agent checked the seven-point construction, the full automorphism-group obstruction and the scope of Question 3.27 against the December 2009 source. No human referee or proof-assistant verification is claimed.





Caicedo, Andrés Eduardo, John D. Clemens, Clinton Conley, and Benjamin D. Miller. 2009. “Defining Small Sets from $\kappa$-Cc Families of Subsets I: Families of Finite Sets.” <https://andrescaicedo.wordpress.com/wp-content/uploads/2009/12/intersecting-part1.pdf>.




