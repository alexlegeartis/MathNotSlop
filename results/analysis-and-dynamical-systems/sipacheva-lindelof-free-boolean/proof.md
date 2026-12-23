# The question

Write $B(X),A(X),F(X)$ for the free Boolean, free Abelian, and free topological groups on a Tychonoff space $X$. Sipacheva (Sipacheva 2015, sec. 6, Problem 4) asks:

> *Describe spaces $X$ for which $B(X)$ is Lindelöf. Does there exist a space $X$ such that $B(X)$ is Lindelöf, but $X^2$ is not?*

Let $L(Y)$ be the least infinite cardinal $\kappa$ such that every open cover of $Y$ has a subcover of cardinality at most $\kappa$.



**Theorem 1**. *For every Tychonoff space $X$, $$L(B(X))=\sup_{n\ge1} L(X^n)=L(A(X))=L(F(X)).$$*



In particular the proposed example with a non-Lindelöf square does not exist. This also settles the Lindelöf alternative of Sipacheva’s Problem 5, but not its normality or cellularity alternatives.

# Separating the letters of a word

In $B(X)$ each element has a unique reduced support: a finite subset of $X$, added modulo two. For a finite family $J$ of continuous functions $X\to[0,1]$ and $\delta>0$, denote by $S(J,\delta)\subset X^n$ the tuples such that for every $i<j$ some $f\in J$ satisfies $|f(x_i)-f(x_j)|\ge\delta$. For $n=1$ the condition is empty.



**Lemma 1**. *$L(S(J,\delta))\le L(B(X))$.*





*Proof.* Put $K=\beta X$. The inclusion $X\to K$ induces a continuous homomorphism $i:B(X)\to B(K)$, algebraically injective by uniqueness of reduced support. We need not know whether $i$ is a topological embedding.

Extend each $f\in J$ to $K$ and impose the same separation condition on $K^n$. The resulting set $E$ is compact. Under word addition $w:K^n\to B(K)$ its image $w(E)$ is compact, hence closed. The pullback $D=i^{-1}(w(E))$ is therefore closed in $B(X)$, and its continuous image $i(D)$ has Lindelöf degree at most $L(B(X))$.

The surjection $w|_E:E\to w(E)$ is perfect, being continuous from compact to Hausdorff. It stays perfect over the subspace $i(D)$ when restricted to the full preimage. This preimage is exactly $S(J,\delta)$: all letters of an $E$-tuple are distinct, so none cancels and a word lying in $i(B(X))$ has all its letters in $X$. The subspace topology agrees with the original product topology on $S(J,\delta)$.

For a perfect surjection, the degree upstairs is at most that downstairs. Indeed cover each compact fiber by finitely many members of a given open cover upstairs; closedness of the map gives a whole inverse neighborhood covered by that finite union. Extract a subcover of the neighborhoods downstairs and take their finite covers. This proves the lemma. ◻



# Recovering every finite power



*Proof of the theorem.* Let $\kappa=L(B(X))$. The lemma for $n=1$ gives $L(X)\le\kappa$. Proceed by induction. Given an open cover $\mathcal U$ of $X^n$, its fat diagonal $\Delta$ is a finite union of copies of $X^{n-1}$, so $L(\Delta)\le\kappa$. By complete regularity there is a basis of rectangles whose coordinate sets have the form $\{f>0\}$ for continuous $f:X\to[0,1]$. Choose at most $\kappa$ such rectangles covering $\Delta$, each inside a member of $\mathcal U$. Let $G$ collect the at most $\kappa$ coordinate functions they use, and set $q(x)=(f(x))_{f\in G}$.

If two coordinates of a tuple have the same $q$-image, replace one by the other. The new tuple is on $\Delta$ and hence in a chosen rectangle. Membership in that rectangle depends only on the $q$-images, so it already contained the old tuple. Otherwise, separate each coordinate pair by choosing one function from $G$. These finitely many functions form a set $J$, and the tuple belongs to $S(J,1/k)$ for some positive integer $k$.

There are at most $\kappa$ possible pairs $(J,k)$. Each corresponding stratum can be covered by at most $\kappa$ members of $\mathcal U$ by the lemma. These together with one cover member for each original rectangle give $L(X^n)\le\kappa$.

For the converse bound, each of the three free groups is a countable union of continuous word images of finite powers and the identity; for the non-Boolean groups include the finitely many sign patterns at each length. Finally $F(X)$ and $A(X)$ each map continuously onto $B(X)$. Combining the bounds gives all equalities. ◻



# Related work and scope

For $F(X)$ and $A(X)$ the classical closed embeddings of finite powers already give the converse; see (Smith Thomas 1974; Sipacheva 2015). Sipacheva emphasizes that the corresponding embedding assertion is not known in the Boolean case. We do not prove or assume it. The forward Lindelöf implication by word images is standard, and is also recorded in the Topology by Example formalization (Topology by Example, n.d.); our argument for the converse is not a formal proof in Lean.

# AI Usage

OpenAI Dot developed the separated-word compactification and the fat-diagonal covering argument, and checked the coverage of the original questions.

# AI Reviewers

A separate OpenAI Dot review checked the source question, the perfect preimage with no cancellation, and the coordinate-identification induction. No human or proof-assistant verification is claimed.





Sipacheva, Ol’ga V. 2015. “Free Boolean Topological Groups.” *Axioms* 4: 492–517. <https://doi.org/10.3390/axioms4040492>.





Smith Thomas, Barbara V. 1974. “Free Topological Groups.” *General Topology and Its Applications* 4. <https://doi.org/10.1016/0016-660X(74)90005-1>.





Topology by Example. n.d. “Free Boolean Groups: Transfer.” <https://topologybyexample.com/lean/OpenProblems/Solutions/FreeBoolean/Transfer.html>.




