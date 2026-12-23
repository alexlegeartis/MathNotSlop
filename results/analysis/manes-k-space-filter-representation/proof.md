# Question and answer

Manes (Manes 2010, 989, §13), Question 2, asks:

> Is $k$-spaces $\mathbf{Top}_G$ for some $G\subset F$? *[Manes, printed p. 989 (2010).](https://doi.org/10.1016/j.topol.2009.12.013)*

Here $F$ is the proper-filter functor on sets, acting by pushforward: $V\in f_*\mathcal F$ if and only if $f^{-1}(V)\in\mathcal F$. A set is $G$-open if it belongs to every filter from $G(X)$ that converges to a point of the set. In a space of $\mathbf{Top}_G$, every $G$-open set is open. Manes defines $k$-spaces by a final family of continuous maps from compact Hausdorff spaces, without requiring the target to be Hausdorff.



**Theorem 1**. *If every space in $\mathbf{Top}_G$ is a $k$-space, then every space in $\mathbf{Top}_G$ is sequential. Consequently no proper-filter subfunctor defines exactly the category of $k$-spaces.*



# Proof

For $\mathcal F\in G(X)$, make a tester $P=X\sqcup\{\infty\}$ with all points of $X$ isolated. A set containing $\infty$ is open exactly when its trace on $X$ belongs to $\mathcal F$. The set inclusion $j:X\to P$ gives $j_*\mathcal F\in G(P)$, converging to $\infty$. Every nonopen set in $P$ contains $\infty$ and fails to belong to $j_*\mathcal F$, so $P\in\mathbf{Top}_G$.

Suppose all $G$-spaces are $k$-spaces. If $A\subseteq X$ accumulates at $\infty$ in $P$, some compact Hausdorff test map has nonclosed inverse image of $A$. Thus in its compact image $C$, $A\cap C$ accumulates at $\infty$. If $A\cap C$ is finite, one singleton has $\infty$ in its closure, so its constant sequence converges to $\infty$. Otherwise choose a sequence of distinct points of $A\cap C$. The complement in $C$ of each open neighborhood of $\infty$ is compact and discrete, hence finite. The sequence therefore converges to $\infty$ in this case too.

Now let $U$ be nonopen in a $G$-space $Y$. Choose $y\in U$ and $\mathcal F\in G(Y)$ converging to $y$ with $U\notin\mathcal F$. The map from its tester to $Y$ that is the identity on the underlying set and takes $\infty$ to $y$ is continuous. Its inverse image of $Y\setminus U$ accumulates at $\infty$, because every filter member meets $Y\setminus U$. The preceding paragraph supplies a sequence from $Y\setminus U$ converging to $y$. Thus $Y$ is sequential. But the compact Hausdorff interval $[0,\omega_1]$ is not sequential: its nonclosed subset $[0,\omega_1)$ contains all its sequence limits, as every countable collection of countable ordinals is bounded below $\omega_1$.

# Related work

Manes’s Proposition 6.6 already answers the question negatively for subfunctors of ultrafilters. The proof here covers the full proper-filter formulation. Prime spaces and their coreflective hulls are classical; see Sleziak (Sleziak 2003).

# AI Usage

An OpenAI research agent derived the proper-filter prime tester and its compact-test sequential obstruction and searched the antecedents.

# AI Reviewers

An independent OpenAI research agent verified the exact question, proper-filter pushforward, tester membership, compact image argument including the non-$T_1$ case, and ordinal obstruction.





Manes, Ernie. 2010. “Monads in Topology.” *Topology and Its Applications* 157 (5): 961–89. <https://doi.org/10.1016/j.topol.2009.12.013>.





Sleziak, Martin. 2003. “Subspaces of Pseudoradial Spaces.” *Mathematica Slovaca* 53 (5): 505–14. <https://arxiv.org/abs/1108.3536>.




