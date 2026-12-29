# Compact and zero-dimensional factors in free topological groups over compact metrizable spaces (2015)

Alexey Kravatskiy

## The question

Arhangel'skii and van Mill ([2015, Problem 4.24, p. 12](https://staff.science.uva.nl/j.vanmill/papers/papers2015/1-s2.0-S016686411400340X-main.pdf#page=8)) ask whether the Markov free topological group of a compact (metrizable) space admits a factorization into a compact subset and a zero-dimensional subset. We answer the expressly mentioned metrizable case. Here zero-dimensional means having a base of clopen sets, as in the original article. The compact nonmetrizable case is not settled by our argument.

**Theorem.** For every compact metrizable space $X$, the Markov free topological group $F(X)$ admits a compact subset $K$ and a zero-dimensional $\sigma$-compact subspace $Y$ such that $F(X)=KY$. The elements of $K$ have reduced word length at most two.

## Compact families of reduced words

We use that the underlying abstract group of $F(X)$ is free on $X$, that $X$ is embedded in $F(X)$, and that $F(X)$ is a Hausdorff topological group.

If $X$ is countable, then $F(X)$ is countable. A countable Tychonoff space $Z$ is zero-dimensional: for $z\in U$ with $U$ open, choose a continuous $g:Z\to[0,1]$ satisfying $g(z)=0$ and $g=1$ off $U$. Choose $s\in(0,1)\setminus g(Z)$. Then $g^{-1}([0,s))$ is a clopen neighborhood of $z$ contained in $U$. Thus $K=\{e\}$ and $Y=F(X)$ work, including the case $X=\varnothing$.

Suppose henceforth that $X$ is uncountable. It contains a homeomorphic copy $C$ of the Cantor set. Fix distinct generators $a,b\in X$ and let
$$
K=aC\cup bC.
$$
This is compact, and its words have length two. Fix a compatible metric $d$ on $X$.

Every nonidentity element of $F(X)$ has a unique reduced form
$$
w=x_1^{\varepsilon_1}\cdots x_n^{\varepsilon_n},
\qquad \varepsilon_i\in\{-1,1\}.
$$
In particular $x_i\ne x_{i+1}$ whenever $\varepsilon_i=-\varepsilon_{i+1}$. For a positive integer $n$, a sign vector $\varepsilon$, a positive integer $j$ and $t\in\{a,b\}$, let $D_{n,\varepsilon,j,t}\subseteq X^n$ be the set of tuples satisfying
$$
d(x_i,x_{i+1})\ge 1/j
\quad\text{whenever }\varepsilon_i=-\varepsilon_{i+1},
$$
and, if $\varepsilon_1=1$, also $d(x_1,t)\ge1/j$. These are compact metrizable spaces. Their images $E_{n,\varepsilon,j,t}$ under the word map are compact, and each consists entirely of reduced words $w$ of length $n$ such that $t^{-1}w$ has no cancellation at its first two letters.

These countably many images cover the nonidentity elements: for each word choose $t$ different from its first generator if the first sign is positive, and then choose $j$ large enough for all the finitely many distance restrictions. Include one more family $E_0=\{e\}$ with marker $t=a$.

Every nonempty compact metrizable space is a continuous image of the Cantor set. For each nonempty $D_{n,\varepsilon,j,t}$, compose such a surjection from $C$ with its word map. This yields a continuous surjection $h:C\to E_{n,\varepsilon,j,t}$, with marker $t$. For $E_0$, take $h$ constant equal to $e$.

## A zero-dimensional factor

For each of these maps define the compact subspace
$$
Y_h=\{c^{-1}t^{-1}h(c):c\in C\}.
$$
The map defining $Y_h$ is continuous and injective. The first two letters $c^{-1},t^{-1}$ are negative and cannot cancel; by construction neither can the second letter cancel with the first letter of $h(c)$. Thus the reduced word begins with $c^{-1}$, so uniqueness of reduced words determines $c$. The argument includes the identity family. Compactness of $C$ and the Hausdorff property of $F(X)$ imply that $Y_h$ is homeomorphic to $C$.

For every $w$ in the image of $h$, choose $c\in C$ satisfying $h(c)=w$. Then
$$
w=(tc)(c^{-1}t^{-1}h(c))\in K Y_h .
$$
Consequently the countable union $Y=\bigcup_hY_h$ is $\sigma$-compact and satisfies $F(X)=KY$.

It remains to show that $Y$ is zero-dimensional. Each of the compact zero-dimensional subspaces $Y_h$ is closed in $Y$. The latter space is Tychonoff and Lindelöf and hence normal. The Countable Closed Sum Theorem (Engelking, *Theory of Dimensions Finite and Infinite*, Theorem 3.1.8, 1995), used also in the proof of Theorem 4.5 in ([Arhangel'skii and van Mill, 2015, p. 10](https://staff.science.uva.nl/j.vanmill/papers/papers2015/1-s2.0-S016686411400340X-main.pdf#page=6)), gives $\dim Y=0$. For completeness, we supply a direct argument establishing a clopen base.

Write $Y=\bigcup_{n\ge1}Y_n$, where $Y_n$ are nonempty compact zero-dimensional subspaces (repetitions are permitted). Fix $y\in U$ open in $Y$ and choose a continuous $g_0:Y\to[0,1]$ satisfying $g_0(y)=0$ and $g_0=1$ off $U$. Choose $0<\delta_1\le1/16$. Inductively suppose $g_{n-1}$ and $\delta_n$ have been chosen. A finite clopen partition of $Y_n$ can be chosen so that the oscillation of $g_{n-1}$ is less than $\delta_n/2$ on each cell. Choose a constant other than $1/2$ within $\delta_n/2$ of some value of $g_{n-1}$ on that cell. The resulting continuous finite-valued function $h_n$ avoids $1/2$ and differs from $g_{n-1}|_{Y_n}$ by less than $\delta_n$.

By the Tietze extension theorem, the correction $h_n-g_{n-1}|_{Y_n}$ extends continuously to $Y$ with absolute value at most $\delta_n$. Add it to $g_{n-1}$ to obtain $g_n$. Put
$$
m_n=\min_{z\in Y_n}|g_n(z)-1/2|>0
$$
and choose $0<\delta_{n+1}\le\min(\delta_n/2,m_n/4)$. Then $g_n$ converges uniformly to a continuous real-valued function $g$. We have $\|g-g_0\|_\infty\le2\delta_1\le1/8$, and on $Y_n$ the total change after stage $n$ is at most $2\delta_{n+1}\le m_n/2$. Therefore $g$ avoids $1/2$ at every point of $Y$. The set $g^{-1}((-\infty,1/2))$ is clopen, contains $y$ and is contained in $U$. This completes the proof.

## Relation to earlier work

Uspenskii ([1990, Theorem 4, pp. 567–568](https://doi.org/10.1070/SM1990v067n02ABEH002098)) proves that for a dyadic compact space $X$ the group $F(X)$ has a dense zero-dimensional $\sigma$-compact subspace. He takes a continuous surjection from a Cantor cube onto $X$, and the subgroup generated by the image of the finite-support subspace of that cube. This gives density, rather than a factorization covering every word with one compact factor. Our construction uses a fixed two-letter marker and a separate continuous parametrization for every compact reduced-word family to obtain the exact factorization.

The study of compact factors and cross-complementary subsets in topological groups goes back to Arhangel'skii ([2003](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0304/arhange.pdf)). The survey ([Arhangel'skii and van Mill, 2018](https://doi.org/10.1016/j.indag.2016.11.024)) discusses related dimension questions. Neither the general compact version of Problem 4.24 nor Problems 4.23 and 4.25 are claimed here.

## AI Usage
The research and preparation of this note were led by OpenAI Dot.
## AI Reviewers
An independent OpenAI Dot agent checked the original metrizable formulation, the reduced-word construction, the clopen-base argument and the distinction from Uspenskii's earlier result.
