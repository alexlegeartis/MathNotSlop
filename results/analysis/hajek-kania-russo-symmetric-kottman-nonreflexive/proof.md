# The question

Hájek, Kania, and Russo ask in [Problem 5.9, p. 3166](https://arxiv.org/pdf/1711.05149#page=19) of their journal paper (Hájek, Kania, and Russo 2018): “Is there a constant $c>1$ such that for every non-reflexive Banach space $X$ one has $K^s(X)\ge c$?” This is Problem 5.8 in the [November 2017 preprint](https://arxiv.org/pdf/1711.05149v1#page=16).

Let $K(X)$ be the supremum of the separations of infinite sequences in the closed unit ball. Let $K^s(X)$ be the corresponding supremum when both $\|x_j-x_k\|$ and $\|x_j+x_k\|$ must be at least the stated separation for distinct indices. We prove $K^s(X)\ge\sqrt{K(X)}$. Kryczka and Prus (Kryczka and Prus 2001) proved $K(X)\ge 4^{1/5}$ for nonreflexive $X$, so $c=4^{1/10}$ answers the question. We do not claim this is optimal.

# Proof

The two constants and reflexivity are unchanged on passing to the underlying real space, so we work over the reals. If $X$ contains $\ell_1$ isomorphically, James’s nondistortion theorem (Russo 2019, sec. 1) gives copies with distortion arbitrarily close to one. The unit vector basis of $\ell_1$ has separation two with either sign, so $K^s(X)=K(X)=2$.

Suppose $X$ does not contain $\ell_1$. Choose $1<s<\sqrt{K(X)}$; this interval is nonempty by Elton–Odell (Elton and Odell 1981). Let $(x_j)$ be a sequence in the unit ball with $\|x_j-x_k\|\ge a$ for distinct indices, where $a>s^2$. By Ramsey’s theorem, pass to an infinite subsequence on which either all pair sums have norm at least $s$, or all have norm less than $s$. The first case already gives symmetric separation $s$. In the second case, Rosenthal’s theorem (Rosenthal 1974) gives a weakly Cauchy subsequence. Write $z\in X^{**}$ for its weak-star limit, given by evaluation limits on $X^*$.

Since the difference of two vectors $x_j+z$ and $x_k+z$ has norm at least $a$, some anchor $x_i$ satisfies $\|x_i+z\|\ge a/2>s^2/2$. Choose $f\in B_{X^*}$ with $(x_i+z)(f)>s^2/2$. On a tail, $f(x_i+x_j)>s^2/2$. The vectors $y_j=(x_i+x_j)/s$, with $j$ in this tail and different from $i$, belong to the unit ball. For distinct $j,k$ there, $$\|y_j-y_k\|\ge a/s>s,\qquad
 \|y_j+y_k\|\ge \frac{f(x_i+x_j)+f(x_i+x_k)}{s}>s.$$ Let $s$ tend to $\sqrt{K(X)}$.

The unit ball and unit sphere give the same supremum for separations above one, with either sign. Indeed, writing $x=au,\ y=bv$ with $1\ge a\ge b>0$ and $u,v$ unit, we have $\|x\pm y\|\le a-b+b\|u\pm v\|$. If the left side exceeds one, then $\|u\pm v\|>1$, and the right side is at most $\|u\pm v\|$.

# Related work

Russo (Russo 2019, Proposition 2.1) proved a square-root conversion for weakly null witnesses and obtained the comparison with $K(X)$ in specific classes (Corollaries 2.2–2.3). He also resolved the nonuniform symmetric Elton–Odell question. The bidual anchor applies to weakly Cauchy witnesses without assuming they converge weakly or vanish.

# AI Usage

An OpenAI research agent derived the bidual anchor argument and checked the problem statement against the preprint and journal versions.

# AI Reviewers

A separate OpenAI research agent independently checked the full argument, including Ramsey thinning, the evaluation at the bidual anchor, James nondistortion, and the original scope.





Elton, John, and Edward Odell. 1981. “The Unit Ball of Every Infinite-Dimensional Normed Linear Space Contains a $(1+\varepsilon)$-Separated Sequence.” *Colloquium Mathematicum* 44: 245–51.





Hájek, Petr, Tomasz Kania, and Tommaso Russo. 2018. “Symmetrically Separated Sequences in the Unit Sphere of a Banach Space.” *Journal of Functional Analysis* 275: 3148–68. <https://doi.org/10.1016/j.jfa.2018.01.008>.





Kryczka, Andrzej, and Stanisław Prus. 2001. “Separated Sequences in Nonreflexive Banach Spaces.” *Proceedings of the American Mathematical Society* 129: 155–63. <https://doi.org/10.1090/S0002-9939-00-05495-2>.





Rosenthal, Haskell P. 1974. “A Characterization of Banach Spaces Containing $\ell^1$.” *Proceedings of the National Academy of Sciences* 71: 2411–13. <https://doi.org/10.1073/pnas.71.6.2411>.





Russo, Tommaso. 2019. “A Note on Symmetric Separation in Banach Spaces.”




