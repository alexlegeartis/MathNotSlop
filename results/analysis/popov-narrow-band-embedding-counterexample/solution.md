# Regular operators not bounded below on any band (2008)

Alexey Kravatskiy

Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

An injective positive lattice homomorphism on a separable reflexive atomless Banach lattice can have dense range, fail to be narrow, and fail to be bounded below on every nonzero band. This gives a negative answer to Maslyuchenko, Mykhaylyuk, and Popov's Problem 12.4, first published in 2008 and restated as Problem 7.32 in Popov's 2011 survey.

## Original question

A bounded operator \(T\) on an atomless Banach lattice \(E\) is **narrow** if for every \(u\in E_+\) and every \(\varepsilon>0\) there is a \(v\in E\) with \(|v|=u\) and \(\|Tv\|<\varepsilon\). An operator is **regular** if it is a difference of two positive operators. For a regular operator on an order-continuous Banach lattice, [Maslyuchenko, Mykhaylyuk, and Popov](https://doi.org/10.1007/s11117-008-2193-z) asked whether narrowness is characterized by failure of a lower norm bound on every nonzero band (Problem 12.4, p. 493; online 24 November 2008, print 2009). [Popov's 2011 restatement, Problem 7.32, p. 321](https://www.impan.pl/shop/publication/transaction/download/product/86683?download.pdf=#page=23) reads:

> Is \(T\) narrow if and only if for each band \(F\subseteq E\) the restriction \(T|_F\) is not an isomorphic embedding?

Only nonzero bands are relevant: an isomorphic embedding on \(F\) means a bound \(\|Tx\|\ge c\|x\|\) for all \(x\in F\), with \(c>0\). Since a band is an order ideal, all \(v\) with \(|v|=u\in F_+\) lie in \(F\). Taking \(u\ne0\) and using \(\|v\|=\|u\|\) shows that the lower bound is incompatible with narrowness. We disprove the converse.

## The counterexample

**Theorem.** There is an atomless, order-complete, order-continuous, separable reflexive Banach lattice \(E\) and an injective positive lattice homomorphism \(S:E\to E\) of norm one with dense range such that \(S\) is not narrow and is not bounded below on any nonzero order ideal of \(E\).

**Proof.** Write \(\lambda\) for Lebesgue measure on \([0,1]\). For \(n\in\mathbb Z\), set \(p_n=2+(1+2^n)^{-1}\), so \(2<p_{n+1}<p_n<3\). Take
\[
E=\left(\bigoplus_{n\in\mathbb Z}L^{p_n}([0,1],\lambda)\right)_{\ell_2},
\qquad
\|(f_n)_n\|_E^2=\sum_{n\in\mathbb Z}\|f_n\|_{p_n}^2
\]
with coordinatewise lattice operations. This is separable and reflexive, as a countable \(\ell_2\)-sum of separable reflexive spaces. It is atomless because a nonzero positive coordinate can be split on its support. Suprema of nonempty sets bounded above are taken coordinatewise. After translating such a set by one of its members, its coordinatewise supremum is nonnegative and dominated by an element of \(E\), so it belongs to \(E\). For a net \(0\le x_\alpha\downarrow0\), each coordinate decreases to zero in its \(L^{p_n}\). Beyond any fixed \(\alpha_0\), the coordinate norms are bounded by the square-summable sequence \((\|x_{\alpha_0,n}\|_{p_n})_n\). A finite set of coordinates tends to zero by the order continuity of \(L^{p_n}\); the complement is uniformly small. This gives \(\|x_\alpha\|_E\to0\).

Define \((Sf)_{n+1}=f_n\) by the inclusions \(L^{p_n}\hookrightarrow L^{p_{n+1}}\). Each inclusion is contractive because \(\lambda([0,1])=1\). Consequently \(S\) is a contraction, and its coordinate formula gives \(|Sf|=S|f|\) and injectivity. The range contains every tuple supported on finitely many coordinates with bounded coordinate functions: each such tuple has a predecessor with finitely many bounded coordinates. These tuples are dense in \(E\). If \(e_k g\) denotes the sequence with \(g\) in coordinate \(k\) and zeros elsewhere, then \(\|S(e_0\mathbf 1)\|_E=\|e_0\mathbf 1\|_E=1\), so \(\|S\|=1\). In fact, for every \(0<u\in E\),
\[
\|Sv\|_E=\|Su\|_E>0\qquad (|v|=u).
\]
In particular \(S\) is not narrow.

Let \(I\) be a nonzero order ideal and choose \(f\in I\) with \(f_k\ne0\) for some \(k\). There is \(a>0\) with \(\lambda(A)>0\) for \(A=\{|f_k|\ge a\}\). Choose measurable \(B_j\subset A\) with \(0<\lambda(B_j)\to0\). By solidity, \(e_k\mathbf 1_{B_j}\in I\) since \(0\le e_k\mathbf 1_{B_j}\le a^{-1}|f|\). Thus \(u_j=\lambda(B_j)^{-1/p_k}e_k\mathbf 1_{B_j}\in I\) has norm one, whereas
\[
\|Su_j\|_E=\lambda(B_j)^{1/p_{k+1}-1/p_k}\longrightarrow0.
\]
Every nonzero band is such an ideal. \(\square\)

## Related work

The original sources record Rosenthal's affirmative \(L^1\) result and a nonregular counterexample on a single \(L^p\), \(p>2\), using \(L^p\hookrightarrow L^2\) followed by an isomorphic embedding back into \(L^p\). [Randrianantoanina, Theorem 2.1](https://arxiv.org/pdf/1604.02710v1#page=6) (2016 preprint, 2017 publication) later proved the affirmative analogue for all bounded operators on \(L^2\). The positive counterexample here acts on a direct sum, not a single classical \(L^p\).

[Mykhaylyuk, Popov, Randrianantoanina, and Schechtman](https://arxiv.org/pdf/1211.4854v1#page=5) already identified the underlying inclusion \(L^p\hookrightarrow L^r\) for \(1\le r<p<\infty\) as somewhat narrow but not narrow (§2, after Definition 2.1, 2012 preprint; [journal version](https://doi.org/10.1007/s11856-014-0012-8)). The negative answer also follows from this inclusion by using \((f,g)\mapsto(0,f)\) on \(L^p\oplus L^r\). Unlike that two-summand map, the bilateral shift is injective and has dense range. [Krasikova, Popov, and Randrianantoanina, Theorem 4.2 and Corollary 4.3](https://arxiv.org/pdf/2611.08960v1#page=8) (2026) give sufficient conditions for narrowness between distinct Köthe–Banach spaces, including maps with smaller source exponents than target exponents. Their normalized indicator-ratio hypothesis (3.1) cannot hold with identical source and target on the same measure space: using the same measurable set in both norms always gives ratio one.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) assisted with the shift construction, its proof, and comparison with the cited literature.

## AI Reviewers

A separate OpenAI Dot pass (GPT-6.3 Astra, Max reasoning) checked the original shift argument, the definition of narrowness, and its application to the published question.
