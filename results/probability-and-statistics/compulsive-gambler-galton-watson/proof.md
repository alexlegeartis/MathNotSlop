# Compulsive gambler fortunes on Galton–Watson trees (2014)

## Original question

Start each vertex with one unit of money. Each edge has one independent uniform meeting time in \([0,1]\). If both endpoints have money at the meeting, the winner is picked with probability proportional to their current fortune and takes all the money of the other player. Bankruptcy is permanent. This is equivalent to independent rate-one exponential first meetings with the time change \(s\mapsto1-e^{-s}\).

Aldous, Lanoue and Salez derive a two-variable equation for the annealed generating function of the root fortune on a Galton–Watson tree and state:

> Extracting useful information from this equation for a general distribution \(\{\pi_n:n\ge0\}\) remains an open problem.

[2014 preprint, p. 17 below (24)](https://arxiv.org/pdf/1406.1214v1#page=17); [2015 journal version, §3.2, p. 15 below (3.10)](https://www.stat.berkeley.edu/~aldous/Papers/me141.pdf#page=15). Here \(\pi\) is the offspring distribution, the law of the number of children. The authors solved the equation explicitly when \(\pi\) is Poisson. Our answer covers every offspring law.

## The root fortune

**Theorem.** Let \(F(x)=\sum_{n\ge0}\pi_n x^n\). Couple the games in all depth truncations of the same tree using the same edge clocks and token ranks. The root trajectories are almost surely eventually identical on \([0,1]\). For the resulting root fortune \(Z_t\), with \(0\le z,t\le1\) and \(0^0=1\),
\[
 1-\mathbb E z^{Z_t}=(1-z)u'(t(1-z)),
 \tag{1}
\]
where \(u\) is the unique solution in \(0\le u(s)\le s\) of
\[
 (s u'(s))'=F(1-u(s)),\qquad u(0)=0,\quad u'(0)=1.
 \tag{2}
\]
In particular \(\mathbb P(Z_t>0)=u'(t)\) and \(\mathbb E Z_t=1\). No moment assumption on \(\pi\) is required.

## Scalar recursion and uniqueness

In the [original token construction, §2.4](https://www.stat.berkeley.edu/~aldous/Papers/me141.pdf#page=7), each vertex's original token has an independent uniform rank. Of two solvent vertices, the one with the smaller rank wins. It keeps its original token as its lowest-ranked one. On finite trees the resulting token counts have the stipulated fortune law.

Before a vertex meets its parent, its descendant subtree evolves in isolation. A vertex of rank \(r\) is solvent at time \(t\) in that subtree if and only if it has no child with lower rank which is solvent just before a meeting with the vertex by \(t\). Hence, conditional on its own rank \(r\), survival in a depth-\(h\) tree has probability \(q_h(rt)\), with \(q_0(s)=1\). Indeed, each child is a threat with probability
\[
\int_0^r\!\int_0^t q_{h-1}(xv)\,dv\,dx
=\int_0^{rt}\log(rt/a)\,q_{h-1}(a)\,da .
\]
This is zero if \(rt=0\). Independence across the children gives the recursion. Define \(Kf(s)=\int_0^s\log(s/a)f(a)\,da\) for \(s>0\) and \(Kf(0)=0\), and set \(u_h=Kq_h\). Then \(u_0(s)=s\) and
\[
u_{h+1}=K F(1-u_h),\qquad
u'_{h+1}(s)=\frac1s\int_0^s F(1-u_h(a))\,da,
\tag{3}
\]
with derivative one at zero.

For finite depth, the [original generating-function recursion, Lemma 3.3](https://www.stat.berkeley.edu/~aldous/Papers/me141.pdf#page=13), averaged over offspring, gives
\[
1-\mathbb E z^{Z^{(h)}_t}=(1-z)u'_h(t(1-z)).
\tag{4}
\]
The case \(h=0\) is \(1-z\). For the induction, the inner time integral of \((1-\xi)u'_{h-1}(v(1-\xi))\) is \(u_{h-1}(t(1-\xi))\). In the outer integral substitute \(a=t(1-\xi)\), obtaining (3) and (4).

The operator \(K F(1-\cdot)\) reverses order and preserves \(0\le u(s)\le s\). Starting at \(u_0(s)=s\), the even iterates decrease and the odd iterates increase, and all are 1-Lipschitz. By dominated convergence the limits \(u^+\ge u^-\) obey the crossed integral equations. Both are increasing and at least \(sF(1-s)\). Choose \(b>0\) small so that \(F(1-b)>1/2\) and \(\eta=2[1-F(1-b/2)]<1\). On \(0<a\le b\) both functions are at least \(a/2\). Convexity yields \(aF'(1-a/2)\le 2[1-F(1-a/2)]\le\eta\). Hence, with \(D=\sup_{0<s\le b}|u^+(s)-u^-(s)|/s\), subtracting the crossed equations gives difference at most \(\eta D(K1)(s)=\eta Ds\), so \(D=0\). On \([b,1]\), \(F'\) is bounded at all arguments used and \(\log(s/a)\le\log(1/b)\) for \(b\le a\le s\le1\). Gronwall gives equality on this interval too. Any solution with \(0\le u(s)\le s\) is bracketed by the iterates, which proves uniqueness. Differentiating gives (2); integrating that equation with its initial slope gives the converse.

The parity bounds in (3) bracket \(u'\) with order reversed. The scalar integrals therefore give certified approximations: if the offspring probabilities come with a tail bound, \(F\) can be uniformly approximated by a polynomial, and the logarithmic endpoint in \(K\) has an explicitly integrable bound. If \(m=F'(1^-)<\infty\), \(F\) is \(m\)-Lipschitz and \(K(a^k)(s)=s^{k+1}/(k+1)^2\). Induction from \(|u_0-u|\le s\) gives \(|u_h(s)-u(s)|\le m^h s^{h+1}/((h+1)!)^2\). The derivative in (3) then gives
\[
|u'_h(s)-u'(s)|\le \frac{m^h s^h}{h!(h+1)!},
\]
with bound one at \(h=0\).

## Almost-sure stabilization

The Boolean survival rule also reverses order pathwise. At each fixed test time and vertex in an isolated descendant subtree, the even-depth indicators decrease and the odd-depth indicators increase. Their expectations have the same limit by the scalar recursion. Thus the limits agree almost surely and the indicators are eventually constant. This applies at each vertex's meeting time with its parent, since that clock is independent of the subtree and its internal labels. There are only countably many vertices, so take these survival decisions simultaneously.

Fix a deterministic test time \(t\) for the root. If eventually bankrupt at \(t\), its fortune stabilizes at zero. Otherwise consider its cluster of token origins. Starting at the root, include a child precisely when its rank is larger, its edge clock precedes the reporting time for the parent, and it survives to that edge clock within its descendant tree. The reporting time is \(t\) at the root and the meeting time with its parent at every other included vertex. This is exactly the finite-tree token accounting when the root survives. Every finite part of the limiting cluster appears in all sufficiently deep truncations. The finite-tree mean fortune is one by fairness, so Fatou rules out an infinite cluster: it would make \(\liminf_h Z^{(h)}_t\) infinite. The finite cluster and its outer boundary have only finitely many decisions, which all stabilize. Thus the full fortune at \(t\) stabilizes.

At each of the root's finitely many child meetings, the child's full subtree fortune immediately before that meeting also stabilizes, by the fixed-time result and independence of the incoming clock. These fortunes, the root's meeting times and the ranks determine the root's entire trajectory, proving simultaneous stabilization. Passing to the limit in (4) gives (1); letting \(z\uparrow1\) then gives unit mean by monotone convergence and \(u'(0)=1\).

## When the positive fortune is geometric

The one-time root law at any fixed \(t>0\) identifies the offspring distribution: (1) gives \(u'\) on \((0,t)\), then (2) recovers \(F\) on an interval because \(u'(0)=1\). Analyticity of the pgf on \((0,1)\) determines it everywhere. This is identifiability, not numerical stability of the inverse. If the conditional positive fortune is geometric of parameter \(p\), unit mean requires survival probability \(p\). Poisson offspring of mean \(2(1-p)/(pt)\) produces exactly that distribution by [the original §3.3](https://www.stat.berkeley.edu/~aldous/Papers/me141.pdf#page=15). Identifiability forces the offspring to be Poisson, including mean zero when \(p=1\).

## Related Work

[Salez's 22 August 2012 working note, §5](https://www.stat.berkeley.edu/~aldous/Papers/salez-cg.pdf#page=6), already gives the two-variable recursion and the Poisson formula. [Aldous, Lanoue and Salez, §§3.2–3.4](https://doi.org/10.1214/EJP.v20-3582), give the regular-tree asymptotic, the explicit Poisson law and a sufficient path-growth condition for locality. We use their token construction and finite-tree recursion. The new conclusions concern the general annealed one-time law and depth-truncation stabilization on Galton–Watson trees. They do not give a closed joint trajectory law or a local weak convergence theorem for arbitrary graphs. A targeted search through December 2026, including arXiv and public AI-assisted mathematical repositories, found no later statement of the same general result.

## AI Usage

OpenAI Dot developed the scalar recursion, the alternating bounds and the no-moment stabilization proof. It checked the time convention and original scope, and drafted the argument.

## AI Reviewers

A separate OpenAI research agent checked the scalar uniqueness and error bounds, the passage from survival indicators to full fortunes, and the geometric characterization.
