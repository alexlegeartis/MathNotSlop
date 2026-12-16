# Light bounded groups without the point of continuity property (2017)

Alexey Kravatskiy · SLOP: Solving Small and Large Open Problems

## Abstract

We show that on a Banach space with separable dual and no isomorphic copy of $c_0$, every bounded group of scalar-plus-compact automorphisms has the same weak and strong operator topologies. The Argyros–Motakis space without reflexive subspaces consequently has light bounded groups but fails the point of continuity property. This answers Question 8.6 of Antunes, Ferenczi, Grivaux and Rosendal.

A subgroup of the invertible bounded linear operators on a Banach space is *light* if its weak and strong operator topologies agree. These are the topologies of pointwise weak convergence and pointwise norm convergence. A Banach space has the *point of continuity property* (PCP) if each nonempty norm-closed bounded subset has a point of continuity from the relative weak topology to the norm topology. Megrelishvili proved that PCP implies lightness of every bounded subgroup [Megrelishvili, Theorem 2.8](https://u.math.biu.ac.il/~megereli/Megrelfin.pdf#page=6). The converse was asked in [Question 8.6](https://arxiv.org/pdf/1711.03482v1#page=16). It fails.

**Theorem 1.** *Let $X$ be a real or complex Banach space with separable dual and no isomorphic copy of $c_0$. Let $G$ be a bounded subgroup of invertible operators on $X$, and suppose every $g\in G$ is of the form $\lambda I+K$ with $K$ compact. Then $G$ is light.*

## A compact-displacement sequence

**Lemma 2.** *Suppose $X$ has no isomorphic copy of $c_0$, and $H$ is a group of surjective linear isometries. If $h_n\in H$, each $h_n-I$ is compact, and $h_n^*\varphi\to\varphi$ in norm for every $\varphi\in X^*$, then $h_nx\to x$ in norm for every $x\in X$.*

*Proof.* If the conclusion fails, take a subsequence with $\|(h_n-I)x\|\geq\varepsilon>0$ for a fixed $x$. Write $A_j=h_j-I$. By Schauder’s theorem $A_j^*$ is compact, so for each fixed $j$

$$
\|A_j(h_n-I)\|=\|(h_n^*-I)A_j^*\|\longrightarrow 0.
$$

Indeed $h_n^*-I$ tends to zero pointwise in norm and is uniformly bounded, so it tends to zero uniformly on the compact closure of $A_j^*$ applied to the dual unit ball. We can therefore pass to a further subsequence, renumbering it so that

$$
\|A_j(h_n-I)\|\leq2^{-n}\qquad(j<n).
$$

Let $F=\{n_1<\cdots<n_k\}$ and $y_n=A_nx$. Expanding the product in increasing index order gives

$$
(h_{n_1}\cdots h_{n_k}-I)x
=\sum_{i=1}^k A_{n_i}h_{n_{i+1}}\cdots h_{n_k}x .
$$

Expanding each suffix minus $I$ in the same order, the difference between this expression and $\sum_{n\in F}y_n$ has norm at most

$$
\|x\|\sum_{i=1}^k\sum_{l>i} 2^{-n_l}
\leq \|x\|\sum_{n\geq1}(n-1)2^{-n}.
$$

This controls all finite subsums since every product is an isometry. In particular $\sum_n y_n$ is weakly unconditionally Cauchy: a uniform finite-subsums bound implies absolute summability after applying any functional, by separating positive and negative real and imaginary parts. Yet $\|y_n\|\geq\varepsilon$, so the series cannot converge unconditionally. The Bessaga–Pełczyński $c_0$ theorem ([Theorem 5](https://matwbn.icm.edu.pl/ksiazki/sm/sm17/sm17110.pdf)) gives a copy of $c_0$, a contradiction. ◻

## Lightness and the counterexample

*Proof of Theorem 1.* In finite dimension the topologies coincide. In infinite dimension let $\lambda(g)$ be the scalar part of $g$, which is unique because $I$ is not compact. This is a homomorphism into the nonzero scalars. Boundedness of all positive and negative powers gives $|\lambda(g)|=1$: the norm of $\lambda(g)^m I$ modulo compact operators is $|\lambda(g)|^m$ and is bounded by $\|g^m\|$. The formula for this quotient norm follows since a compact operator on an infinite-dimensional space is not bounded below.

Renorm $X$ first by $\sup_{g\in G}\|gx\|$ so that $G$ acts by isometries, and then by Lancien’s theorem ([Ferenczi–Rosendal, Theorem 4.6(b)](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=25)), obtaining a $G$-invariant equivalent norm whose dual norm is locally uniformly rotund. Neither operator topology changes.

Suppose $g_\alpha\to I$ weakly as operators. For a norm-attaining unit functional $\varphi$, choose $u$ of norm one with $\varphi(u)=1$. The dual unit vectors $\varphi$ and $g_\alpha^*\varphi$ satisfy

$$
\|\varphi+g_\alpha^*\varphi\|\geq |1+\varphi(g_\alpha u)|\longrightarrow 2 .
$$

Local uniform rotundity at $\varphi$ gives $g_\alpha^*\varphi\to\varphi$ in norm. Bishop–Phelps density of norm-attaining functionals and uniform boundedness give the same convergence for every $\varphi\in X^*$.

Suppose that $g_\alpha$ fails to converge strongly. Then for some $x$ and $\eta>0$, the condition $\|(g_\alpha-I)x\|\geq\eta$ occurs cofinally. Choose a sequence $g_n$ from those indices with $g_n^*\to I$ strongly on $X^*$, by imposing accuracy $1/n$ on the first $n$ vectors of a countable dense subset of $X^*$. We can also arrange

$$
\|g_nx-g_jx\|\geq\eta/2\qquad(j<n).
$$

For each previously chosen $g_j$, take a unit functional having absolute value at least $\eta$ on $(g_j-I)x$, and require its absolute value on $(g_n-I)x$ to be below $\eta/2$. Weak operator convergence permits all these finitely many conditions along a common tail.

Pass to a subsequence on which $\lambda(g_n)$ converges, and let

$$
b_n=g_{2n}^{-1}g_{2n+1},\qquad h_n=\lambda(b_n)^{-1}b_n .
$$

The operators $h_n$ are isometries in the enlarged group of products of $G$ and unit-modulus scalar operators, and $h_n-I$ is compact. We have $h_n^*\to I$ strongly: the adjoints of $g_n^{-1}$ converge strongly to $I$ by the isometric bound and the identity $(g_n^{-1})^*(I-g_n^*)=(g_n^{-1})^*-I$, and $\lambda(b_n)\to1$. Also $\|(b_n-I)x\|=\|g_{2n+1}x-g_{2n}x\|\geq\eta/2$, so $\|(h_n-I)x\|$ is bounded away from zero for large $n$. This contradicts Lemma 2. Thus weak operator convergence to $I$ implies strong convergence to $I$; translation gives the same assertion at every element of $G$. ◻

Let $X_{\mathrm{nr}}$ be the real space of Argyros and Motakis ([2016 preprint](https://arxiv.org/abs/1608.01962)). It has separable dual ([Proposition 4.8](https://arxiv.org/pdf/1608.01962#page=23)) and contains no isomorphic copy of $c_0$. Every bounded operator on it is scalar plus compact ([Theorem 6.10](https://arxiv.org/pdf/1608.01962#page=37)), whereas it fails PCP ([Remark 5.7](https://arxiv.org/pdf/1608.01962#page=33)). Theorem 1 applies to every bounded subgroup of its invertible operators, answering [Question 8.6](https://arxiv.org/pdf/1711.03482v1#page=16) negatively.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check references, and prepare the manuscript.

## References

M. Megrelishvili, [Operator topologies and reflexive representability](https://u.math.biu.ac.il/~megereli/Megrelfin.pdf), in *Nuclear Groups and Lie Groups*, Res. Exp. Math. **24**, Heldermann, Lemgo, 2001, 197–208.

L. Antunes, V. Ferenczi, S. Grivaux and C. Rosendal, [Light groups of isomorphisms of Banach spaces and invariant LUR renormings](https://msp.org/pjm/2019/301-1/pjm-v301-n1-p03-p.pdf#page=24), Pacific J. Math. **301** (2019), 31–54. Question 8.6 first appeared in [arXiv:1711.03482v1](https://arxiv.org/pdf/1711.03482v1#page=16) (2017).

C. Bessaga and A. Pełczyński, [On bases and unconditional convergence of series in Banach spaces](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/17/2/112315/on-bases-and-unconditional-convergence-of-series-in-banach-spaces), Studia Math. **17** (1958), 151–164.

V. Ferenczi and C. Rosendal, [On isometry groups and maximal symmetry](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=25), Duke Math. J. **162** (2013), 1771–1831. Theorem 4.6(b) reports G. Lancien’s invariant renorming theorem from [Dentability indices and locally uniformly convex renormings](https://doi.org/10.1216/rmjm/1181072581) (1993).

S. A. Argyros and P. Motakis, [The scalar-plus-compact property in spaces without reflexive subspaces](https://arxiv.org/abs/1608.01962), Trans. Amer. Math. Soc. **371** (2019), 1887–1924.
