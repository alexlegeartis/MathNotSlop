# Holomorphic maps onto a Multibrot set (Ghioca–Krieger–Nguyen, 2014)

Alexey Kravatskiy  
Assisted by OpenAI Dot

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

## Original Question

For an integer \(d\geq2\), define the Multibrot set
\[
  M_d=\{c\in\mathbb C:\ (f_c^n(0))_{n\geq0}\ \text{is bounded}\},
  \qquad f_c(z)=z^d+c .
\]
In [Theorem 4.1 of their 2014 preprint](https://arxiv.org/pdf/1404.6011v1#page=11), Ghioca, Krieger, and Nguyen ruled out \(h^{-1}(M_d)=M_d\) for polynomials of degree at least two. They then asked what remains true if only the forward image is prescribed. For a polynomial \(h\) satisfying \(h(M_d)=M_d\):

> Is it true that \(h(z)\) must be a linear polynomial of the form \(\xi z\) for some \((d-1)\)-st root of unity \(\xi\)?

This is [Question 4.2, p. 11, of the April 2014 preprint](https://arxiv.org/pdf/1404.6011v1#page=11), and [Question 4.1, p. 11, of the revised manuscript](https://personal.math.ubc.ca/~dghioca/papers/pcf_revision-2.pdf#page=11).

**Theorem.** Let \(U\subset\mathbb C\) be a connected open neighborhood of \(M_d\). If \(h:U\to\mathbb C\) is holomorphic and \(h(M_d)=M_d\), then \(h(z)=\zeta z\) on \(U\), for some \(\zeta^{d-1}=1\). Every such rotation preserves \(M_d\).

The proof gives a stronger conclusion: if \(h(M_d)\subset M_d\) and \(h(M_d)\cap\partial M_d\) has nonempty interior relative to \(\partial M_d\), then the same classification holds.

## Proof

Write \(K=M_d\). We use two facts about the parameter plane. First, by Schleicher’s [Theorem 6.4 and its proof](https://arxiv.org/pdf/math/9902155v1#page=21), a Misiurewicz parameter can be separated from any other point of \(K\) by a pair of rational parameter rays landing together, with the rays and their landing point avoiding the two parameters. Second, Luo’s [Theorem 1.1 and Remark 1.2](https://arxiv.org/pdf/1808.10408v1#page=1) give local conformal rigidity of the boundary. The form for general \(d\) is stated explicitly in [Luo’s research prospectus, p. 2](https://people.math.harvard.edu/~yusheng/Others/Research%20Statement.pdf#page=2): a biholomorphism between open sets that carries a nonempty portion of \(\partial M_d\) onto the portion in its image is a restriction of a rotation \(z\mapsto\zeta z\), \(\zeta^{d-1}=1\).

### An inverse branch carrying boundary points to boundary points

Let \(B\) be a nonempty relatively open subset of \(\partial K\) contained in \(h(K)\). The boundary has no isolated points: a punctured disk containing no boundary would be either wholly inside \(K\) or wholly outside it, and the latter would isolate a point of the nontrivial connected set \(K\). Thus \(h\) is nonconstant. Its critical set meets \(K\) in finitely many points. Choose \(y_0\in B\) that is not the image of any of them.

There are finitely many preimages of \(y_0\) in \(K\), all regular. Take disjoint inverse charts about them. The image of what remains of \(K\) after removing those charts is a compact set missing \(y_0\). Thus there is a disk \(D\) about \(y_0\), with \(D\cap\partial K\subset B\), on which finitely many holomorphic inverse branches \(\psi_i:D\to U\) account for every preimage in \(K\).

The open mapping theorem gives \(h(\operatorname{int}K)\subset\operatorname{int}K\). Therefore the relatively closed sets
\[
  \{y\in D\cap\partial K:\ \psi_i(y)\in\partial K\}
\]
cover \(D\cap\partial K\). Some one of the sets contains a nonempty relatively open subset. Shrink to an open disk \(W\subset D\) meeting \(\partial K\) on which
\[
  \psi(W\cap\partial K)\subset\partial K
\]
for that branch \(\psi\). Also, \(\psi(W\setminus K)\subset\mathbb C\setminus K\), since \(h(K)\subset K\).

### An open set on which the branch preserves the boundary exactly

Choose a Misiurewicz parameter \(c\in W\cap\partial K\). Such parameters are dense: the critical orbit family \(f_c^n(0)\) is not normal on any neighborhood of a boundary parameter, since outside \(K\) the orbit tends to infinity but at a boundary parameter it is bounded. Omitting three distinct holomorphically continued repelling periodic points would give normality by Montel's theorem. Hitting any of those points gives a strictly preperiodic critical orbit.

Choose a smaller disk \(W'\) about \(c\) with \(\overline{W'}\subset W\). The ray pair separation theorem and compactness of \(K\setminus W'\) give finitely many ray pairs such that the intersection \(R\) of their open sides containing \(c\) satisfies \(\overline R\cap K\subset W'\). Let \(G\) be the exterior Green function, extended by zero on \(K\). Its sublevel sets are compact, and for sufficiently small \(s>0\),
\[
  \overline R\cap\{G\leq s\}\subset W.
\]
Indeed, otherwise a limit of points with \(G\to0\) in \(\overline R\setminus W\) would lie in \(\overline R\cap K\) outside \(W\). Let \(\Omega\) be the connected component of \(R\cap\{G<s\}\) containing \(c\). Then \(\overline\Omega\subset W\) and \(\partial\Omega\cap\operatorname{int}K=\varnothing\), since its boundary is contained in the ray pairs and the level \(G=s\).

If a component \(V\) of \(\operatorname{int}K\) meets \(\Omega\), it is contained in \(\Omega\), and \(\partial V\subset W\cap\partial K\). Because \(\overline V\) is compact in \(W\) and \(\psi\) is an open embedding there, \(\psi(V)\) is bounded and its boundary is \(\psi(\partial V)\subset K\). The complement of \(K\) is connected. A point in \(\psi(V)\setminus K\) could be joined in that complement to a point outside \(\overline{\psi(V)}\), which would force the path to cross \(K\). Thus \(\psi(V)\subset K\). Equivalently, the nonnegative subharmonic function \(G\circ\psi\) vanishes on \(\partial V\), so the maximum principle gives \(G\circ\psi=0\) in \(V\).

We have shown that \(\psi\) sends the interior part of \(K\) in \(\Omega\) into \(\operatorname{int}K\), the boundary into the boundary, and the exterior into the exterior. Consequently
\[
  \psi(\Omega\cap\partial K)=\psi(\Omega)\cap\partial K .
\]
Luo’s result places each \(\psi(p)\), \(p\in\Omega\cap\partial K\), among the \((d-1)\) rotations of \(p\). There are finitely many rotations, so the identity theorem on \(\Omega\) gives \(\psi(z)=\xi z\) for a single \(\xi^{d-1}=1\). Since \(h\circ\psi\) is the identity there, the identity theorem gives \(h(z)=\xi^{-1}z\) on \(U\). Conversely, \(f_{\zeta c}(\zeta z)=\zeta f_c(z)\) for \(\zeta^{d-1}=1\), which proves the claimed invariance. \(\square\)

## Related Work

The [original preprint](https://arxiv.org/abs/1404.6011v1) excludes a nonlinear polynomial with \(h^{-1}(M_d)=M_d\) (Theorem 4.1) or with \(M_d\) as its filled Julia set (Theorem 1.2). The forward-image hypothesis in the question need not give total invariance. Here it gives an inverse branch on a small open set where the boundary is preserved in both directions. The argument uses Luo’s local theorem rather than a new local rigidity theorem.

[Ghioca–Krieger–Nguyen–Ye, Theorem 1.1](https://arxiv.org/abs/1505.01447v1), classifies plane curves containing infinitely many simultaneous postcritically finite parameters. That condition is not part of the forward-image question. [Dudko's 2026 ICM article](https://doi.org/10.1137/25M1807101) treats local connectivity by renormalization; global local connectivity is not needed here. [Luo–Mj–Mukherjee (2026), Corollary 1.1](https://arxiv.org/abs/2601.13553v1), concerns quasiconformal equivalence of Basilica Julia sets and Kleinian limit sets, rather than holomorphic maps of the Multibrot parameter set.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the reduction from a forward image to a local boundary symmetry and drafted the note. The argument is not formalized in Lean.

## AI Reviewers

An independent OpenAI Dot review checked the ray pair separation and local rigidity inputs, and the passage from the inverse branch to exact local preservation of the boundary.
