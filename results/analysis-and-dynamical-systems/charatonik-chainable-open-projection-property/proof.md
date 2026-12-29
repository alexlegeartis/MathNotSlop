# Open projections for chainable continua

## Original question and definitions

Charatonik, Illanes and Martínez-de-la-Vega, [Problems 4.4 and 4.5, p. 94 (2013)](https://www.impan.pl/shop/en/publication/transaction/download/product/86940#page=22), ask whether a chainable continuum has the open projection property, including the case of the interval as second factor, and whether a compactification of the ray with arc remainder has this property.

For a compact metric continuum \(X\), \(C(X)\) is the space of nonempty compact connected subsets with Hausdorff metric \(H\), including singletons. Let \(\pi_X:X\times Y\to X\) and \(\pi_Y:X\times Y\to Y\) be the coordinate projections. The open projection property means that \(B\mapsto\pi_X(B)\) is an open map from \(C(X\times Y)\) onto \(C(X)\) for every metric continuum \(Y\).

## Connected fiber products over an interval

**Lemma (Krasinkiewicz, 2000).** If \(A,D\) are compact metric continua with continuous surjections \(p:A\to J\) and \(q:D\to J\) onto a compact interval, the set of equal-height pairs contains a subcontinuum projecting onto both \(A\) and \(D\).

This is a prior theorem, explicitly credited by [Bankston (2017), introduction and Proposition 2.1](https://www.mssc.mu.edu/~paul/Paper/tamapprop042916.pdf#page=2). For completeness, here is a direct metric proof.

If \(J\) is a singleton, use \(A\times D\). Otherwise rescale to \(J=[0,1]\) and embed \(A,D\) as the graphs of their scalar functions in \(J\times\mathcal Q\), where \(\mathcal Q\) is the Hilbert cube. Approximate each graph by finite polygonal paths, starting at height zero and ending at height one: concatenate finite \(1/n\)-chains visiting a finite \(1/n\)-net within the connected graph, and interpolate. Perturb interior vertices' heights by less than \(1/n\) to be all distinct across the two paths and strictly between zero and one. Their images still converge in Hausdorff distance to the graphs.

Write \(\alpha_n,\beta_n\) for the paths and \(u_n,v_n\) for their scalar heights. The equality locus
\[
 E_n=\{(s,t)\in[0,1]^2:u_n(s)=v_n(t)\}
\]
is a finite polygonal graph. Cut the square along the vertex parameters of the paths. Each small rectangle contains a segment or no equality points. No interior grid vertex has equal heights, and each intersection with an interior grid edge has degree two because the other height function has nonzero slope. The only boundary points are \((0,0),(1,1)\), both of degree one; by degree parity they belong to the same component. Thus there is a compact connected path \(T_n\subseteq E_n\) joining these corners, whose two parameter projections are both \([0,1]\). This is the classical polygonal mountain-climbing argument.

The continua
\[
 S_n=\{(\alpha_n(s),\beta_n(t)):(s,t)\in T_n\}
\]
project onto both approximating paths and have equal scalar coordinates. A Hausdorff-convergent subsequence in the compact hyperspace of the product of cubes tends to a nonempty compact connected set whose projections are exactly the two limiting graphs and whose scalar coordinates agree. Transporting back to \(A,D\) proves the lemma.

## Uniform open projection theorem

Suppose \(X\) admits continuous real-valued maps with arbitrarily small fibers. For any \(\varepsilon>0\), choose a continuous \(f:X\to\mathbb R\) with fibers of diameter less than \(\varepsilon/2\). Compactness gives \(\eta>0\) such that
\[
 |f(x)-f(x')|<\eta\implies d_X(x,x')<\varepsilon/2.
\]
Otherwise a limit of counterpairs would lie in one fiber. By uniform continuity choose \(\delta>0\) so \(d_X(x,x')<\delta\) implies \(|f(x)-f(x')|<\eta/2\).

For any metric continuum \(Y\), any \(B\in C(X\times Y)\), and any \(Q\in C(X)\) with \(H(Q,\pi_X(B))<\delta\), put \(P=\pi_X(B)\) and \(I_P=f(P), I_Q=f(Q)\). Their Hausdorff distance is less than \(\eta/2\). If either is degenerate, take \(L=Q\times\pi_Y(B)\). All \(f\)-values of points in \(P\) and \(Q\) are then pairwise less than \(\eta/2\) apart, so matching points in \(L,B\) with the same second coordinate proves \(H(L,B)\leq\varepsilon/2\) in the max-product metric.

If both are nondegenerate, let \(h:I_P\to I_Q\) be the affine increasing bijection of endpoints. Its displacement has maximum equal to \(H(I_P,I_Q)\), strictly less than \(\eta/2\). Form the continuum
\[
 D=\{(h(f(p)),y):(p,y)\in B\}\subseteq I_Q\times Y.
\]
The maps \(f|_Q\) and \(\operatorname{pr}_1:D\to I_Q\) are both onto. By the lemma, the fiber product has a subcontinuum \(S\) projecting onto \(Q,D\). Its image under \((x,(r,y))\mapsto(x,y)\) is a continuum \(L\subseteq Q\times Y\) with
\[
 \pi_X(L)=Q,\qquad \pi_Y(L)=\pi_Y(B).
\]
Every \((x,y)\in L\) matches some \((p,y)\in B\) with \(f(x)=h(f(p))\). Every \((p,y)\in B\) conversely matches such an \((x,y)\in L\), by surjectivity of \(S\) onto \(D\). In either direction \(d_X(x,p)<\varepsilon/2\), hence \(H(L,B)\leq\varepsilon/2<\varepsilon\). The modulus \(\delta\) depends on \(X,\varepsilon\) alone.

In a chainable continuum, choose a finite open chain cover \(U_1,\ldots,U_m\) of arbitrarily small mesh with nonconsecutive members disjoint, and a subordinate continuous partition of unity \(w_i\). The map \(f=\sum_i i w_i\) has small fibers: any noninteger value in \((i,i+1)\) requires both positive weights at exactly \(i,i+1\), while an integer \(i\) requires only index \(i\). Thus each fiber lies in one cover member, proving the hypothesis. The theorem proves openness uniformly for all second factors, including the interval.

## Arc-remainder compactifications

Let \(X\) be a compact metric compactification of \(R=[0,\infty)\) with arc remainder \(K\). The locally compact ray is open. The function \(t(s)=1/(1+s)\) on \(R\), extended by zero on \(K\), is continuous because its positive superlevel sets are compact in the ray. Extend a homeomorphism \(K\to[-1,1]\) to \(g:X\to[-1,1]\) by Tietze's theorem. Then \((t,g)\) embeds \(X\) as the vertical interval at \(t=0\) and a graph over \(0<t\leq1\).

For \(\varepsilon>0\), choose \(0<t_0<\varepsilon/2\) with \(g(t_0)>1-\varepsilon/2\), using density of the ray near \((0,1)\). Define
\[
 F(t,y)=
 \begin{cases}
 \min\{y,g(t_0)\},&t\leq t_0,\\
 g(t_0)+t-t_0,&t\geq t_0.
 \end{cases}
\]
Both definitions agree on the joining ray point. Fibers at values less than \(g(t_0)\) lie below \(t_0\) at a fixed height; the fiber at \(g(t_0)\) is contained in the rectangle with \(0\leq t\leq t_0\), \(g(t_0)\leq y\leq1\). Their diameters in the max metric are less than \(\varepsilon\). Higher fibers are singletons. All compatible metrics on compact \(X\) are uniformly equivalent, so the uniform lifting theorem applies. This is the affirmative answer to Problem 4.4, as a specialization of the mechanism for Problem 4.5.

## Related work

The connected fiber-product theorem is due to [Krasinkiewicz (2000)](https://rcin.org.pl/impan/dlibra/publication/85570?language=en), with full-text access restricted, and its content is explicit in [Bankston (2017)](https://www.mssc.mu.edu/~paul/Paper/tamapprop042916.pdf). Related mountain-climbing constructions appear in [Greenwood–Kennedy (2014)](https://doi.org/10.1016/j.topol.2014.01.016) and [Banič–Kennedy (2015)](https://doi.org/10.1016/j.topol.2015.04.009), in inverse-limit settings (full texts inaccessible during the literature check). The contribution is the small-fiber application and uniform lifting estimate, not the known lemma. 

[Charatonik–Charatonik–Illanes (1999)](https://doi.org/10.1016/S0166-8641(99)00042-5) gave a sufficient condition involving continuous surjective small translations between nearby subcontinua and settled the dendrite case. Their general Question 36 is not asserted here. The original 2013 Theorem 4.3 already proved the arc-remainder case with interval as second factor. The [connected-neighborhood property studied in 2018](https://doi.org/10.1016/j.topol.2018.03.028) is a different condition; no claim about it is made. A direct prior answer to the two questions as posed was not identified in the sources checked.

Research led by OpenAI Dot.

## AI Reviewers

A separate OpenAI Dot researcher independently reviewed the mathematical proof, primary source and scoped priority.

No formal verification is asserted.
