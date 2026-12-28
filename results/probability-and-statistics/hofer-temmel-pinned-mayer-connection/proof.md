# A comparison of pinned Mayer series with continuum connection probabilities (2017)

Christoph Hofer–Temmel, *Disagreement percolation for the hard-sphere model*, in Oberwolfach Report 8/2017, pp. 429–430, asks in the second question on p. 430 for a direct comparison between pinned cluster expansions of the hard-sphere gas and the Boolean connection function. See [the report, p. 430](https://ems.press/content/serial-article-files/46675#page=14). The proof below shows the absolute series with two fixed vertices bounds their connection probability, and the absolute series with one fixed vertex bounds the expected size of its component. Both follow from a finite-graph comparison and a Poisson count of finite connected witnesses. The theorem covers general nonnegative pair potentials, not just hard spheres.

> Is there a direct comparison between the pinned series in the cluster expansion of the hard-sphere model and the connection function in the Boolean model […]?

## Setting and result

Let \(X\) be a standard Borel space equipped with diffuse sigma-finite measure \(m\). In the source, this is the activity measure \(m(dx)=z(x)\lambda(dx)\). Let \(p:X^2\to[0,1]\) be a symmetric measurable function. Consider a Poisson point process \(\eta\) of intensity \(m\). Conditionally on the points, attach independent Bernoulli edges to pairs of distinct vertices with probabilities \(p(x,y)\). The resulting random graph (possibly infinite, countable) is the comparison random connection model. Extra distinct deterministic vertices may be added, with all new edges sampled by the same rule. In a hard-sphere gas with exclusion distance \(R\), \(p(x,y)=\mathbf1_{\{|x-y|\le R\}}\), and its connected components correspond to those of the Boolean model with balls of radius \(R/2\) (boundary convention irrelevant under homogeneous diffuse intensity). For a general nonnegative pair potential \(V\), take \(p=1-e^{-V}\); the Mayer function is \(f=-p\).

Let \(\mathcal C_n\) denote the connected undirected simple graphs on the labeled vertex set \(\{1,\ldots,n\}\), with \(\mathcal C_1\) containing the edgeless one-vertex graph. The Ursell/Mayer connected coefficient is
\[
 U_n(x_1,\ldots,x_n)=\sum_{H\in\mathcal C_n}\prod_{\{i,j\}\in E(H)}[-p(x_i,x_j)].
\]
Define \(U_1=1\). These are the source's \(\varphi_n^\top\) in Eq. (2.8) of v2. For distinct fixed \(q_1,\ldots,q_k\), write
\[
 S_k(q_1,\ldots,q_k;m)
 =\sum_{j=0}^\infty \frac1{j!}\int_{X^j}
  |U_{k+j}(q_1,\ldots,q_k,y_1,\ldots,y_j)|\,m^j(dy).
\]
Every expression is a nonnegative extended integral or sum, with \(j=0\) the corresponding coefficient. These are the absolute pinned series, with the factors for the \(k\) fixed vertices omitted. Let \(\tau_k(q_1,\ldots,q_k;m)\) be the probability that all \(k\) fixed vertices lie in one connected component of the random connection graph on \(\eta+\sum_{i=1}^k\delta_{q_i}\). For \(k=2\), this is the standard pair connection function.

For a fixed added vertex \(q\), let \(C(q)\) be its component in the graph on \(\eta+\delta_q\), and \(|C(q)|\) its number of vertices, possibly infinity. Define
\[
 b_n(q;m)=\frac{1}{(n-1)!}\int_{X^{n-1}}
   |U_n(q,y_2,\ldots,y_n)|\,m^{n-1}(dy).
\]
In particular \(b_1=1\), and \(\sum_n b_n=S_1\).

**Theorem.** For every \(k\ge2\) and pairwise distinct \(q_1,\ldots,q_k\),
\[
 \tau_k(q_1,\ldots,q_k;m)\le S_k(q_1,\ldots,q_k;m).
\tag{A}
\]
Further, at every \(q\) and \(n\ge1\),
\[
 \Pr(|C(q)|\ge n)\le b_n(q;m).
\tag{B}
\]
Consequently,
\[
 \int_X\tau_2(q,r;m)\,m(dr)
 =\mathbb E[|C(q)|-1]\le S_1(q;m)-1,
\tag{C}
\]
and, for every \(t\ge0\),
\[
 \mathbb E\sum_{n=1}^{|C(q)|}e^{t(n-1)}
 \le S_1(q;e^t m).
\tag{D}
\]
The obvious extended-infinite interpretation applies on infinite components. At \(t=0\), finite \(S_1\) implies finite expected component size; if \(t>0\) and \(S_1(q;e^tm)<\infty\), then
\[
 \mathbb E e^{t|C(q)|}\le 1+(e^t-1)S_1(q;e^t m).
\tag{E}
\]
If \(S_1(q;m)<\infty\) for \(m\)-almost every \(q\), there is almost surely no infinite component in the graph without an added vertex.

These comparisons furnish the pointwise two-root and integrated one-root series relationship asked for in the 2017 report. They hold without finite range/homogeneity and do not assume any sufficient criterion (KPU or FP) for expanding the gas. For homogeneous activity \(z\), the sign identity proved below yields the equivalent analytic interpretation of \(S_k\) as the absolute value of the \(k\)-rooted formal Ursell expansion continued to negative activity \(-z\) and divided by \(z^k\), wherever that series converges. No interpretation as a probability measure at negative activity is needed. The division is only for \(z>0\).

## Graph inequality: proof

Fix \(n\) and locations \(x_1,\ldots,x_n\), and let \(G\) be the random graph on \(n\) labels with independent edges of the specified probabilities. For an ordinary simple graph \(g\) on these labels, write \(\chi_g(s)\) for its chromatic polynomial, which counts proper \(s\)-colorings for integers \(s\ge1\).

Inclusion–exclusion over monochromatic edges gives
\[
 \chi_g(s)=\sum_{A\subseteq E(g)}(-1)^{|A|}s^{c(A)},
\]
where \(c(A)\) is the number of connected components of the spanning subgraph with edge set \(A\). Thus
\[
 [s]\chi_g(s)=\sum_{\substack{A\subseteq E(g)\\([n],A)\ \mathrm{connected}}}(-1)^{|A|}.
\]
For \(n=1\) this is 1. For disconnected \(g\) it is zero. For connected \(g\) the classical chromatic sign/positivity property is
\[
 d(g):=(-1)^{n-1}[s]\chi_g(s)\in\{1,2,\ldots\}.
\]
For completeness, this follows by induction: trees have polynomial \(s(s-1)^{n-1}\), giving \(d=1\). In a connected nontree choose an edge \(e\) on a cycle; both \(g\setminus e\) and \(g/e\) are connected, with respectively \(n\) and \(n-1\) vertices. Apply the standard deletion–contraction relation \(\chi_g=\chi_{g\setminus e}-\chi_{g/e}\), simplifying parallel edges after contraction (which does not change the chromatic polynomial). The signed linear coefficients therefore add, so are positive integers by induction on the pair (vertex count, edge count). Equivalently, \(d(g)\) is the classical number of acyclic orientations with a unique sink at a prescribed vertex; this latter literature is credited, not rediscovered.

By independence,
\[
 \mathbb E [s]\chi_G(s)
 =\sum_{H\in\mathcal C_n}(-1)^{|E(H)|}
     \Pr(E(H)\subseteq E(G))=U_n(x_1,\ldots,x_n).
\]
All sums are finite. The deterministic sign of the coefficient now proves
\[
 |U_n(x_1,\ldots,x_n)|
 =\mathbb E d(G)\ \ge\ \Pr(G\text{ is connected}).
\tag{F}
\]
This is the decisive step: an alternating sum of connected graph weights is a nonnegative expectation after its overall sign is removed, and every connected graph has integer weight at least one. Merely using the triangle inequality in the original alternating sum would not establish this lower bound.

## Poisson Mecke counting: proof

Fix distinct \(q_1,\ldots,q_k\). For \(j\ge0\), count the \(j\)-element subsets \(A\) of the points of \(\eta\) for which the induced graph on \(\{q_1,\ldots,q_k\}\cup A\) is connected. Call this random count \(N_{k,j}\). Extra deterministic roots are almost surely distinct from Poisson points because \(m\) is diffuse. The multivariate Mecke formula for Poisson factorial measures, conditioning on the point set first, gives
\[
 \mathbb E N_{k,j}=\frac1{j!}\int_{X^j}
 \Pr(G(q_1,\ldots,q_k,y_1,\ldots,y_j)
        \text{ is connected})\,m^j(dy).
\tag{G}
\]
The probability on the right is for the finite independent-edge graph on exactly the displayed vertices. Conditional independence of edges is enough: no assertion of independence between different subsets of the infinite graph is used. Repeated integration coordinates have measure zero, and every unordered \(j\)-subset contributes \(j!\) ordered terms.

If all the \(k\) fixed vertices are connected in the full graph, there is some finite connected induced subgraph containing them: choose finitely many finite paths from \(q_1\) to \(q_i\). Hence the indicator of their connection is at most \(\sum_{j\ge0}N_{k,j}\). Use (G), (F) and monotone convergence to obtain (A). For \(k=1\), if \(|C(q)|\ge n\) then one can construct a connected \(n\)-vertex induced subgraph containing \(q\) by repeatedly adjoining a vertex adjacent to the current finite connected set; this works also in an infinite component. Therefore its event indicator is at most \(N_{1,n-1}\), giving (B) by (F)–(G).

The standard one-point Mecke formula applied after adding \(q\) identifies the expected number of other vertices connected to \(q\) with \(\int\tau_2(q,r;m)m(dr)\). This yields (C) by summing (B). To see (D), multiply (B) by \(e^{t(n-1)}\) and sum over \(n\), using that replacing \(m\) by \(e^t m\) multiplies the coefficient \(b_n\) by exactly \(e^{t(n-1)}\); the edge probability \(p\) is held fixed. The geometric series gives (E). Finally exhaust \(X\) by countably many finite-\(m\)-measure sets \(D_\ell\). By the ordinary Mecke formula the expected number of Poisson vertices in \(D_\ell\) having infinite components equals \(\int_{D_\ell}\Pr(|C(q)|=\infty)m(dq)=0\). Thus that count is zero almost surely for each \(\ell\), so no infinite component exists. This proof includes all measure and infinity cases in Jansen's diffuse comparison model.

## Homogeneous pressure, critical radius, and hard spheres

Take \(X=\mathbb R^d\), \(m=z\,dx\), \(p(x,y)=p(x-y)\), with \(p\) symmetric; in particular this includes the hard-sphere connection function above. The homogeneous Mayer pressure series at activity \(z>0\) has coefficients
\[
 \mathcal P(z)=
 \sum_{n=1}^\infty \frac{z^n}{n!}
 \int_{(\mathbb R^d)^{n-1}} U_n(0,y_2,\ldots,y_n)\,dy_2\cdots dy_n.
\]
This is a statement about its convergence, not a new proof of its identification with thermodynamic pressure or uniqueness. Its absolute series equals
\[
 \sum_{n=1}^\infty\left|\frac{z^n}{n!}
 \int U_n(0,\mathbf y)\,d\mathbf y\right|
 = z\sum_{n=1}^\infty b_n(0;z\,dx)/n.
\tag{H}
\]
The equality uses the fixed sign \((-1)^{n-1}\) of \(U_n\) from (F). If the integrals are not finite, the absolute series is interpreted by the corresponding nonnegative integrals and is not convergent.

It follows from (B) that at every absolutely convergent activity \(z>0\),
\[
 \mathbb E\left[\sum_{n=1}^{|C(0)|}\frac1n\right]
 \le\sum_{n=1}^\infty \frac{b_n(0;z\,dx)}{n}<\infty.
\tag{I}
\]
The harmonic sum is infinite on an infinite cluster, so \(\Pr(|C(0)|=\infty)=0\), and by translation invariance and Mecke the Boolean/random connection model does not percolate. This works at the pressure's radius if the absolute series converges there; it does not demand convergence of the derivative.

Let \(R_{\rm M}\) be the radius of convergence of the homogeneous Mayer pressure, and \(z_{\rm perc}\) be the infimum of intensities at which percolation (positive infinite-cluster probability for the added root) occurs; take the infimum of the empty set to be infinity. For every \(0<z<R_{\rm M}\) choose \(z'>z\) with \(z'<R_{\rm M}\). Choose \(t>0\) with \(e^t z<z'\). Then
\[
 S_1(0;e^t z\,dx)
 =\sum_{n\ge1} b_n(0;z'\,dx)
     (e^t z/z')^{n-1}<\infty,
\]
because \(n(e^t z/z')^{n-1}\) is bounded and the sum of \(b_n(0;z'\,dx)/n\) is finite. Thus every interior activity has an exponentially integrable component size, not merely nonpercolation. In particular
\[
 R_{\rm M}\le z_{\rm perc}.
\]
For hard spheres, this is the nonstrict comparison of the cluster-expansion radius and the Boolean nonpercolation threshold. The scalar implication was already available from the classical Groeneveld–Penrose upper bound $R_{\rm M}\le 1/C$, where $C=\int_{\mathbb R^d}p(0,y)dy$; see Nguyen–Fernández (2019 preprint, Remark 3.7, Eq. (3.21)). At $z C\le1$ the dominating Poisson branching process is critical or subcritical and goes extinct. Thus the scalar conclusion is prior-implied; our argument supplies the direct pinned comparison and a coefficientwise explanation. We do not assert that analyticity alone away from the origin or conditional convergence at the outer endpoint suffices, nor the converse. The separate implication from comparison-model nonpercolation to Gibbs uniqueness is already Betsch–Last.



## Related Work

The alternating sign of repulsive Mayer coefficients is classical (Groeneveld; Scott–Sokal, [arXiv:cond-mat/0309352](https://arxiv.org/abs/cond-mat/0309352)). The linear chromatic coefficient's sign and orientation-count interpretation are also classical; see Gebhard and Sagan, [Sinks in acyclic orientations of graphs](https://arxiv.org/abs/math/9907078), JCTB 80 (2000), 130–146. Our argument uses the random-edge expectation and Mecke counting to obtain the direct comparison.

Hofer–Temmel framed the earlier radius comparison in [arXiv:1507.02521](https://arxiv.org/abs/1507.02521), §3.3, and Jansen asked about cluster expansion convergence implying Boolean nonpercolation in [arXiv:1807.10725v2](https://arxiv.org/abs/1807.10725v2), §2.6. The scalar homogeneous conclusion is already implied by the classical upper bound in [Nguyen–Fernández, Remark 3.7](https://arxiv.org/pdf/1909.13257v1#page=7) and critical/subcritical Poisson branching. We present it as a consequence of the more direct comparison, not as a separate new answer. Last–Ziesche [arXiv:1607.02962](https://arxiv.org/abs/1607.02962) and Jansen–Kolesnikov–Matzke [arXiv:2010.03826v2](https://arxiv.org/abs/2010.03826v2), §6, establish related graph expansions of connection functions. Betsch–Last [arXiv:2108.06303](https://arxiv.org/abs/2108.06303) prove the separate comparison-model nonpercolation-to-Gibbs-uniqueness result.

## AI Usage

OpenAI Dot developed the finite random-graph comparison and Poisson counting proof.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the proof, original formulation and priority, and identified the earlier scalar radius bound. No human or proof-assistant verification is claimed.
