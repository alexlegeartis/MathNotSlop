# Heiming (1996): absolute continuity of T^1 Carleson embeddings

**Independent mathematical and primary-source review passed.** One explicit historical question, negative for every beta>1. A stronger necessary-and-sufficient dyadic packing criterion is proved. No claim of absolute firstness.

## Original and scope
Helmut J. Heiming, *Carleson Embeddings*, Abstract and Applied Analysis **1**(2) (1996), 193–201. DOI 10.1155/S1085337596000097. Full primary https://downloads.hindawi.com/journals/aaa/1996/683175.pdf; mirrored https://www.emis.de/journals/HOA/AAA/Volume1_2/683175.pdf . See Theorem 2 p194, definitions pp195–196 with Eq.(2), and **Main open question** p201, https://downloads.hindawi.com/journals/aaa/1996/683175.pdf#page=9. Author asks whether absolute continuity of \(I_\mu:T^1(\mathbb D)\to L^\beta(\mu)\), \(\beta>1\), implies that \(\mu\) is vanishing \(\beta\)-Carleson. His Theorem2 proves sufficiency and the converse for q>1, not this case. This is absolute continuity in the operator-ideal sense of Diestel–Jarchow–Tonge, not measure absolute continuity (nor just weak compactness or complete continuity).
Primary defines normalized circle length measure, \(B(z)\) of length \(w=1-|z|^2\), centered at \(z/|z|\); \(B(0)=\mathbb T\). For open \(\Omega\subset\mathbb T\), \(\Theta(\Omega)=\Omega\cup\{z\in\mathbb D:B(z)\subset\Omega\}\). The non-tangential maximal norm is \(\|f\|_{T^1}=\int_{\mathbb T} Nf\,dm\) where \(Nf(\zeta)=\sup_{\zeta\in B(z)}|f(z)|\), including boundary evaluation under the source convention. \(T^1\) is the closure of \(C(\overline{\mathbb D})\) in the full tent norm space. This matters for separability and the measure dual. A positive regular Borel measure is \(\beta\)-Carleson if \(\sup_{\Omega} \mu(\Theta(\Omega))/m(\Omega)^\beta<\infty\), and vanishing when the corresponding small-open-set supremum tends to zero (equivalent small arcs). Source Eq.(2) says the embedding norm to power beta equals this Carleson norm. The source also gives the isometric dual \((T^1)^*=\mathcal M^1\), with complex-measure norm expressed through total variation. Continuous restriction to compact interior follows directly from \(|f(z)|m(B(z))\le\|f\|_{T^1}\).
 
## Theorem
Fix \(\beta>1\), \(\mu\) positive \(\beta\)-Carleson. For normalized dyadic angular arcs \(I\) of length \(h_I=2^{-j}\) at levels \(j\ge5\), let
\[
Q_I=\{z:z/|z|\in I,\quad 4h_I\le1-|z|^2<8h_I\},\qquad \rho_I=\frac{\mu(Q_I)}{h_I^\beta}.
\]
Use half-open arcs consistently. These boxes disjointly partition the band \(0<1-|z|^2<1/4\). Then \(I_\mu\) is absolutely continuous **if and only if** for every \(\varepsilon>0\), the heavy family \(\mathcal H_\varepsilon=\{I:\rho_I\ge\varepsilon\}\) has finite dyadic Carleson packing constant
\[
L_\varepsilon=\sup_{J\ \mathrm{dyadic}}\frac{1}{|J|}
 \sum_{\substack{I\in\mathcal H_\varepsilon\\ I\subseteq J}}|I|<\infty.
\]
Include the whole circle as root dyadic arc. In particular vanishing is not necessary; an explicitly constructed measure with nonvanishing normalized masses in infinitely many boxes is AC, since its heavy arcs are disjoint. The same can be done with a measure having C^\infty interior density.

## Operator-ideal convention
An operator \(T:X\to Y\) is AC if there is a Radon probability \(\lambda\) on the weak*-compact unit ball \(B_{X^*}\) such that for every \(\delta>0\) a \(C_\delta<\infty\) satisfies
\[
\|Tf\|\le\delta\|f\|+C_\delta\left(\int|x^*(f)|^2\,d\lambda(x^*)\right)^{1/2}.
\]
This is the standard equivalent formulation by the Pietsch theorem; see Pascal Lefèvre, *When strict singularity of operators coincides with weak compactness*, J. Operator Theory 67(2) (2012), 369–378, Definition 1.5 p371, https://www.theta.ro/jot/archive/2012-067-002/2012-067-002-006.pdf#page=3, citing DJT 1995 p314. It is equivalent to replacing the L2 term by the L1 integral: use \(\int|x^*(f)|^2\le\|f\|\int|x^*(f)|\) and Young's inequality, and the reverse Cauchy–Schwarz. This class is norm closed: given operators \(T_n\to T\) and respective dominating probabilities \(\lambda_n\), form one probability \(\lambda=\sum_n2^{-n}\lambda_n\) (start n=1); for each delta choose a sufficiently close \(T_n\), then its inequality with half delta. The lambda_n integral is at most \(2^n\) times the lambda integral.

## Proof
### Preliminary geometry and compact interior
There is no boundary mass: partition the circle into O(1/h) open arcs of length O(h); Carleson bounds imply \(\mu(\mathbb T)\lesssim h^{\beta-1}\to0\). The portion of the measure on \(w\ge1/4\) is AC by a direct Pietsch domination: \(f\mapsto f(z)\) has norm at most 4 there, so \(x_z^*(f)=f(z)/4\) in dual unit ball with weak* continuous z on this compact disk. If mass \(M>0\), take the pushforward of \(\mu/M\), and use \(\|I f\|_\beta\le4 M^{1/\beta}(\int |x^*_z(f)|^\beta)^{1/\beta}\). For beta<=2 use L2 probability monotonicity; beta>=2 use \(|x_z^*(f)|\le\|f\|\) and Young. Mass zero trivial.
Every angular I is contained in B(z) for z in Q_I, because B(z) has length at least 4h and its center belongs to I. Conversely B(z) lies in a fixed concentric enlarged open arc \(I^+\) of length at most \(10h\) (use whole circle if needed). Hence \(\rho_I\le C_\beta\|\mu\|_{\mathcal M^\beta}\). No dependence on specific endpoint convention is needed.

### Necessity
Suppose \(I_\mu\) is AC, choose one dominating lambda, replace by L1 domination as above. Write each unit-dual functional as integration against its complex 1-Carleson measure \(\sigma\), with \(|\sigma|(\Theta(\Omega))\le|\Omega|\). Form the average total variation \(\nu(E)=\int|\sigma|(E)d\lambda(\sigma)\). To justify this as a measure: for continuous \(\varphi\ge0\), \(\int\varphi\,d|\sigma|=\sup\{|\int u\,d\sigma|:u\in C(\overline D), |u|\le\varphi\}\) is weak* lower semicontinuous (regularity approximates the phase), hence measurable. Open-set indicators are increasing limits of continuous functions, then a monotone-class argument gives all Borel sets; countable additivity follows by Tonelli. The resulting measure is 1-Carleson.
For each I let \(\widetilde Q_I\) have angular coordinate in the concentric open arc of length \(3h_I\) and radial range \(2h_I<w<16h_I\). It contains \(\overline Q_I\), is relatively compact in the open disk for all j>=5, and its enlarged boundary shadow has length at most \(20h_I\). Choose continuous \(f_I\) with \(0\le f_I\le h_I^{-1}\), equal to \(h_I^{-1}\) on \(\overline Q_I\), supported in \(\widetilde Q_I\). Thus \(\|f_I\|_{T^1}\le20\). For \(\rho_I\ge\varepsilon\), \(\|I_\mu f_I\|_\beta\ge\varepsilon^{1/\beta}\). Apply the L1 AC inequality with \(\delta=\varepsilon^{1/\beta}/40\), obtaining
\[
\varepsilon^{1/\beta}/(2C_\delta)\le\int|\langle f_I,\sigma\rangle|d\lambda
\le h_I^{-1}\nu(\widetilde Q_I).
\]
The enlarged boxes have uniformly bounded overlap: at a point of radial height w, only h in (w/16,w/2) is possible (at most four dyadic levels), and at most four angular centers at any level. If \(I\subset J\), every shadow \(B(z)\) for \(z\in\widetilde Q_I\) is inside an open enlargement \(J^*\) of J of length at most \(20|J|\) (whole circle if necessary), since \(h_I\le |J|\); hence every such enlarged box lies in \(\Theta(J^*)\). Summing the display gives
\[
 \sum_{I\in\mathcal H_\varepsilon,I\subset J}h_I
 \le C_\varepsilon\,16\,\nu(\Theta(J^*))
 \le C'_\varepsilon |J|,
\]
as required.

### Sufficiency: the heavy boxes
Suppose a family \(\mathcal H\) has finite packing constant \(L>0\) and bounded densities \(\rho_I\le R\) (the empty family needs no proof). For \(f\in T^1\), \(A_I=h_I\sup_{Q_I}|f|\le h_I\inf_{\zeta\in I}Nf(\zeta)\); evaluation bound ensures the supremum is finite. For any t>0, the dyadic intervals with \(\inf_I Nf>t\) are covered by maximal disjoint dyadic intervals of this type, including root if applicable. These are contained in \(\{Nf>t\}\). Layer cake and packing therefore give
\[
\sum_{I\in\mathcal H} A_I\le L\int Nf=L\|f\|_{T^1}.
\]
Only positive-mass I need be retained. Choose independent \(Z_I\) with laws \(\nu_I=\mu|_{Q_I}/\mu(Q_I)\), and independent Rademacher signs \(\eta_I\), also independent of Z. Define the random functional \(\Phi(f)=L^{-1}\sum_I\eta_I h_I f(Z_I)\). The series converges absolutely by the displayed estimate and defines a linear functional of norm at most one for every choice. \(T^1\) is separable, hence its dual unit ball is compact metrizable in weak* topology. The random functional is measurable: each evaluation at a fixed f is measurable (f continuous locally in the disk, by approximation in tent norm), and a countable dense family of f generates the Borel sigma field. Its distribution lambda is a Radon probability.
On the disjoint union of spaces \(Q_I\) with measure \(\nu_I\) on each, write \(b_f|_{Q_I}(z)=h_I f(z)\). Then
\[
\|b_f\|_1,\|b_f\|_\infty\le L\|f\|_{T^1},\qquad
\|b_f\|_2^2=L^2\int|\Phi(f)|^2d\lambda(\Phi).
\]
The second identity follows by Rademacher orthogonality and passage from finite sums using absolute convergence and domination. For the restriction \(\mu_H\) to the heavy boxes,
\[
\|I_{\mu_H}f\|_\beta^\beta
=\sum_I \rho_I\int_{Q_I}|b_f|^\beta\,d\nu_I
\le R\|b_f\|_\beta^\beta.
\]
Interpolate L1 with L2 for \(1<\beta\le2\), or L2 with L-infinity for \(\beta\ge2\), to see
\[
\|I_{\mu_H}f\|_\beta\le R^{1/\beta}L\|f\|_{T^1}^{1-\gamma}
      \left(\int|\Phi(f)|^2d\lambda(\Phi)\right)^{\gamma/2}
\]
with \(\gamma=2-2/\beta\) if beta<=2, and \(\gamma=2/\beta\) otherwise. Since gamma>0, weighted Young yields the AC domination for every delta (gamma=1 direct). Thus every heavy-box restriction is AC.

### Sufficiency: light boxes and approximation
For the light boxes with \(\rho_I<\varepsilon\), if a box meets \(\Theta(\Omega)\), then \(I\subset\Omega\) by the geometry. Maximal dyadic intervals J contained in Omega are disjoint; sum descendants' length powers
\(\sum_{I\subset J}|I|^\beta=|J|^\beta/(1-2^{1-\beta})\).
Consequently
\[
\mu_\mathrm{light}(\Theta(\Omega))\le \varepsilon\sum_{I\subset\Omega}|I|^\beta
 \le\frac{\varepsilon}{1-2^{1-\beta}}
  \left(\sum_{J\mathrm{\ maximal}}|J|\right)^\beta
 \le C_\beta\varepsilon|\Omega|^\beta.
\]
By the source Eq.(2), \(\|I_{\mu_\mathrm{light}}\|\le(C_\beta\varepsilon)^{1/\beta}\). Regard all these maps in \(L^\beta(\mu)\) by extending by zero on complements. The sum of the compact-interior and heavy parts is AC (combine two probabilities and use triangle inequality). As \(\varepsilon\to0\) the light part tends to zero in operator norm. Norm closure proves sufficiency.

## Explicit nonvanishing counterexample
For j>=5 choose disjoint dyadic \(I_j=[2^{-j},2^{1-j})\), \(h_j=2^{-j}\), in normalized angular coordinates. Let \(z_j=\sqrt{1-6h_j}\exp(2\pi i\,\mathrm{center}(I_j))\) and \(\mu=\sum_{j\ge5}h_j^\beta\delta_{z_j}\). Each z_j lies in its own Q_Ij. If \(\Theta(\Omega)\) contains z_j, then \(I_j\subset\Omega\); disjointness yields \(\sum h_j^\beta\le|\Omega|^\beta\). The normalized measure is thus beta-Carleson. The support shadows are contained in open arcs of length \(7h_j\), giving ratios at least \(7^{-\beta}\) arbitrarily close to the boundary, so not vanishing. Heavy arcs form a disjoint antichain, with packing constant 1. Therefore the original implication fails for every beta>1. Replacing each mass by a nonnegative smooth compactly supported bump inside its box with the same integral gives the same conclusion (the shadow arc length bound is now \(10h_j\)); supports are locally finite inside the disk so the interior density is smooth.
Conversely the standard weighted area probability \(d\mu=(\beta-1)(1-|z|^2)^{\beta-2}dA\), normalized area \(dA\), has mass exactly a positive constant times \(h_I^\beta\) on each box by radial integration in w; all levels are heavy for some epsilon, whence infinite packing and no AC. This illustrates both sides of the criterion, rather than only one sparse witness.

## Related and priority
Cite Heiming's Theorems1–2 and measure duality/norm identity as prior. The author explicitly says 1996 paper improves his 1994 Konstanz thesis (*Banach Spaces of beta-Carleson Measures on the Complex Unit Disc and Associated Function Spaces*); full thesis not obtained, hence no earlier date asserted. Diestel–Jarchow–Tonge 1995, p314, and Lefèvre 2012 Definition1.5 supply the AC criterion. Search results for exact Heiming/title plus absolute-continuity tent embeddings identify original article and mirrors; no exact later packing theorem or negative answer found in targeted checks. Do not equate standard Carleson or compactness theory with this operator-ideal problem. Actual current MathNotSlop main b06efd263d22840746224fdaf13dc124cda39472: exact author/title/article ID/semantics no match. Official live full Left to Solve export https://lefttosolve.com/api/solved 89,067 rows, exact zero. Repeat near publication. 
Question key heiming-1996-main-open-question-p201-t1-carleson-absolute-continuity-vanishing; attempt topology-20261225-heiming-heavy-dyadic-packing-01. One original question, stronger classification companion, suggested ★4 Refutation/Proof. Research proof independently derived by topology subagent; independent root review pending.