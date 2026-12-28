# Universal Subspaces of the Representation Space of Continua (2023)

## Source question and result

Charatonik, Insall and Michalik, [Metrizable subspaces of representation spaces](https://doi.org/10.1016/j.topol.2022.108351), Problems 5.1 and 5.2, ask whether the representation space contains embedded copies of the Cantor space and the arc.

Let \(\mathcal N\) be the homeomorphism classes of nondegenerate metric continua with the representation closure: \([X]\in\operatorname{Cl}(\mathcal A)\) if for every \(\epsilon>0\) there is a continuous surjection from \(X\) to some \([Y]\in\mathcal A\) whose point fibers have diameter less than \(\epsilon\).

**Theorem.** Every second-countable \(T_0\) space embeds in \(\mathcal N\), with representatives Peano continua of dimension at most two. In particular the answers to both original problems are affirmative.

## Construction and proof

Let \(p_1,p_2,\ldots\) enumerate the primes, and let \(M_j\) be the pointed Moore polyhedron given by the mapping cone of a degree-\(p_j\) circle map. Taking a simplicial representative gives a finite two-dimensional polyhedron. Cellular cohomology gives
\[
\check H^2(M_j;\mathbb F_{p_i})=
\begin{cases}\mathbb F_{p_i},&i=j,\\0,&i\ne j,\end{cases}
\]
because the coboundary from degree one to degree two is multiplication by \(p_j\), and Čech cohomology agrees with cellular cohomology for finite polyhedra.

For each \(A\subseteq\mathbb N\) form the shrinking pointed wedge \(X_A=I\vee\bigvee_{j\in A}M_j\), with common point \(v=0\) of the fixed interval \(I=[0,1]\). Give \(M_j\) diameter at most \(2^{-j}\); distance across summands is the sum of distances to \(v\). This is a compact metric continuum (a sequence in high-index summands converges to \(v\) along a subsequence; a sequence in finitely many summands has a convergent subsequence by compactness). At \(v\) the union of all sufficiently high summands and small path-connected open neighborhoods in the remaining finitely many is an open path-connected neighborhood; away from \(v\), local path-connectedness follows from the summands. The interval ensures nondegeneracy. Write \(X_{A,N}=I\vee\bigvee_{j\in A,\ j\le N}M_j\) and use the bonding retractions collapsing new summands. The natural map from \(X_A\) to the inverse limit is a continuous bijection because coherent tuples are either the constant vertex or eventually represent a fixed point in an old summand. Hence it is a homeomorphism. The inverse-limit dimension inequality gives \(\dim X_A\le2\). Finite wedge cohomology and continuity of Čech cohomology give
\[
\check H^2(X_A;\mathbb F_{p_i})=
\begin{cases}\mathbb F_{p_i},&i\in A,\\0,&i\notin A.\end{cases}
\tag{1}
\]
Thus all homeomorphism classes \([X_A]\) are distinct.

**Small-map construction.** Fix \(A,\epsilon>0\); choose \(N\) with \(2^{-j}<\epsilon/4\) for \(j>N\) and \(0<\delta<\min(1,\epsilon/4)\). Set \(F=A\cap\{1,\dots,N\}\). For every \(B\supseteq F\) there is a continuous surjective \(\epsilon\)-map \(X_A\to X_B\). To construct it, map the retained \(M_j\), \(j\in F\), identically to their counterparts; map the interval \([\delta,1]\) linearly and bijectively to the target interval, taking \(\delta\) to \(v\); and collapse all discarded source summands to \(v\). The remainder of the target is \(Y=\bigvee_{j\in B\setminus F}M_j\) (or the vertex alone if empty). It is compact, connected and locally connected by the same argument. By Hahn–Mazurkiewicz there is a Peano curve \(\sigma:[0,1]\to Y\) starting and ending at \(v\): any surjective curve can be traversed from a chosen parameter with value \(v\) to one endpoint, then to the other, then back. If \(Y=\{v\}\), take the constant curve. Map \([0,\delta]\) by \(t\mapsto\sigma(t/\delta)\).

The formulas agree at \(v\) and \(\delta\), and the closed gluing lemma (retained finite wedge, interval pieces, compact discarded wedge) gives continuity. Surjectivity holds on every target summand. All nonsingleton fibers lie in
\[
D=[0,\delta]\cup\bigcup_{j\in A\setminus F}M_j,
\]
because the retained nonvertex summands and nonvertex target interval have one preimage outside \(D\) and none in \(D\); the shared preimages of \(v\) belong to \(D\). Each point of \(D\) is at distance less than \(\epsilon/4\) from \(v\), so its diameter is at most \(\epsilon/2\). The desired map exists uniformly for every \(B\supseteq F\).

**Missing-coordinate obstruction.** Let \(r:X\to K\) be continuous from a compact metric space into a finite polyhedron \(K\subset\mathbb R^m\) with neighborhood retraction \(\rho:U\to K\). Choose \(s>0\) with the open \(2s\)-neighborhood of \(K\) contained in \(U\), and \(\eta>0\) by uniform continuity of \(r\) so that points within \(\eta\) have images within \(s/2\). For any surjective \(\eta\)-map \(f:X\to Y\) to a compact metric space, choose \(x_y\in f^{-1}(y)\). Its entire fiber has \(r\)-image in \(B(r(x_y),s/2)\). By closedness of \(f\), the complement of \(f(X\setminus r^{-1}(B(r(x_y),s)))\) is an open neighborhood \(V_y\) of \(y\) on whose inverse image all \(r\)-values lie in \(B(r(x_y),s)\). Choose a finite such cover and a subordinate partition of unity \((\varphi_a)_a\). Define
\[
h(y)=\sum_a\varphi_a(y) r(x_{y_a}),\qquad g(y)=\rho(h(y)).
\]
Then \(\|h(f(x))-r(x)\|<s\) for every \(x\in X\). Surjectivity ensures \(h(Y)\subset U\), and applying \(\rho\) to the straight segment from \(r(x)\) to \(h(f(x))\) shows that \(r\) is homotopic to \(g\circ f\). The parameter \(\eta\) is independent of \(Y\).

Apply this to \(r:X_A\to M_i\) collapsing all other summands, for \(i\in A\). If \(i\notin B\), no surjective \(\eta\)-map \(X_A\to X_B\) can exist: by (1) the group \(\check H^2(X_B;\mathbb F_{p_i})\) vanishes, and hence approximate factorization gives \(r^*=f^*g^*=0\). But the summand inclusion is a section of \(r\), so \(r^*\) injects the nonzero group of \(M_i\). Contradiction.

**Exact topology.** Give the powerset \(\mathcal P(\mathbb N)\) the topology with basic opens \(\mathcal U_F=\{A:F\subseteq A\}\) for finite \(F\). A point \(A\) lies in the closure of a family \(\mathcal B\) exactly if every finite \(F\subseteq A\) is contained in some \(B\in\mathcal B\). This implies representation-space closure of the corresponding \([X_B]\)'s by the small-map construction. Conversely, if the condition fails for some nonempty finite \(F\), take the minimum of the finitely many obstruction sizes \(\eta\) for coordinates in \(F\). Every \(B\) misses at least one coordinate and no such \(\eta\)-map exists. For \(F=\varnothing\), failure is the empty family and closure fails in both spaces. Thus closures agree exactly. Together with (1), this gives a homeomorphism \(A\mapsto[X_A]\) from the powerset onto its image.

Finally for any second-countable \(T_0\) space \(Z\), choose a countable base \((U_j)_{j\ge1}\) and put \(A(z)=\{j:z\in U_j\}\). This is injective by \(T_0\). Preimages of the positive finite-coordinate opens are finite intersections of base sets, and \(U_j\) is the inverse image of \(\mathcal U_{\{j\}}\). Thus \(z\mapsto A(z)\) is a topological embedding. Compose with \(A\mapsto[X_A]\) to prove the theorem.

## Related Work and Limitations

[Charatonik–Insall–Prajs 2012, Theorem 3.3 and Remark 3.6](http://topology.nipissingu.ca/tp/reprints/v40/tp40030.pdf) already use shrinking wedges of polyhedra and a spare small neighborhood with an interval mapping onto the remaining wedge, yielding a dense singleton and path connectedness of relevant representation spaces. The present construction refines this known mechanism by distinguishing the summands cohomologically and determining the exact induced topology. [Anaya et al. 2014](https://doi.org/10.1016/j.topol.2013.08.012) establish the representation topology. No claim is made for closed embeddings (Problem 5.3), for the other original questions, or for other mapping classes.

The exact numbered journal question and author manuscript text, mathematical proof and accessible priority literature were independently reviewed. Direct full publisher PDF unavailable; the priority assessment is limited to checked sources.
