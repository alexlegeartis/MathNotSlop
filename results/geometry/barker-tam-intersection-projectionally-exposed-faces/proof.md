# Projectionally exposed faces need not have a projectionally exposed intersection (Barker–Tam, 1997)

**Original problem.** Barker–Tam, *Baer semirings and Baer *-semirings of cone-preserving maps*, LAA 256 (1997), pp.165–183, Question 4.5 on p.177 ([DOI](https://doi.org/10.1016/S0024-3795(97)81116-0), [full article mirror](https://www.academia.edu/177975242/Baer_semirings_and_Baer_semirings_of_cone_preserving_maps)). They ask whether projectional exposedness of two faces of one proper cone is inherited by their intersection. The orthogonal-projection case is known affirmative (their Corollary 4.4).

**Theorem.** It is not, and four is the smallest ambient dimension in which it can fail.

A proper cone is closed, pointed, convex and has nonempty interior. A face is projectionally exposed if it is the image of its cone under an idempotent linear map. Consider

\[
 K=\{(t,x,a,b): a,b\ge 0,\ a+b\le t,\ -t\le x\le t+\sqrt{t(a+b)}\}.
\]

The geometric mean is concave on the nonnegative quadrant; the upper inequality is a hypograph and the remaining conditions are linear. This proves convexity; closedness and homogeneity follow by continuity and degree-one homogeneity. The point \((1,0,1/4,1/4)\) is interior. If a vector and its negative are in \(K\), then \(a=b=t=x=0\), so the cone is pointed.

The faces \(F_a=\{a=0\}\cap K\) and \(F_b=\{b=0\}\cap K\) are facets because there are relatively interior points \((1,0,0,1/2)\) and \((1,0,1/2,0)\), respectively. They are projectionally exposed by the respective linear maps
\[
(t,x,a,b)\mapsto(t,x,0,a+b),\qquad
(t,x,a,b)\mapsto(t,x,a+b,0).
\]
These preserve all defining inequalities and fix their images.

Their common face is \(F=\{(t,x,0,0):t\ge |x|\}\), exposed by \(a+b=0\). A projection \(P\) taking \(K\) onto \(F\) must have range \(\operatorname{span}F\), since \(K\) spans its ambient space, and must fix that span by idempotence. Thus
\[
 P(t,x,a,b)=(t+\alpha a+\beta b,x+\gamma a+\delta b,0,0).
\]
But \((1,1+s,s^2,0)\in K\) for \(0<s\le1\); its image can belong to \(F\) only if \(1+s+\gamma s^2\le 1+\alpha s^2\), i.e. \(1\le(\alpha-\gamma)s\), impossible as \(s\downarrow0\).

**Minimal dimension.** The zero face is projected to by the zero map, and every extreme ray \(\mathbb R_+v\) by \(P(x)=f(x)v/f(v)\), where \(f\) is strictly positive on \(K\setminus\{0\}\). Such \(f\) exists by strict separation of zero from the compact convex hull of \(K\cap S^{n-1}\), which excludes zero by pointedness. If the two faces are comparable, their intersection is one of them. Otherwise they are proper with distinct spans, because a face \(G\) satisfies \(G=K\cap\operatorname{span}G\): if \(x=u-v\in K\) for \(u,v\in G\), then \(x+v=u\in G\) implies \(x\in G\). In dimensions at most three, two such distinct proper spans intersect in dimension at most one.

**General splitting lemma.** Let \(C\) be any proper cone and \(E=C\cap\ker\ell\), where \(0\ne\ell\in C^*\). Set \(\widetilde C=\{(z,s):z\in C,0\le s\le\ell(z)\}\). This is proper, since it is closed, convex, pointed and has interior points with \(z\in\operatorname{int}C\), \(0<s<\ell(z)\). Its two graph facets \(s=0\) and \(s=\ell(z)\) are projected onto by keeping the \(z\)-coordinate and replacing \(s\) by the corresponding graph value. Their intersection is \(E\times\{0\}\), which is projectionally exposed exactly when \(E\) is in \(C\): one direction uses \(P(z,s)=(Rz,0)\) for a retraction \(R\) to \(E\); the converse restricts the putative projection to \((z,0)\) and takes its first coordinate. This gives the witness above after setting \(y=a+b\) and \(\ell=y\).

**Prior work and scope.** Borwein–Wolkowicz introduced projectionally exposed faces (1981). Sung–Tam (1990), Example 6.7 / Corollary 4.4, already demonstrate facially exposed cones that are not projectionally exposed. The present elementary split addresses the distinct 1997 intersection-of-faces question. The intersection of two different fully projectionally exposed cones was separately refuted in dimension five by Lourenço–Roshchina–Saunderson (arXiv:2501.12717, Theorem 1.3). No absolute historical priority is asserted.

**AI usage and review.** OpenAI Dot found the source, designed the counterexample, checked its proof and ran priority screens. A separate root OpenAI Dot agent independently verified the source wording and mathematical arguments. This is not a claim of formal verification or human peer review.

