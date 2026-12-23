# The question

Problem 102 in *Colloquium Mathematicum* (Götz and Rybarski 1951, 301–2), recorded there as New Scottish Book Problem 147 on 12 April 1951, asks whether the sphere is the only convex surface such that whenever there are several shortest paths between two points, there are infinitely many.

> S’il y a entre deux points plusieurs arcs qui sont des chemins les plus courts, il y en a une infinité ?*[Götz–Rybarski, printed p. 302 (1951).](https://matwbn.icm.edu.pl/ksiazki/cm/cm2/cm2154.pdf#page=3)*

The statement excludes vacuous satisfaction. See also Problem A35(i) of Croft, Falconer, and Guy (Croft, Falconer, and Guy 1991, 44). We use intrinsic path length on the boundary of a compact convex body with nonempty interior in $\mathbb R^3$. Distinct paths are counted up to parametrization.



**Theorem 1**. *If no pair of distinct points of such a boundary is joined by exactly two minimizing segments, the boundary is a Euclidean round sphere. Conversely, on a round sphere nonantipodal pairs have a unique minimizing segment and antipodal pairs have infinitely many.*



# The antipode and its orbits

Zamfirescu (Zamfirescu 1995, Theorem 3) proved that under the theorem’s hypothesis each point $p$ has a unique farthest point $a(p)$ and every maximal minimizing segment from $p$ ends at $a(p)$. Every minimizing segment has a maximal minimizing extension, by compactness applied to extensions with lengths approaching the supremum. Thus, writing $D_p=d(p,a(p))$, for all $y$, $$d(p,y)+d(y,a(p))=D_p.$$ It follows that $p$ is the unique farthest point from $a(p)$, so $a^2=1$. Substituting $y=a(q)$ and then exchanging $p,q$ gives $$d(a(p),a(q))=D_p-D_q+d(p,q)=D_q-D_p+d(p,q).$$ Hence $D_p=D$ is constant and $a$ is a fixed-point-free isometry.

The intrinsic surface $X$ is an Alexandrov metric sphere of curvature bounded below by zero. Every point $x$ is regular: choose $p$ with $x\notin\{p,a(p)\}$, so the distance identity puts $x$ in the interior of a minimizing path from $p$ to $a(p)$. The opposite directions there force the circle of directions, whose length is at most $2\pi$, to have length $2\pi$. Thus the tangent cone is Euclidean.

Kapovitch, Lytchak, and Petrunin (Kapovitch, Lytchak, and Petrunin 2021, Theorem 1.1 and §3.1–3.6) give a full-measure family of bi-infinite local geodesics and Liouville invariance on the unit tangent bundle. We use the unnormalized measure $d\mu=dA(x)\,d\theta$, where $A=\mathcal H^2$ and $\theta$ has mass $2\pi$ on each unit tangent circle. Their uniqueness of local geodesics with a given initial direction where defined (Kapovitch, Lytchak, and Petrunin 2021, sec. 3.2), together with Zamfirescu’s maximal-segment conclusion, shows that each such unit orbit satisfies $$\gamma(t+D)=a(\gamma(t)),\qquad \gamma(t+2D)=\gamma(t).$$ Indeed the minimizing segment with any starting direction realized by the orbit runs all the way to the antipode and agrees with the orbit until then. Times separated by at most $D$ along the orbit have distance equal to their time difference; using the shorter circular subarc shows that an orbit is a Jordan curve of length $2D$. Fix one such curve $C$. The isometry $a$ preserves it and interchanges its two complementary disks: otherwise it preserves one closed disk, contrary to Brouwer’s fixed-point theorem.

# An area bound from geodesic variation

Let $N_\varepsilon=\{x:d(x,C)\le\varepsilon\}$ and $F_\varepsilon$ be the signed distance to $C$, positive on one disk and negative on the other, clamped to $[-\varepsilon,\varepsilon]$. It is $1$-Lipschitz: a path between opposite sides has length at least the sum of the two distances to $C$. For an orbit started outside $N_\varepsilon$ its values at $0,D,2D$ are $\varepsilon,-\varepsilon,\varepsilon$ or their negatives. The total variation on that interval is at least $4\varepsilon$.

Lipschitz real functions have an almost-everywhere linear differential in the Euclidean Alexandrov tangent structure; this follows from distance charts, Rademacher’s theorem and first variation (Otsu and Shioya 1994, secs. 3–4). Invariance and Fubini let us apply the chain rule for almost every time on almost every orbit. Outside $N_\varepsilon$ the function is locally constant, while at differentiability points $$\int_{S_xX}|dF_{\varepsilon,x}(v)|\,d\theta
     =4\|dF_{\varepsilon,x}\|\le4.$$ Integrating the variation using the invariant flow now gives $$4\varepsilon\,2\pi\bigl(A(X)-A(N_\varepsilon)\bigr)
   \le 2D\int|dF_{\varepsilon,x}(v)|\,d\mu(x,v)
   \le 8D\,A(N_\varepsilon).                       \tag{1}$$

For completeness, the tube bound needed in (1) is $$\limsup_{\varepsilon\downarrow0}\frac{A(N_\varepsilon)}{2\varepsilon}
     \le \operatorname{length}(C)=2D .              \tag{2}$$ At each regular point of $C$, strainer coordinates give a $b$-bi-Lipschitz neighborhood for any $b>1$ (Burago, Gromov, and Perel’man 1992, Theorem 9.4). Partition $C$ into finitely many compact subarcs, each in such a chart. For small $\varepsilon$ the tube of each subarc remains in that chart and maps inside the planar $b\varepsilon$-tube of an arc of length at most $b$ times its original length. A planar rectifiable arc of length $\ell$ has tube area at most $2r\ell+\pi r^2$ at radius $r$: add the segment neighborhoods of an inscribed polygonal traversal in order, discarding the initial disk already counted at each step, and pass to the limit. The inverse chart increases area by at most $b^2$. Adding gives $\limsup A(N_\varepsilon)/(2\varepsilon)\le b^4\operatorname{length}(C)$; let $b\downarrow1$.

Equations (1) and (2) give $A(X)\le4D^2/\pi$. In particular no smooth geodesic section or smooth transverse Jacobian has been assumed.

# Systolic equality

The quotient $Y=X/\langle a\rangle$ is topologically $\mathbb{RP}^2$ and is locally isometric to $X$, since the two lifts are separated by $D$. Its area is $A(X)/2$. Every noncontractible loop lifts to a path from $p$ to $a(p)$, and a minimizing segment between those points projects to a noncontractible loop. Thus $\operatorname{sys}(Y)=D$.

Singular Pu rigidity (Katz and Sabourau 2021, Corollary 2.2) applies to this nonnegatively curved Alexandrov projective plane. To specify its hypotheses, the oriented double cover has the Reshetnyak conformal metric of a curvature-measure potential with respect to a round metric. The deck isometry is anticonformal for that canonical structure; uniformization makes it the round antipodal map. In fact, after a swapped pair is placed at $0,\infty$, a fixed-point-free anti-Möbius involution has the form $z\mapsto-b/\overline z$, $b>0$, and scaling gives $b=1$. The conformal factor thus descends to the projective plane, in the class of (Katz and Sabourau 2021, sec. 2). We obtain $$A(Y)\ge \frac2\pi\operatorname{sys}(Y)^2=\frac{2D^2}{\pi},$$ with equality only for a round metric. Our upper bound forces equality. The oriented double cover is therefore intrinsically round, and Pogorelov’s rigidity theorem (Pogorelov 1973) identifies its convex realization with the Euclidean sphere.

# Related work

Green proved the smooth Wiedersehen theorem (Green 1963). Zamfirescu obtained the general convex antipodal reduction and used Green to get roundness for $C^3$ boundaries. Schmidt’s related result also concerns smooth Riemannian surfaces (Schmidt 2011); the 2026 metric Blaschke preprint explicitly uses smooth Riemannian metrics (OpenAI 2026). The new step here is the sharp upper area bound from Liouville invariance and clamped signed distance, followed by singular Pu equality. A targeted search for the nonsmooth convex statement found no matching proof; we do not claim priority over every approach. The distinct farthest-point problem A35(ii) is not addressed.

# AI Usage

OpenAI Dot developed the flux and tube bounds, assembled the proof using prior theorems, and checked the original printed question and related work. No computer calculation is used.

# AI Reviewers

An independent OpenAI reviewer checked the antipodal identity, Liouville flow and flux, tube estimate, quotient and singular Pu equality.





Burago, Yu., M. Gromov, and G. Perel’man. 1992. “A. D. Alexandrov Spaces with Curvature Bounded Below.” *Russian Mathematical Surveys* 47 (2): 1–58.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Götz, A., and A. Rybarski. 1951. “Problem 102.” Colloquium Mathematicum 2(3–4), 301–302, in *Problèmes*; New Scottish Book Problem 147. <https://doi.org/10.4064/cm-2-3-4-298-302>.





Green, Leon W. 1963. “Auf Wiedersehensflächen.” *Annals of Mathematics* 78 (2): 289–99.





Kapovitch, Vitali, Alexander Lytchak, and Anton Petrunin. 2021. “Metric-Measure Boundary and Geodesic Flow on Alexandrov Spaces.” *Journal of the European Mathematical Society* 23 (1): 29–62. <https://doi.org/10.4171/JEMS/1006>.





Katz, Mikhail G., and Stéphane Sabourau. 2021. “A Pu–Bonnesen Inequality.” *Journal of Geometry* 112 (2): Article 18. <https://doi.org/10.1007/s00022-021-00579-2>.





OpenAI. 2026. “The Metric Blaschke Theorem.”





Otsu, Yukio, and Takashi Shioya. 1994. “The Riemannian Structure of Alexandrov Spaces.” *Journal of Differential Geometry* 39 (3): 629–58. <https://doi.org/10.4310/jdg/1214455075>.





Pogorelov, A. V. 1973. *Extrinsic Geometry of Convex Surfaces*. American Mathematical Society.





Schmidt, Benjamin. 2011. “Spherical Points in Riemannian Manifolds.” *Proceedings of the American Mathematical Society* 139 (1): 305–8. <https://doi.org/10.1090/S0002-9939-2010-10521-X>.





Zamfirescu, Tudor. 1995. “On Some Questions about Convex Surfaces.” *Mathematische Nachrichten* 172: 313–24.




