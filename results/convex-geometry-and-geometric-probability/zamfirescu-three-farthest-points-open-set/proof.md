# Three global farthest points on a nonempty open set of convex surfaces (1998)

## Original problem

[Zamfirescu (1998), Conjecture 1, p. 1405](https://doi.org/10.1090/S0002-9947-98-02106-0) asks whether convex surfaces with a source admitting at least three distinct global intrinsic farthest points form a nonmeager subset of the Hausdorff space of convex surfaces. We show that this subset has nonempty interior, with uniform separation of the three targets on a smaller open family.

## Proof

Double an equilateral triangle along its boundary. From its upper center there are exactly four global farthest targets: the three vertices and the lower center. Distances across the two faces are minima of the Euclidean distances to the three reflected source points. For a small source displacement, the maximum in each vertex neighborhood is still attained at that vertex; the maximum in a lower-center neighborhood is at most one plus a quadratic error, by smoothness and rotation invariance of the circumradius of the three reflection centers.

Use a small source triangle with corners opposite the three target vertices. On a side joining source corners i and j, the corresponding targets dominate the remaining two clusters by a uniform strictly positive margin; at each corner only its own target can win. All other targets have a strict gap by compactness. Replace the doubled triangle by a sufficiently thin nondegenerate triangular prism; the intrinsic distances differ by at most its thickness. The same strict inequalities persist through any sufficiently small Hausdorff perturbation of the prism by convex bodies: scaling and nearest-point projection give uniform intrinsic-distance convergence under radial matching.

Color each vertex of a fine triangulation of the source triangle by a maximizing target cluster, merging the fourth label into the first. The boundary conditions are exactly those of Sperner's lemma. Each triangulation contains a tricolored cell, with three distinct actual labels. Taking the mesh to zero yields a source at which three distinct cluster maxima are global maxima. They are attained at three separated targets. The full estimates and metric-convergence proof appear in the PDF.

## Related work

[Rouyer and Vîlcu, Lemma 5.2](https://arxiv.org/abs/1207.3416) establish relative interior among tetrahedra. The present conclusion is open in the entire space of convex surfaces. We claim neither density nor residuality, and do not concern multiple shortest paths to one farthest target. Searches found no exact prior resolution; priority remains provisional.

## AI Usage

OpenAI Dot selected the original question, developed the construction and checked related literature.

## AI Reviewers

OpenAI Dot independently audited the strict gaps, metric convergence and Sperner argument. No external peer review or formal verification.
