# The question

Problem 1.28 of Kirby’s revised list (Kirby 1997) states that if a knot $K$ is a closed braid about an unknot $A$, then the lift of $A$ in an $n$-fold cyclic cover branched over $K$ is *a fibered knot or link in $M^3$*. Goldsmith asks: *Is the converse true?* We give a counterexample to this explicit full-link version. We make no claim about the converse for connected lifts.

# The construction

K is the right-handed trefoil. Its standard Milnor fibre F is the once-punctured torus obtained by plumbing two positive Hopf bands. Let A be the core of one of those bands, pushed into the interior of the page if needed. This is an unknot (the Hopf annulus core) and essential nonseparating in F (intersects the other core algebraically $\pm1$). The standard positive-Hopf plumbing model and trefoil fibre are described in Baader and Dehornoy (Baader and Dehornoy 2016). Since A lies in the interior of the Seifert surface F bounded by K, its normal push-off is disjoint from F, proving $\operatorname{lk}(A,K)=0$. A nonempty closed braid about the unknot A has nonzero linking with A because its oriented intersection with each meridian disk of the complementary solid torus is nonzero and of one sign (changing orientation only changes the sign). Thus K is not a closed braid about A.

Take the cyclic branched cover of degree 6 over $K$. An explicit link model for M=$\Sigma(2,3,6)$ inside the unit sphere of $\mathbb C^3$ is $z_1^2+z_2^3+z_3^6=0$. Projection $(z_1,z_2)$ followed by positive weighted radial rescaling onto $S^3$, with weights (3,2) on those coordinates, realizes the covering, since $z_3^6=-(z_1^2+z_2^3)$. More explicitly for a target unit pair $(x_1,x_2)$, scale it as $(r^3x_1,r^2x_2)$, $r>0$; the roots of $-(x_1^2+x_2^3)$ scaled by $r$ give $z_3$. There is a unique r giving unit norm in $\mathbb C^3$, because $r^6|x_1|^2+r^4|x_2|^2+r^2|x_1^2+x_2^3|^{1/3}=1$ has exactly one positive solution. Off the branch there are six solutions and deck rotations act regularly; at the trefoil $z_1^2+z_2^3=0$ there is one, with local smooth branching model $w\mapsto w^6$. The phase relation $6\arg z_3=\arg(-(x_1^2+x_2^3))$ shows each fixed phase page in M maps diffeomorphically on the open Milnor page in $S^3$, and the six lifts $A_j$ lie respectively in six disjoint phase page interiors. Equivalently $\operatorname{lk}(A,K)=0$ makes covering monodromy around A trivial, so they are six one-to-one lifted circles.

On M the circle action $(z_1,z_2,z_3)$ maps to $(e^{3it}z_1,e^{2it}z_2,e^{it}z_3)$ preserves both the hypersurface and the sphere and is free: when $z_3\ne0$ the third coordinate forces $t=0$ modulo $2\pi$, and at $z_3=0$ both of the other coordinates are nonzero and $\gcd(3,2)=1$. Its quotient B is a closed oriented smooth surface. The branch fibre is one orbit (coprime weights on the trefoil); each other orbit meets every fixed $\arg z_3$ page exactly once and transversely. Thus each open page projects diffeomorphically to B minus one point. Since the trefoil page is a once-punctured torus, B is a torus, and the image of each $A_j$ is an essential primitive simple curve. Fix any flat torus coordinates on B. In the punctured torus, an essential nonperipheral simple closed curve of primitive slope is isotopic to a straight representative of that slope that avoids the puncture. Lift these isotopies separately within the six corresponding page interiors, which are pairwise disjoint, to isotope the whole lifted link L. These isotopies need not preserve deck symmetry: fibredness is a property of the ambient link type. Choose a primitive integral linear functional on the flat torus nonzero on the six slopes (avoid finitely many lines in the integer dual lattice). Its composition $f_0:M\to S^1$ with the orbit projection is a smooth submersion transverse to each L component; signed intersection directions may differ and are irrelevant. In particular $f_0$ defines an ambient surface bundle. No bundle structure on the base trefoil complement about A has been inferred.

# Extending to an actual fibred link

Give each lifted component the pullback orientation of A. The entire link L, with these orientations, is nullhomologous integrally: take an oriented spanning disk for the unknot A transverse to K; its full branched preimage is a smooth compact oriented embedded surface with the lifted link as oriented boundary. At transverse intersections the preimage is the standard branched disk $w\mapsto w^6$ (the transverse parameter along K is a smooth function of $w^6$), so pullback orientations off the branch extend. Isotope this surface along with the link when straightening. Its intersection with the link exterior gives an integral class $\eta$ in $H^1(E;\mathbb Z)$ evaluating +1 on every positively oriented meridian. This is relative surface Poincaré duality, not an averaging claim; it does not require each component separately nullhomologous.

Choose tubular neighborhoods of the link such that $f_0$ is a submersion also on every boundary torus; for a transverse link, this follows by taking small normal disks in the fibres of $f_0$ and following them round the component. On a tube use longitude parameter t measured along the link and choose a smooth trivialization of the oriented disk family around it; $f_0$ there is $q_j t$ plus a constant modulo $1$, with nonzero integer $q_j$, after rescaling t along the covering of circles. Pick a smooth integral-period closed 1-form $\alpha$ representing $\eta$ on the compact exterior E. It may be chosen equal to $d\theta+k_j\,dt$ near each boundary torus, where $\theta$ is positive meridional angle (all angular coordinates of period 1): the restricted cohomology class determines $k_j$, and the difference of these forms in a boundary collar is exact, removable by subtracting the differential of a cutoff primitive. The form $m f_0^*dt+\alpha$ is nonzero everywhere and on the boundary tangent spaces for every sufficiently large positive integer m, because $f_0^*dt$ has uniformly positive norm in both settings and $\alpha$ has bounded norm by compactness. Its periods are integral, so integration modulo $\mathbb Z$ gives a smooth fibration $p:E\to S^1$ (Ehresmann, with the boundary projection also submersive). The fibre is connected: the class evaluates 1 on every meridian and is therefore primitive, hence $\pi_1(E)\to\mathbb Z$ is onto, and for a connected total space over $S^1$ the index of its image equals the number of fibre components. Near a boundary component the map is $\theta+(k_j+m q_j)t$ plus a constant. Changing the tube framing by this integral twist exhibits the ordinary open-book angular behavior, so the closures of pages after adding the binding have L as their oriented boundary. Consequently the full six-component lift is a fibered link in the sense required by the question, not just a link with a complement having some fibration.

# Related Work

Edmonds and Livingston (Edmonds and Livingston 1983) cite Goldsmith’s question in Kirby’s earlier list (Kirby 1978) and discuss it for a fibered knot upstairs. The revised list explicitly allows a fibered link. It records affirmative cases for prime-power covers or rational homology spheres upstairs. Neither condition applies here: the degree is six and the orbit projection to the torus gives first Betti number at least two. The example leaves the connected-lift version open here.

# AI Usage

An OpenAI research agent found the Hopf-core example and derived the cover, torus quotient and integral meridian-class perturbation.

# AI Reviewers

A separate OpenAI research agent independently checked the six sheet and page identifications, the free orbit construction, the oriented surface dual and the angular open-book conclusion, and compared the revised wording with the earlier connected-knot formulation.





Baader, Sebastian, and Pierre Dehornoy. 2016. “Trefoil Plumbing.” *Proceedings of the American Mathematical Society* 144: 387–97. <https://www.i2m.univ-amu.fr/perso/pierre.dehornoy/maths/TrefoilPlumbing.pdf>.





Edmonds, Allan L., and Charles Livingston. 1983. “Group Actions on Fibered Three-Manifolds.” *Commentarii Mathematici Helvetici* 58: 529–42. <https://doi.org/10.1007/BF02564651>.





Kirby, Rob. 1978. “Problems in Low Dimensional Manifold Theory.” In *Algebraic and Geometric Topology, Part 2*, edited by R. James Milgram, 32:273–312. Proceedings of Symposia in Pure Mathematics. American Mathematical Society.





———. 1997. “Problems in Low-Dimensional Topology.” In *Geometric Topology*, edited by William H. Kazez. Vol. 2. AMS/IP Studies in Advanced Mathematics. American Mathematical Society. <https://people.brandeis.edu/~ruberman/K2.pdf>.




