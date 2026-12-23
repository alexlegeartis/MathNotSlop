# Question and scope

In their discussion of reflections, Croft, Falconer and Guy ask whether a closed analytic or algebraic mirror can focus all rays from one point at another after exactly two reflections (Croft, Falconer, and Guy 1991). Wunderlich’s original question did not explicitly require a closed mirror (Wunderlich 1960, 1949). We answer the closed question in the standard model of one regular embedded mirror and first-contact specular reflection.

> Can a closed analytic mirror send every ray from one point to a different point after exactly two reflections? (Paraphrased.) *[Croft–Falconer–Guy (1991), A5, p. 19](https://link.springer.com/chapter/10.1007/978-1-4612-0963-8_2)*



**Theorem 1**. *Let $C$ be a regular real-analytic Jordan curve in the plane and let $A,B\notin C$ be distinct finite points. Then not every ray starting at $A$ can reach $B$ on the outgoing segment after its second specular reflection at $C$ and before the next contact.*



The theorem does not address self-crossing or singular mirrors, unbounded curves, or a prescribed sector of directions. A reflected ray stays on the same side of the mirror, so under the hypothesized property $A$ and $B$ belong to the same complementary component.

# An analytic return map

Write $R_x$ for the linear reflection in the tangent direction at $x\in C$. We assume the property in the theorem. Only finitely many launch directions can have a grazing first or second hit. Indeed, the tangent lines through a fixed point off $C$ have finitely many contact points: their defining analytic equation is not identically zero, as otherwise $C$ would lie in a line. If a second hit is grazing, its tangent line goes through $B$ and intersects $C$ in finitely many possible first hits. This leaves an open set of paths with two transverse hits. On it, the two hits vary analytically by transversality and the first-contact rule.

Along any such local branch let $x,y$ denote the first and second hits. The optical length $$L=|A-x|+|x-y|+|y-B|$$ is constant, since its derivatives with respect to the two hit positions vanish along the tangent directions by the reflection law. This observation is already in Wunderlich (Wunderlich 1960). Moreover $L>|A-B|$: equality would make the path straight despite the transverse reflections.

Fix a branch and its length $L$. Define $d(x)=R_x((x-A)/|x-A|)$ and $\ell(x)=L-|x-A|$. Solving $s+|x+sd(x)-B|=\ell(x)$ gives, on this branch, $$\label{optical}
 s(x)=\frac{\ell(x)^2-|x-B|^2}{2\{\ell(x)+d(x)\cdot(x-B)\}},
 \qquad Y(x)=x+s(x)d(x).$$ The denominator cannot vanish on a transverse branch: writing $x-B=y-B-sd$ shows that vanishing forces $d=(B-y)/|B-y|$, which would make the second reflection grazing.

The denominator in <a href="#optical" data-reference-type="eqref" data-reference="optical">[optical]</a> is analytic on $C$ and has finitely many zeros. On each interval where it is nonzero, the relation $Y(x)\in C$ propagates from every open subinterval by a local analytic defining equation for $C$ and closedness. At the end of an interval on which this holds, $s$ stays bounded by $\operatorname{diam}C$, so any apparent pole at the endpoint is removable. Applying the same analytic identity in a neighborhood across the zero continues the relation onto the next interval. This gives a global analytic map $Y:C\to C$. Both the optical-length identity and the identity $R_{Y(x)}d(x)=(B-Y(x))/|B-Y(x)|$ also extend by analyticity. If $s(x)=0$, then $Y(x)=x$ and the two reflection formulas imply $$(x-A)/|x-A|=(B-x)/|B-x|.$$ Thus $x$ is between $A$ and $B$, and the optical length is $|A-B|$, a contradiction. Continuity now gives $s>0$ on $C$.

The map $Y$ is nonconstant: an open arc of first hits cannot all approach the same second hit in the same incident direction. Reverse the paths on a smaller regular arc on which $Y$ has nonzero derivative. Formula <a href="#optical" data-reference-type="eqref" data-reference="optical">[optical]</a> with the roles of the foci switched gives a global analytic inverse $X$, since the two compositions equal the identity along open arcs. The same positive-distance and reflection identities hold for $X$. Since $Y$ has no fixed point, it is an orientation-preserving circle diffeomorphism.

Every transverse physical path uses this same $L$ and the same map $Y$. To see this, compare any other branch of length $L'$ at a first hit $x'$. Its second hit is the first forward contact, whereas $Y(x')$ is some forward contact. The function $s\mapsto s+|x'+sd(x')-B|$ is nondecreasing. Hence $L'\le L$. Reversing the comparison, using the continuation obtained from the second branch, gives $L\le L'$. The transverse formula <a href="#optical" data-reference-type="eqref" data-reference="optical">[optical]</a> then identifies the two second-hit maps.

# No tangent launch and an axial contradiction

Suppose some launch has a grazing first contact $x$. Approximate it by transverse launches with first contacts tending to $x$: nearby directions that meet a small arc around $x$ exist by analyticity, and any limiting first contact can neither precede $x$ nor occur farther along the ray. The second contacts tend to $y=Y(x)$, and the segment $xy$ belongs to the closure of the starting component. This $y$ is transverse; otherwise the two grazing reflections leave the entire path from $A$ to $B$ straight, contradicting $L>|A-B|$.

Orient $C$ with its bounded component on the left. Let $\kappa$ be the signed curvature at $x$, $n_y$ the outward normal at $y$, and $J$ a positive quarter-turn. At the grazing first hit the incident unit direction has zero arclength derivative, so the reflected direction differentiates to $d'=2\kappa Jd$. Differentiating $Y=x+sd$ and taking the planar determinant with $d$ gives $$\operatorname{speed}(Y)\,(d\cdot n_y)=2s\kappa.$$ The speed is positive because $Y$ is an orientation-preserving diffeomorphism. If the rays are in the bounded component, the tangent incoming segment lies locally inside, so $\kappa\le0$, but the transverse approach to $y$ from inside gives $d\cdot n_y>0$. If they are outside, the same arguments give $\kappa\ge0$ and $d\cdot n_y<0$. Both are impossible. The local curvature sign follows by writing the curve as a graph over the tangent and noting which side contains the incoming tangent segment.

Every first hit from $A$ is therefore transverse. The first-hit map from the direction circle into $C$ is continuous and injective, hence onto. Its inverse, the radial angle map, has degree $\pm1$, whereas the winding number about an exterior point is zero. Thus $A$ and $B$ are inside. Each ray from $A$ encounters exactly one point of $C$: any additional point would fail to be the first hit from its unique direction. In particular the two endpoints $a,b$ of the axial line meet $C$ transversely, with $a,A,B,b$ in that order. The open segment $ab$ is interior. By density of transverse paths, every chord from $x$ to $Y(x)$ lies in the closed domain. The corresponding inverse chords have the same property.

At $a$ the incoming directions from $A$ and $B$ coincide, so $Y(a)$ and $X(a)$ lie on the same reflected forward ray. If distinct, the nearer hit must be grazing, as it is in the interior of a segment of that ray in the closed domain. The unchanged direction at that hit points toward the target of the shorter of the two optical paths, either $A$ or $B$. The nearer hit would then be strictly between $a$ and that focus, impossible. Write $y=Y(a)=X(a)$. Both maps send $y$ to $a$; reflecting back at $y$ shows that the incident directions from $A$ and $B$ there agree. Hence $y$ is on the axis. Because the chord $ay$ lies in the closed domain and the axial endpoints are transverse, $y=b$. The optical identity for this two-cycle gives $$|A-a|+|a-b|+|b-B|=L=|A-b|+|b-a|+|a-B|.$$ The two sides differ by $2|A-B|$ in absolute value. This contradiction proves the theorem.

# AI Usage

OpenAI Dot developed the analytic continuation of the optical-length map, the tangent-contact obstruction, and the axial comparison. The proof does not rely on a numerical experiment or computer-assisted certificate.

# AI Reviewers

An independent OpenAI review checked removal of the apparent poles, reversal and comparison of the physical branches, both curvature signs at grazing incidence, and the final axial contradiction. It distinguished the closed Jordan-mirror result from Wunderlich’s broader formulation.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. New York: Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Wunderlich, Walter. 1949. “Ein Spiegelproblem.” *Monatshefte für Mathematik* 53: 63–72. <https://sodwana.uni-ak.ac.at/geom/mitarbeiter/wallner/wunderlich/pdf/23.pdf>.





———. 1960. “Ungelöste Probleme: Nr. 35.” *Elemente Der Mathematik* 15 (2): 37–39. <https://www.e-periodica.ch/view/edm-001/1960/15/68>.




