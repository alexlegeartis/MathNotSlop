# The four questions

Let $G$ be a proper domain in $\mathbb R^n$, $n\ge2$. Klén (Klén 2013, Open Problem 3.7(1)) asks:

> If $G\subsetneq\mathbb R^n$ is a convex domain and $x\in G$, is $B_\alpha(x,r)$ convex for all $r>0$?

Here $\alpha$ is the Apollonian metric. Part 3.7(2) asks whether sufficiently small Apollonian balls in the punctured unit ball are convex, with the radius allowed to depend on $|x|$. Open Problem 4.11 asks whether the balls of Seittenranta’s metric $\delta$ are (1) convex in convex domains and (2) starlike if their center is a star center of the domain.



**Theorem 1**. *All four questions have affirmative answers.*



# Inverting the complement

Translate the center to $0$. Put $I(z)=z/|z|^2$ with $I(\infty)=0$, $I(0)=\infty$ in the one-point compactification. Let $E=I(\overline{\mathbb R}^{\,n}\setminus G)$, a compact subset of $\mathbb R^n$, and $w=I(h)$ for $0\ne h\in G$. We use the cross-ratio definitions $$e^{\alpha_G(0,h)}=\sup_{a,b\in\partial G}\frac{|a-h||b|}{|a||b-h|},\qquad
 e^{\delta_G(0,h)}-1=\sup_{a,b\in\partial G}\frac{|a-b||h|}{|a||b-h|},$$ with boundary and limits at infinity taken in the compactification. Substitution of $u=I(a),v=I(b)$, using $|I(a)-I(b)|=|a-b|/(|a||b|)$, gives $$e^{\alpha_G(0,h)}=\max_{u,v\in E}\frac{|w-u|}{|w-v|},\qquad
 e^{\delta_G(0,h)}-1=\max_{u,v\in E}\frac{|u-v|}{|w-v|}.                 \tag{1}$$ To justify $E$ rather than $\partial E$, the numerator, as a function of $u$ for fixed $v$, attains a maximum on $\partial E$. In the first ratio, the denominator is minimized on $\partial E$ because $w\notin E$. In the second, for fixed $u$, the ratio $|u-v|/|w-v|$ has no positive interior critical point in $v$: equality of the two gradients of the logarithms would give $I(v-u)=I(v-w)$ and hence $u=w$, impossible. A zero cannot be a positive maximum. This covers lower-dimensional pieces, which are already boundary points. Formula (1) gives monotonicity under domain inclusion: distances decrease on enlarging the domain. Both metrics are invariant under similarities by definition.

# Convex domains: the same argument for both metrics

Every point outside an open convex $G$ lies in a closed complementary halfspace, by separation. A halfspace not containing $0$ has the form $\{z:2c\cdot z\ge1\}$ with $c\ne0$ and inverts, with infinity adjoined, to the closed ball $\overline B(c,|c|)$. Consequently $E$ is a union of closed balls $B_i=\overline B(c_i,R_i)$, $R_i=|c_i|$, all containing $0$.

First suppose $n$ is even. For each orthogonal complex structure $J$ on $\mathbb R^n$ (so $J^2=-\mathrm{Id}$), use $A=a\mathrm{Id}+bJ$ with $a,b\in\mathbb R$. Both $A$ and $\mathrm{Id}-A$ are similarities, allowing scale zero; write their scales $s=(a^2+b^2)^{1/2}$ and $q=((1-a)^2+b^2)^{1/2}$. For any $u\ne v$ and any $w$, there is such an $A$ with $w-v=A(u-v)$: on the plane of the two directions choose the usual quarter turn and extend it on the orthogonal complement by quarter turns in pairs. In the collinear case take $b=0$. Thus for $w=(\mathrm{Id}-A)v+Au$, $w\notin E$, one has $s>0$ and $$\frac{|w-u|}{|w-v|}=\frac qs,\qquad
       \frac{|u-v|}{|w-v|}=\frac1s.                                      \tag{2}$$ The case $u=v$ cannot violate either threshold below.

Fix $r>0$, write $k=e^r$, $\epsilon=k-1$. The points $w\notin E$ violating $\alpha\le r$ are precisely those in a set $$(\mathrm{Id}-A) B_j + A B_i                                        \tag{3}$$ for some $i,j,A$ with $q>ks$; the ones violating $\delta\le r$ use $1>\epsilon s$. Indeed this is (2); taking $s=0$ only adds subsets of $E$. Set (3) is the closed ball with center $C=(\mathrm{Id}-A)c_j+Ac_i$ and radius $R=qR_j+sR_i\ge |C|$. The set of $h$ such that $I(h)$ is outside this ball, with $0$ included, is $$1-2C\cdot h-(R^2-|C|^2)|h|^2>0,$$ a convex set. Intersecting all such sets with $G$ proves that the closed-distance sublevel is convex. Open metric balls are nested unions of the convex sublevels at strictly smaller positive radii.

For odd $n\ge3$, embed the centers in $\mathbb R^{n+1}$ and replace $B_i$ by balls of the same radii in that even-dimensional space. For $w$ in the old space and each pair of balls, the maximum of the first ratio in (1) is $(|w-c_i|+R_i)/(|w-c_j|-R_j)$ and is unchanged. For the second, after maximizing over $u$, the expression is $$\max_{v\in B_j}\frac{|v-c_i|+R_i}{|w-v|}.$$ Given a candidate $v'$ in the enlarged ball, replace $v'-c_j$ by a vector in $\mathbb R^n$ of the same norm and having the same projection on $\mathrm{span}\{c_i-c_j,w-c_j\}$. This is possible since the span has dimension at most two and $n\ge3$. Both distances are preserved. Thus the original sublevels are the even-dimensional inequalities restricted to $G$. In dimension one, if desired, the starlikeness argument below gives intervals for either metric.

# Small Apollonian balls at a puncture

More generally suppose the boundary in the one-point compactification is a finite union of Euclidean spheres of positive radius and at most one point, with at least one such sphere. Translate the chosen interior point to $0$. Each inverted boundary sphere is a sphere of center $c_i$ and radius $R_i>0$, as the original sphere avoids $0$. Represent an isolated point by $R_i=0$. For $h\in G\setminus\{0\}$, $w=I(h)$ is outside every inverted positive-radius sphere: the inverted component contains infinity and cannot cross any boundary sphere. Set $t=|h|$ and $$S_i(h)=\sqrt{1-2c_i\cdot h+|c_i|^2|h|^2}.$$ The largest and smallest values of $t|w-u|$ on the $i$th component are $S_i(h)+R_i t$ and $S_i(h)-R_i t$. Hence $\alpha_G(0,h)<\log k$ is equivalent, for all ordered pairs, to $$F_{ij,k}(h):=(R_i+kR_j)|h|+(S_i(h)-1)-k(S_j(h)-1)<\epsilon,\quad
          \epsilon=k-1.                                                   \tag{4}$$ A singleton paired with itself gives only a tautology in the original ratio and may be dropped. Every remaining coefficient $A=R_i+kR_j$ is bounded below by a positive constant for $1<k<2$. The remaining term $B=(S_i-1)-k(S_j-1)$ vanishes at zero and has uniformly bounded first and second derivatives in a fixed neighborhood of zero.

A positive-radius component paired with itself gives $(1+k)R_i t<\epsilon S_i(h)\le\epsilon(1+|c_i|t)$, so the entire ball lies in $|h|\le C\epsilon$ for all small $\epsilon$, with $C$ independent of $\epsilon$. Choose $\epsilon$ so small that this Euclidean ball also lies in $G$. Each inequality (4) persists on every chord between two points of the metric ball. Otherwise $F=A|h|+B(h)$ attains a maximum $\ge\epsilon$ in the interior of that segment, at a nonzero $h=t e$. Bounded second derivatives give $$\nabla F(h)\cdot e=F(h)/t+O(t)\ge 1/C-O(t)\ge 1/(2C).$$ Since $|\nabla F|$ is uniformly bounded, a unit chord direction $d\perp\nabla F$ has $|d-(d\cdot e)e|\ge c>0$ (project $e$ onto the hyperplane perpendicular to $d$). Along the chord, $$D^2F(h)[d,d]\ \ge\ A c^2/t-O(1)>0$$ for all sufficiently small $\epsilon$, contradicting the maximum. All choices of constants are uniform over the finitely many component pairs. Taking $r_0$ strictly below the threshold so obtained gives convexity for all $0<r\le r_0$. In the punctured unit ball, rotation invariance makes the radius depend only on $|x|$ before translating the center.

# Star centers

If $G$ is starlike about $x$, the similarity $T_t(z)=x+t(z-x)$ has $T_t(G)\subset G$ for $0<t\le1$. For $d=\delta$ (or $\alpha$), (1) and similarity invariance imply $$d_G(x,T_t y)\le d_{T_t G}(x,T_t y)=d_G(x,y).$$ This says exactly that each open ball centered at $x$ is starlike about $x$.

# Related work and scope

Klén (Klén 2013), who thanks Matti Vuorinen for posing the open problem, obtained sharp results for certain punctured domains, proved strict starlikeness for Apollonian balls centered at a star center, and established a sharp convexity threshold for the *Seittenranta* metric on the punctured ball. The small-radius proof above concerns the *Apollonian* metric there and does not determine its sharp threshold. The convex-domain result has no radius restriction. The domain-monotonicity and similarity argument for starlikeness is elementary; the main point is the common convexity mechanism (2)–(3).

# AI Usage

OpenAI Dot developed the inversion and two-similarity argument, the odd-dimensional reduction and the punctured-domain curvature estimate. Preliminary numerical scans tested polygonal domains but are not used in the proof.

# AI Reviewers

An independent OpenAI Dot review checked all four original clauses, inversion of the compactified complement and its extrema, the two-similarity forbidden balls, the odd-dimensional reduction, the local chord Hessian estimate, and star-center monotonicity. No human review or proof-assistant verification is claimed.





Klén, Riku. 2013. “Local Convexity Properties of Balls in Apollonian and Seittenranta’s Metrics.” *Conformal Geometry and Dynamics* 17: 133–44. <https://doi.org/10.1090/S1088-4173-2013-00257-9>.




