# The question and the bounds

The kernel $\ker K$ is the set of points $x\in K$ such that $[x,y]\subset K$ for every $y\in K$. In Problem 6 of his 1968 paper, Melzak fixes $B_s\subset\ker K$ and $K\subset B_t$, with concentric balls and extremal radii $0<s<t$. He asks for lower and upper bounds on the probabilities of a connected and of a simply connected section (Melzak 1968, Problem 6, p. 491).

Write an affine $k$-plane as $H=L+\xi$, where $L\in G(n,k)$, $\xi\in L^\perp$. We take the usual motion-invariant measure $\mu$: Haar probability on $L$ times Euclidean measure on each offset fiber, conditioned on $H\cap K\ne\varnothing$. We consider the probabilities when the events are measurable. This is automatic for the compact semialgebraic examples used below.



**Theorem 1**. *For $1\le k<n$, the two probabilities are between $(s/t)^{n-k}$ and $1$. The upper endpoint is attained. For $2\le k<n$, the lower endpoint is the infimum for both probabilities, even for compact centrally symmetric finite unions of point cones over $B_s$, with exact kernel inradius $s$ and circumradius $t$. The same statements hold if cutting means meeting the ambient interior.*



This treats ordinary two-planes and hyperplanes. The whole plane in dimension two gives probability $1$. For the line interpretation in dimension two, we give the bounds but do not claim that the lower bound is sharp. Melzak specifies neither the plane measure nor the dimension of the plane in Problem 6.

Let $c=n-k$ and put $M_r=\omega_c r^c$, the measure of planes of distance less than $r$ from the common center. When $|\xi|<s$, the point $\xi$ is a star center of the section, hence the section is contractible. When $|\xi|>t$, the section is empty. Fixed-distance levels have zero $\mu$-measure, so division gives $M_s/M_t=(s/t)^c$. A centered ellipsoid with shortest semiaxis $s$ and longest semiaxis $t$ has the exact radii and convex sections, attaining $1$.

# Sharpness through isolated grazing cones

For a point $p\in tS^{n-1}$, put $C(p)=\operatorname{conv}(B_s\cup\{p\})$. Choose independent uniform $p_1,\ldots,p_N$ on that sphere and put $K_N=\bigcup_j(C(p_j)\cup C(-p_j))$. Almost surely all $2N$ tips are distinct. They give circumradius $t$, and $B_s\subset\ker K_N$.

The kernel has no larger inscribed ball, even off center. Take a tangent plane $a\cdot x=s$ to $B_s$ through one tip $p$, with $|a|=1$. Every other cone misses a neighborhood of $p$: all of its points other than its own tip have norm strictly less than $t$. Choose $y$ on the open segment $(sa,p)$ in that neighborhood. The plane supports $C(p)$ at $y$. For $a\cdot z>s$, the segment from $y$ toward $z$ immediately leaves the supporting halfspace and thus locally leaves $K_N$. Such $z$ cannot belong to the kernel. Opposite symmetry gives the other halfspace, so the kernel lies in a slab of width $2s$.

Fix $H=L+\xi$ at distance $s<d=|\xi|<t$ and write $e=\xi/d$. Say a tip $p$ is grazing if its projection to $L^\perp$ has the form $$(1+\eta)\xi+w,\qquad
 \varepsilon\le\eta\le2\varepsilon,\quad
 w\perp e,\quad |w|\le s\varepsilon/4 .$$ The projection of a uniform sphere point to $L^\perp$ has density proportional to $(t^2-|v|^2)^{k/2-1}$ on $|v|<t$, by spherical coordinates. This is positive and continuous near $\xi$; the cylinder above has $c$-volume proportional to $\varepsilon^c$, including when $c=1$. Thus the probability of grazing is comparable to $\varepsilon^c$, for fixed $H$. Also $C(p)$ meets $H$ in ambient interior: take $x=-w/\eta\in\operatorname{int}B_s$; the point $(p+\eta x)/(1+\eta)$ projects to $\xi$.

Every point $z=(1-\lambda)p+\lambda x$ in such a cone section, with $x\in B_s$, satisfies $$\lambda\big((1+\eta)d-e\cdot x\big)=\eta d.$$ Hence $\lambda\le 2d\varepsilon/(d-s)$, so $|z-p|=O_H(\varepsilon)$ and $|z|\ge t-O_H(\varepsilon)$. If $z=(1-\beta)q+\beta y$ also belongs to another tip cone, with $y\in B_s$, then $|z|\le t-\beta(t-s)$. It follows that $\beta=O_H(\varepsilon)$ and $|p-q|=O_H(\varepsilon)$. In particular opposite paired tips cannot satisfy this proximity when $\varepsilon$ is small.

Take $\varepsilon=N^{-\alpha}$ with $$\frac{2}{c+n-1}<\alpha<\frac1c ,$$ which is possible precisely when $k>1$. There is a grazing tip with probability tending to one, since $N\varepsilon^c\to\infty$. A sphere cap of radius $O_H(\varepsilon)$ has probability $O_H(\varepsilon^{n-1})$. For tips with distinct sample indices, apply this bound conditionally on the grazing tip. A union bound, including both signs of each sample, shows that the probability of any grazing tip having a different nearby tip is $O_H(N^2\varepsilon^{c+n-1})=o(1)$. Finally, choose a fixed small $\eta_0>0$ with $(1+2\eta_0)d<t$. The same projection cylinder with $\eta_0$ instead of $\varepsilon$ has fixed positive probability, gives a cone cutting $H$ through interior, and is disjoint from the shrinking grazing cylinder. With probability tending to one, some sample lies there. The grazing cone section is therefore a nonempty compact part separated from all other cone sections, at least one of which is nonempty. Both parts meet through ambient interior. Thus $K_N\cap H$ is disconnected with probability tending to one.

Let $E_N$ be the measure of planes in $s<|\xi|<t$ for which this disconnection has not been established, counting missed planes as well. The incidence conditions for finitely many closed convex sections are measurable: nonempty sections and their intersections give a finite intersection graph; requiring an interior cut is also a measurable condition. The annulus has finite measure, so Fubini and dominated convergence give $\mathbb E E_N\to0$. Choose distinct-tip deterministic samples with $E_N\to0$. For these samples the cutting measure is at least $M_t-E_N$, and the measure of cutting planes with connected section is at most $M_s+E_N$. The simply connected event is contained in the connected event. The conditional probabilities both tend to $M_s/M_t$, as desired.

# Related work

Melzak’s earlier study describes kernels by tangent halfspaces and constructs nearly spherical star-shaped bodies with prescribed kernel (Melzak 1959, Theorems 2–3). The new point here is that a sparse random selection of grazing cone sections controls the conditional probability while preserving both exact radii.

# AI Usage

OpenAI Dot located the question, derived the isolated grazing-cone construction and exponent window, proved the kernel and probability estimates, and drafted this note.

# AI Reviewers

An independent OpenAI reviewer checked the primary question and its plane convention, the exact kernel slab, the projected-sphere and spherical-cap estimates, the separation argument, and the limiting probability bounds.





Melzak, Z. A. 1959. “A Class of Star-Shaped Bodies.” *Canadian Mathematical Bulletin* 2 (3): 175–80. <https://doi.org/10.4153/CMB-1959-023-6>.





———. 1968. “More Problems Connected with Convexity.” *Canadian Mathematical Bulletin* 11 (4): 489–94. <https://doi.org/10.4153/CMB-1968-058-0>.




