# The question

For a bounded planar domain $\Omega$, a $p$-Cheeger set minimizes $P(E)/|E|^p$ over positive-area measurable $E\subset\Omega$ of finite full Euclidean perimeter. A domain has no necks of radius $r$ if the centers of any two radius-$r$ disks inside it can be joined by a path of such centers. In (Caroccia and Saracco 2023, sec. 4.1, p. 13 of version 1), Caroccia and Saracco ask whether the area of a $p$-Cheeger set is unique for $p>1$ in a Jordan domain without necks at each radius up to the inradius. They suggest a thin rectangular arm as a source of a linear interval in the isoperimetric profile, but do not give a nonuniqueness counterexample.



**Theorem 1**. *The polygonal domain $$\Omega=\operatorname{int}\bigl(([-2,0]\times[-2,2])
       \cup([0,2]\times[-1/4,1/4])\bigr)$$ has no necks at any radius up to its inradius. There is a $p>1$ for which it has $p$-Cheeger sets of two different areas.*



# The profile of the domain

Write $a=1/4$, $L=2$, and $M=|\Omega|=9$. Horizontal slices of $\Omega$ are $(-2,L)$ for $|y|<a$, $(-2,0)$ for $a\le |y|<2$, and empty otherwise. Suppose $(x,y)$ is an admissible disk center. At opposite vertical offsets $b$ and $-b$ in the disk, the horizontal half-widths agree. Both slices of the disk fit if they fit in the shorter host interval, namely the one at height with absolute value $|y|+|b|$. Moving $(x,y)$ towards $(x,0)$ can only relax these constraints. At height zero the allowed centers form an interval, by intersecting the horizontal slice constraints. This proves the no-neck assertion for every radius.

The inradius $R$ is at least one, since the main rectangle contains a unit disk. Also $R\le1+a^2/4$: a disk of radius $r>1$ must cross $x=0$ and its center must have $x<0$. Its half-chord there is $\sqrt{r^2-x^2}$, so $x^2\ge r^2-a^2$, while containment to the right of $x=-2$ gives $-x\le2-r$. Squaring yields the bound.

At radius $a$ the disk centers are given by $$\begin{array}{c|c}
 -2+a\le x\le -a & |y|\le 2-a\\
 -a<x<0 & |y|\le a-\sqrt{a^2-x^2}\\
 0\le x\le L-a & y=0 .
\end{array}$$ The first case is controlled by the larger rectangle. In the middle, the distance to the prohibited quadrant beyond $x=0$, on the nearer side of the arm, is $\sqrt{x^2+(a-|y|)^2}$ for $|y|\le a$, and $|x|$ otherwise. In the arm the width forces $y=0$. Thus the radius-$a$ erosion consists of the closure of its interior and one segment of positive length attached at $(0,0)$.

Let $I(v)$ denote the least perimeter for area $v$ in $\Omega$. The no-neck profile theorem of Leonardi and Saracco (Leonardi and Saracco 2022, Theorem 2.3 and Remark 4.9) gives a linear part $$I(v)=\kappa v+b\quad(V_0\le v\le V_1),\qquad \kappa=1/a=4 .$$ Here $V_0$ is the area swept by radius-$a$ disks over the closure of the interior of the erosion, and $V_1$ is the area swept when the attached segment is included. In particular $V_0\ge (2-2a)(4-2a)=21/4>\pi R^2$. The added disks extend into the arm beyond $x=a$, so $V_1>V_0$. Finally every disk center is at distance at least $\sqrt2 a$ from $(-2,2)$, leaving an interior corner patch outside the union; thus $V_1<M$.

# A crossover of global minima

At $p=1$ the minimum $h$ of $I(v)/v$ is at most $2$, by the unit disk. All minimizing areas lie strictly below $V_0$. Indeed the profile is convex above $\pi R^2$ and has derivative $\kappa$ at $V_0$ (Leonardi and Saracco 2022, Theorem 2.5 and Remark 4.6). Since $\kappa>h$, the function $I(v)-hv$ is strictly increasing past $V_0$ and cannot attain its minimum at $V_0$ either.

For $p>1$, no $v\in(V_0,V_1)$ minimizes the quotient. On the linear part, the derivative of $(\kappa v+b)/v^p$ has the sign of $$(1-p)\kappa v-pb,$$ which decreases strictly with $v$. An interior stationary point is therefore a maximum. For sufficiently large $p$, every minimizer has area greater than $V_1$: for $v\le V_1$, the isoperimetric inequality gives $I(v)/v^p\ge2\sqrt\pi V_1^{1/2-p}$, which eventually exceeds $P(\Omega)/M^p$.

Fix a finite exponent $p_1$ at which that strict comparison holds. For $p\in[1,p_1]$ the isoperimetric bound tends uniformly to infinity as $v\downarrow0$, so a single $\varepsilon>0$ excludes $v<\varepsilon$ for all these exponents. The profile is continuous on $[\varepsilon,M]$ (Leonardi and Saracco 2022); continuity at $M$ also follows from inner rescalings about $(-1,0)$ and lower semicontinuity of perimeter. The minimum over $[\varepsilon,V_0]$ and the minimum over $[V_1,M]$ are continuous functions of $p$. Their ordering is strict and opposite at $1$ and at $p_1$. They agree at some $p_*\in(1,p_1)$, where no area in the gap can do better. Fixed-area perimeter minimizers exist, so the two minima yield $p_*$-Cheeger sets of distinct areas.

# AI Usage

OpenAI Dot developed the explicit polygon, checked the erosion at all radii, and derived the global crossover from the established profile theorem and the original authors’ thin-arm suggestion. No computer certificate or formal proof software was used.

# AI Reviewers

An independent OpenAI reviewer checked the source question, all disk-center and erosion constraints, the profile theorem’s hypotheses, and the global comparison of both volume ranges.





Caroccia, Marco, and Giorgio Saracco. 2023. “Isoperimetric Sets and $p$-Cheeger Sets Are in Bijection.” *Journal of Geometric Analysis* 33: 129. <https://doi.org/10.1007/s12220-022-01157-x>.





Leonardi, Gian Paolo, and Giorgio Saracco. 2022. “The Isoperimetric Problem in 2d Domains Without Necks.” *Calculus of Variations and Partial Differential Equations* 61: 56. <https://doi.org/10.1007/s00526-021-02153-9>.




