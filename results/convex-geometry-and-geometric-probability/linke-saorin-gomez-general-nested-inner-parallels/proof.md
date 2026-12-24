# The original question and statement

For compact convex bodies $K,E\subset\mathbb R^n$ with nonempty interiors, take $0\in\operatorname{int} E$. Set $$r=\max\{t:\exists x,\ x+tE\subset K\},\qquad
K_t=K\ominus tE=\{x:x+tE\subset K\},\quad 0\le t\le r .$$ This is the positive-inward convention; the original sources use $K_{-t}$. The terminal body $K_r$ can be lower-dimensional, but $K_t$ has interior for $t<r$. We write $h_L$ for the support function and $$N_L(x)=\{u:u\cdot(z-x)\le0\text{ for all }z\in L\}$$ for the normal cone. Let $U(L)$ be the customary $0$-extreme unit normal directions: $u$ belongs to $U(L)$ if no positive decomposition into two independent normal vectors sharing a support point exists. Let $$F_E(L)=\{y:y\cdot v\le h_E(v)\ \forall v\in U(L)\},
\qquad F_t=F_E(K_t).$$ These are the relative form bodies. Integrals of such bodies are defined by integration of support functions.

Sangwine-Yager [@sangwine] proved that $K\supseteq K_r+\int_0^r F_t\,dt$, with equality if $\overline{U(K_t+F_t)}=\overline{U(K_t)}$ for all $t<r$. Linke and Saorín Gómez [@linke pp. 2,4,11--12 of preprint, Theorem 5.2] characterize the pairwise nested summand property for polytopes and $E=B^n$, and explain the missing arbitrary-body case. The equality-case characterization is explicitly left open in [@saorin pp. 42,47, Theorem 3.1.10]; its Theorems 3.3.17--18 still restrict the converse and nested-summand characterization to polytopes. We resolve these questions.

::: theorem
**Theorem 1**. *For $0\le a<b\le r$, the following five conditions are equivalent.*

1.  *$K_t$ is a Minkowski summand of $K_s$ for every $a\le s\le t\le b$.*

2.  *$K_a=K_b+\int_a^bF_t\,dt$.*

3.  *For every $a\le t<b$ and every $u$, the one-sided loss $$-\frac{d}{dt}_{+}h_{K_t}(u)=h_{F_t}(u).$$*

4.  *For every $a\le t<b$, the one-sided loss as a function of $u$ is a support function.*

5.  *For every $a\le t<b$ and $x\in\partial K_t$, there exists one $y\in F_t$ satisfying $N_{K_t}(x)\subseteq N_{F_t}(y)$. Equivalently, $y\cdot v=h_E(v)$ for all extreme unit rays $v$ of $N_{K_t}(x)$.*

*They imply $K_s=K_t+\int_s^t F_\tau\,d\tau$ for all the pairs in condition 1.*

*If $b=r$ (in particular for the whole interval), they are also equivalent to $$\overline{U(K_t+F_t)}=\overline{U(K_t)}
             \quad (a\le t<r).
\tag{1}$$ For shorter intervals (1) on $[a,b)$ is still necessary. In particular these conditions characterize equality in the classical form-body integral inclusion.*
:::

The local condition 5 expresses the characterization using simultaneous supporting points, rather than testing a derivative or a decomposition. We do not identify pairwise nesting with the weaker property that every $K_t$ is a summand of the original $K$: the latter can hold without the former [@linke Corollary 5.3].

# Regular normals and polar faces

Let $R(L)$ be the unit normals at regular (unique-supporting-hyperplane) boundary points of a full-dimensional convex body $L$. Translate $L$ so $\rho B^n\subset L\subset RB^n$, $\rho>0$. The compact section $$N_L(x)\cap\{w:x\cdot w=1\}$$ is exactly the exposed face of $L^\circ$ exposed by $x\in\partial L$, because $x\cdot w=h_L(w)\ge\rho\|w\|$ on the cone. Its extreme points are extreme points of $L^\circ$ and hence limits of exposed points by Straszewicz's theorem [@schneider]. An exposed point $p$ of $L^\circ$ has a singleton polar face exposed by some nonzero $z$; scaling $z$ to $x'=z/h_{L^\circ}(z)\in\partial L$ makes $N_L(x')$ a ray through $p$. Thus every extreme unit ray of every normal cone of $L$ belongs to $\overline{R(L)}$.

Since $R(L)\subseteq U(L)$ and each $u\in U(L)$ is extreme in the normal cone at any of its support points, this proves $\overline{R(L)}=\overline{U(L)}$. The same approximation of polar extreme points shows that the halfspaces supporting $L$ with directions in $R(L)$ suffice to define $L$. Indeed the radial polar points $v/h_L(v)$ for such directions generate $L^\circ$ by closed convex hull.

Write $F=F_E(L)$. Since $h_E\le R_E$ for some $R_E>0$, we have $(\rho/R_E)F\subset L$, so $F$ is bounded; it contains $E$. The halfspace definition is unchanged on replacing $U(L)$ by $R(L)$ or either closure. It gives $$h_F(v)=h_E(v)\quad(v\in\overline{R(L)}).
\tag{2}$$

# An exact one-sided derivative

For nonzero $u$, choose $x\in L$ supporting $u$. Define $$M_L(u)=\max\left\{\sum_i\alpha_i h_E(v_i):
  \alpha_i\ge0,\ v_i\in N_L(x)\cap S^{n-1},\
  \sum_i\alpha_i v_i=u\right\},
\tag{3}$$ and $M_L(0)=0$. The feasible collections do not depend on the support point: any such collection satisfies $\sum_i\alpha_i h_L(v_i)=h_L(u)$, so equality of the sum of the nonnegative supporting slacks forces each positively weighted direction to support every point supporting $u$. Also $\rho\sum_i\alpha_i\le h_L(u)$. Conic Carathéodory applied to the vectors $(v_i,h_E(v_i))\in\mathbb R^{n+1}$ permits at most $n+1$ terms, preserving both entries of the sum in (3). Compactness therefore proves attainment.

::: lemma
**Lemma 1**. *For every full-dimensional $L$ and every $u$, $$\lim_{\varepsilon\downarrow0}
\frac{h_L(u)-h_{L\ominus\varepsilon E}(u)}{\varepsilon}=M_L(u).
\tag{4}$$*
:::

::: proof
*Proof.* Write $L_\varepsilon=L\ominus\varepsilon E$, defined by $z\cdot v\le h_L(v)-\varepsilon h_E(v)$ for all unit $v$. For small $\varepsilon$, $(1-\varepsilon R_E/\rho)L\subseteq L_\varepsilon\subseteq L$, so the support functions converge. Summing the eroded inequalities along a maximizing collection in (3) proves that the quotient in (4) is at least $M_L(u)$.

For the reverse bound choose $z_\varepsilon$ supporting $u$ in $L_\varepsilon$. The active unit normals $A_\varepsilon$ are compact and each satisfies $z_\varepsilon\cdot v\ge\rho-\varepsilon R_E>0$. Their conic hull is closed, since the coefficient sums of conic combinations are bounded on bounded vector sets. This hull equals $N_{L_\varepsilon}(z_\varepsilon)$. Otherwise separation gives a direction $d$ with $u\cdot d>0$ and $v\cdot d\le0$ for all active $v$; subtracting a sufficiently small multiple of $z_\varepsilon$ makes all active inequalities strict while preserving the positive pairing with $u$. By compactness of the sphere, a sufficiently small step along $d$ is feasible (strict improvement near the active set, uniform slack away from it), contradicting support.

Conic Carathéodory now gives $u=\sum_i\alpha_i^\varepsilon v_i^\varepsilon$ with at most $n$ active vectors and nonnegative coefficients. Then $$h_{L_\varepsilon}(u)=\sum_i\alpha_i^\varepsilon
     \bigl(h_L(v_i^\varepsilon)-\varepsilon h_E(v_i^\varepsilon)\bigr),$$ so the loss quotient is at most $\sum_i\alpha_i^\varepsilon h_E(v_i^\varepsilon)$. The coefficient sums are bounded by $h_{L_\varepsilon}(u)/(\rho-\varepsilon R_E)$. Extract limits along a subsequence attaining the limsup, padding with zero coefficients. Support convergence gives $\sum_i\alpha_i h_L(v_i)=h_L(u)$, hence positive terms are active at $x$ and feasible in (3). The limsup is at most $M_L(u)$. ◻
:::

Erosion obeys $(K_t)\ominus\varepsilon E=K_{t+\varepsilon}$; hence $M_{K_t}$ is the one-sided loss at every $t<r$.

# The form-body and contact criteria

Every vector $u\in N_L(x)$ is a finite nonnegative combination of extreme rays of this cone, using its compact polar base. On the extreme rays (2) holds. Thus sublinearity of $h_F$ and (3) give $$h_F(u)\le M_L(u)\qquad\text{for all }u.
\tag{5}$$ If $M_L$ is a support function $h_Q$, then for every $v\in R(L)$, the regular support point has only a single normal ray, so (3) equals $h_E(v)$. The defining inequalities give $Q\subseteq F$, and (5) then forces $M_L=h_F$.

Moreover $M_L$ is superadditive on each fixed normal cone, by combining maximizing collections. If $M_L=h_F$, it must also be subadditive there, hence additive. Choose a supporting point $y$ of $F$ in a relative interior direction $u_0$ of a fixed nonzero cone $N_L(x)$. For any $v$ in that cone, $u_0-\eta v$ still belongs to the cone for sufficiently small $\eta>0$. Additivity forces $y\cdot v=h_F(v)$, proving the contact condition. The zero cone is trivial. By (2), $y$ saturates all extreme normal directions against $h_E$.

Conversely suppose that a single $y\in F$ saturates all extreme unit rays of a fixed cone $N_L(x)$. Decomposing an arbitrary vector $v$ of the cone into these rays and using sublinearity of $h_E$ yields $y\cdot v\ge h_E(v)$. Consequently every feasible collection in (3) has weighted mass at most $y\cdot u\le h_F(u)$. Together with (5), this proves equality when the contact test holds at all boundary points. It also proves the equivalence of the two versions of the test: the same extreme-ray decomposition gives $y\cdot u=\sum_i\alpha_i h_F(v_i)\ge h_F(u)$, while $y\in F$ gives the reverse inequality. This establishes the pointwise equivalence of conditions 3--5.

In this situation $\overline{U(L+F)}=\overline{U(L)}$. Indeed, for $z=x+y\in\partial(L+F)$ the normal cone is the intersection $N_L(x)\cap N_F(y)$. The restriction of $h_F$ to $N_L(x)$ is linear, so this intersection is an exposed face of $N_L(x)$: it is the zero set of the nonnegative linear form $h_F(u)-y\cdot u$ on the cone. If $z$ is regular, its normal is therefore an extreme ray of $N_L(x)$, in $\overline{R(L)}$ by the polar argument. Conversely every regular normal of $L$ is regular for $L+F$ by taking a regular support point of $L$ and adding a support point of $F$ in the same direction. Taking closures proves the assertion.

# Integration and the converse

For fixed $u$, the function $f(t)=h_{K_t}(u)$ is concave and nonincreasing: convex combinations of eroded bodies are contained in the erosion at the corresponding convex combination of parameters. It is continuous at $0$ by the small-erosion homothety, and at $r$ by nested compactness and $K_r=\bigcap_{t<r}K_t$. Local absolute continuity and (4) yield $$h_{K_s}(u)-h_{K_t}(u)=\int_s^t M_{K_\tau}(u)\,d\tau ,
\tag{6}$$ also at $t=r$ by the limit of the nonnegative integrals.

The regular-normal sets decrease under erosion. For completeness, if $x$ is a regular support point of $K_t$, with $s<t<r$, its unique normal $v$ is an active constraint of the erosion of $K_s$ (by the active-normal argument above, translating the origin to an interior point of $K_t$). Choose $y\in E$ supporting $v$. Then $x+(t-s)y$ supports $v$ in $K_s$. Any other supporting normal there would support $x$ in $K_t$, since $K_t+(t-s)E\subseteq K_s$; thus that point is regular as well. Hence $F_t$ increases and its support functions are measurable. By (5)--(6) they are integrable even up to $r$. Their integrals are finite sublinear homogeneous functions, so define the indicated Minkowski integrals.

Under condition 1, each difference quotient of support functions in (4) is a support function, and its finite pointwise limit remains sublinear. Thus condition 4 holds. Condition 3 directly gives the pair formula by (6), and hence both 1 and 2. Conversely 2 gives zero integral of the nonnegative difference $M_{K_\tau}(u)-h_{F_\tau}(u)$ over $[a,b]$ for every $u$. Its integral is then zero on every subinterval, giving the pair formula and 1.

We have proved that these conditions imply (1) on $[a,b)$. For $b=r$, the converse is precisely the sufficient implication of Sangwine-Yager [@sangwine], as restated for arbitrary gauge in [@saorin Theorem 3.1.10]: apply it to $K_a$ (whose relative inradius is $r-a$). This gives condition 2 and completes the equivalence. The theorem does not require two-sided derivatives at exceptional erosion parameters or a form body at the lower-dimensional kernel.

The recent discussion of $p$-parallel bodies [@recent Eq. (2.7), Theorem 1.5] retains the classical inclusion and gives related derivative bounds; our characterization concerns the ordinary Minkowski sum and the reverse equality implication.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the mathematical proof, checked the source formulations and related literature, and prepared this note.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review independently checked the 2013 and 2018 primary scope, active-normal derivative formula, polar extreme-ray approximation, contact equivalences, and endpoint and integration arguments. No formal verification or human refereeing is claimed.
