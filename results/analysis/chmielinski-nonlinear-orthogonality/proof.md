For a map $f:\mathbb R^d\to\mathbb R^d$, consider the condition $$\label{eq:defect}
 x\perp y\quad\Longrightarrow\quad
 |\langle f(x),f(y)\rangle|\leq\varepsilon\|f(x)\|\,\|f(y)\|,
 \qquad 0\leq\varepsilon<1.$$ An *exact* map satisfies this condition with $\varepsilon=0$. No continuity, additivity or injectivity is imposed on an exact map. A relative correction of size $\delta$ is an exact $g$ such that $$\label{eq:correction}
 \|f(x)-g(x)\|\leq\delta\min(\|f(x)\|,\|g(x)\|)\qquad(x\in\mathbb R^d).$$ Chmieliński (Chmieliński 2008, Problem 8.1, p. 155) presented the linear estimate with constant $$\delta=1-\sqrt{\frac{1-\varepsilon}{1+\varepsilon}}.$$ He asked whether “the linearity can be omitted in the above statement (both in assumption and in assertion)”. Turnšek also posed the nonlinear approximation question (Turnšek 2010, Question 2, p. 180). Its answer depends on dimension even if we only ask for *some* $\delta(\varepsilon)\to0$.



**Theorem 1**. *In the real plane the least correction size that works for every map satisfying <a href="#eq:defect" data-reference-type="eqref" data-reference="eq:defect">[eq:defect]</a> is $$2\sin\!\left(\tfrac12\arcsin\varepsilon\right)
 \qquad(0\leq\varepsilon<1/\sqrt2).$$ In each fixed dimension $d\geq3$ there is $c_d>0$ such that for every $0<\varepsilon<1$ some homogeneous Lipschitz map $f:\mathbb R^d\to\mathbb R^d$ satisfies <a href="#eq:defect" data-reference-type="eqref" data-reference="eq:defect">[eq:defect]</a>, has $\sup_{\|x\|=1}\|f(x)\|=1$, and obeys $$\sup_{\|x\|=1}\|f(x)-g(x)\|\geq c_d$$ for every exact map $g$. In particular no vanishing relative correction modulus exists in these dimensions.*



In dimension one <a href="#eq:defect" data-reference-type="eqref" data-reference="eq:defect">[eq:defect]</a> implies exactness: $f(0)=0$ by setting $x=y=0$, and every orthogonal pair contains $0$. The examples for $d\geq3$ vanish on open parts of the sphere; we do not address uniformly nonvanishing maps there.

# The plane: independent perpendicular pairs

Use the angular distance $d([u],[v])=\arccos|\langle u,v\rangle|$ on projective rays, for unit representatives. Rays in $\mathbb R^2$ form a circle of circumference $\pi$. Each input ray $L$ has exactly one perpendicular ray $L^\perp$. If the images of one of these rays vanish identically, leave the map unchanged on their union. Otherwise let $A$ be the set of output rays from nonzero images on $L$, and let $B$ be the output rays on $L^\perp$ rotated through $\pi/2$. Every cross distance between $A$ and $B$ is at most $\eta=\arcsin\varepsilon$.

Choose $b_0\in B$ as angular origin. Lift $A$ to $[-\eta,\eta]$; fixing any element of $A$ shows that $B$ lifts to $[-2\eta,2\eta]$. Every lifted cross difference has absolute value at most $3\eta<\pi-\eta$, since $\eta<\pi/4$. Thus every such difference is actually at most $\eta$ in absolute value. Two elements on the same side are at distance at most $2\eta$ on the line. The midpoint between the infimum and supremum of all lifted angles is therefore within $\eta$ of every element. Move the images on $L$ to this ray and those on $L^\perp$ to its perpendicular, keeping each norm and taking the nearer sign; leave zero images zero. The change is at most $2\sin(\eta/2)$ times the original norm. The choices for different unordered pairs of input rays are independent.

For sharpness assign unit outputs of angles $-\eta,\eta$ at the inputs $e_1,2e_1$, respectively, assign $e_2$ at $e_2$, and set $f=0$ elsewhere. This has defect $\varepsilon$. Any finite relative correction must be nonzero at these three inputs, with the first two outputs lying on the same ray perpendicular to the third. Their original projective separation is $2\eta$, so one direction moves by at least $\eta$. Changing the norm cannot improve the required bound: if $\|v\|=\|s\|=1$, $r>0$, then $$\|v-rs\|^2=(1-r)^2+r\|v-s\|^2
       \ \geq\ \min(1,r)^2\|v-s\|^2.$$ This proves equality. For $0<\varepsilon<1/\sqrt2$ the proposed linear constant is smaller than $\varepsilon$, while the plane’s sharp constant is larger.

# An angle forced by orthogonality

A projective point $[x]$ is a line through the origin in $\mathbb R^3$. Represent the projective line through two points of the real projective plane by its normal ray. Point–line incidence then becomes orthogonality. A finite list of incidences will force the angle, up to sign, between two designated rays in every nearby exact realization.

We use the classical harmonic conjugate and its orthogonal-bisector characterization (see, for instance, Pitowsky’s discussion of Solèr’s axiom (Pitowsky 2006)). Given distinct collinear projective points $a,b,c$, choose $p$ outside their line and $q$ on $pc$ different from $p,c$. Introduce $$x=aq\cap bp,\qquad y=bq\cap ap,\qquad d=xy\cap ab .$$ Include the normal rays of the lines used, with all the indicated incidences. In homogeneous coordinates with $a,b,p$ as projective basis, rescalings give $c=[1,1,0]$, $q=[1,1,1]$. Thus $x=[0,1,1]$, $y=[1,0,1]$, and $d=[1,-1,0]$. In particular if $c=[s a_0+t b_0]$ in terms of representatives, then $d=[s a_0-t b_0]$, the harmonic conjugate of $c$ relative to $(a,b)$. This conclusion holds in any exact placement in which the construction stays nondegenerate: distinct points determine a unique line, and distinct lines a unique intersection.

In the horizontal plane put $$A=[1,0,0],\ B=[0,1,0],\ D=[1,1,0],\
 E=[1,-1,0],\ A_+=[1,2,0],\qquad Z=[0,0,1].$$ Include orthogonality to $Z$ for the five horizontal rays, and $A\perp B$, $D\perp E$. Add the incidences making $E$ the harmonic conjugate of $D$ relative to $(A,B)$, and $A_+$ the harmonic conjugate of $A$ relative to $(D,B)$. For both constructions choose $p=Z$ and $q=[c_0+e_3]$, where $c_0$ is the displayed representative of the corresponding horizontal point $c$. These choices give distinct points and lines at each required join and intersection; the coordinate calculation above verifies the outputs. Let $S$ be the finite set of all rays obtained, including line normals, identifying any coincident rays.

In an exact nondegenerate placement choose orthonormal representatives $a,b$ for the two input rays in the plane perpendicular to the image of $Z$. Write the image of $D$ as $[sa+tb]$. The image of $E$ is then $[sa-tb]$, so $D\perp E$ implies $s^2=t^2$. Thus the image of $D$ is $[a+\sigma b]$ for $\sigma=\pm1$; the second conjugation gives $[a+2\sigma b]$ as the image of $A_+$. The signed angle from $A$ to $A_+$ in that plane must be $\pm\theta$ modulo $\pi$, where $\theta=\arctan 2$. All required nondegeneracies persist within some angular distance $\rho>0$ of $S$, and within that same distance of any rotated copy, since only finitely many distinctness and nonincidence conditions are used.

# Perturbing a chain of angles

Write $R_\alpha$ for rotation by $\alpha$ about the vertical axis and $R=R_\theta$. We have $A_+=RA$. Also $\theta/\pi$ is irrational: $2\cos(2\theta)=-6/5$ is rational but not an integer, whereas the sum of a root of unity and its inverse is an algebraic integer.

Fix $N$ and consider all the rays $$U_N=\bigcup_{j=0}^{N-1}R^j S,\qquad \eta_N=\frac{\pi}{2N}.$$ Group the nonvertical rays of $S$ into orbits for the integer powers of $R$, choosing one representative $w_\ell$ from each class, with $A$ representing its own class. For each nonvertical $a\in S$ there is a unique offset $h_a\in\mathbb Z$ such that $a=R^{h_a}w_\ell$: no nonvertical ray is periodic. Assign image rays by $$Y(R^j a)=R_{\theta+\eta_N}^{\,j+h_a}w_\ell,\qquad Y(Z)=Z.$$ This agrees on all overlaps. Each image copy differs from $R_{\theta+\eta_N}^{\,j}S$ by at most $H\eta_N$, where $H=\max|h_a|$. In particular $Y(R^j A)=R_{\theta+\eta_N}^{\,j}A$ also for the terminal ray $j=N$.

We need to bound the defect on *every* perpendicular pair, including pairs not explicitly used in our construction. For two unit orbit representatives, with horizontal radii $r_\ell,r_m>0$ and heights $z_\ell,z_m$, the scalar product after a relative rotation through $s\theta$ has the form $$z_\ell z_m+r_\ell r_m\cos(\alpha_{\ell m}+s\theta).$$ For each pair it vanishes for at most two integers $s$, since $s\theta$ never repeats modulo $2\pi$. Over all pairs the absolute values of these exceptional integers have a fixed finite bound $C$, independent of $N$. After the perturbation, any such product has magnitude at most $C\eta_N$. Orthogonality to the vertical ray is preserved identically.

Choose $\beta>0$ so small that $2\beta<\rho$ and $4\beta<\min(\pi/2,\gamma/2)$, where $\gamma=\min(2\theta,\pi-2\theta)$ separates the two branches. Suppose an exact orthogonality assignment $P$ on $U_N$ is within $\beta$ of $Y$ everywhere. A single rotation of angle at most $\beta$ takes $P(Z)$ onto $Z$; afterwards the angular errors are at most $2\beta$. The designated endpoints of all copies now lie in the same horizontal plane. For $N$ large we have $2\beta+H\eta_N<\rho$, so all copies are nondegenerate. In each copy the exact angular increment is $\pm\theta$. It is within $4\beta$ of $\theta+\eta_N$ because the two endpoint errors are at most $2\beta$. As $\eta_N<\gamma/2$, the negative branch is impossible. Summation gives $P(R^N A)=R^N P(A)$ in the projective circle. But $$d\big(Y(R^N A),R^N A\big)=\pi/2
 \leq d\big(Y(R^N A),P(R^N A)\big)+d\big(P(A),A\big)
 \leq4\beta,$$ a contradiction.

# From rays to Lipschitz maps

For each ray in $U_N$ choose a unit representative $u$ and a unit representative $y_u$ of $Y([u])$. Take disjoint caps about all $\pm u$, so small that whenever two indexing rays are not orthogonal, points in their caps are never orthogonal. This includes two caps belonging to the same indexing ray and follows by finiteness. Choose a smooth bump supported in the positive cap with maximum $1$ at $u$, and let $\varphi_u$ be its odd extension to the opposite cap. Put $f_N(0)=0$ and $$f_N(x)=\|x\|\sum_{[u]\in U_N}\varphi_u(x/\|x\|)\,y_u
 \quad(x\ne0).$$ At most one term is nonzero. The map has unit supremum on the sphere and defect at most $C\eta_N$. It is smooth on the sphere and its odd homogeneous extension is globally Lipschitz, by $\|x\|\|x/\|x\|-y/\|y\|\|\leq2\|x-y\|$ for $0<\|x\|\leq\|y\|$. If an exact map were uniformly closer than $\sin\beta$ on the sphere, it would be nonzero at every center $u$ and its output ray there would be within $\beta$ of $[y_u]$ (the distance from $y_u$ to the competing line is the sine of that angle). These rays would give the impossible exact assignment above. This proves the theorem in $\mathbb R^3$.

For fixed $d>3$, include the additional input rays $[e_4],\ldots,[e_d]$, each assigned to itself. They are perpendicular to one another and to all chain rays, so no additional defect is incurred. In an exact nearby assignment their images form an orthogonal $(d-3)$-frame of rays. A rotation arbitrarily close to the identity takes that frame to the coordinate frame when the input error is sufficiently small: choose the signs near $e_i$, complete the frame by applying Gram–Schmidt to the projected $e_1,e_2,e_3$, and use continuity. The chain is then in the original three-space. Choose the initial angular tolerance (depending only on $d$) small enough that the aligned rays are within the forbidden three-dimensional tolerance $\beta$. The cap construction on $S^{d-1}$ now proves the claim.

#### Related work.

Turnšek (Turnšek 2007) establishes linear orthogonality stability; Chmieliński (Chmieliński 2006) treats maps phase-equivalent to linear or conjugate-linear maps. Cuesta and Wolf (Cuesta and Wolf 2019) give a dimension-dependent obstruction for approximate preservation of transition probabilities on complex projective spaces, where exact projective rigidity is available (Pankov and Vetterlein 2020). Our construction uses neither nonvanishing on every ray nor increasing dimension. Chawin and Haviv (Chawin and Haviv 2025, sec. 3) study graph representations subject to nearly orthogonal edge constraints. Here the graph itself already has an exact representation in the required dimension; it is a specified approximate representation that has no nearby exact correction.

#### AI Usage.

OpenAI Dot developed the finite ray construction, its angular perturbation and cap extension, derived the sharp planar modulus, and checked the question and related literature.

#### AI Reviewers.

A separate OpenAI Dot review checked the source question, the sharp planar estimate, the harmonic-conjugate construction, all unintended orthogonalities and point identifications, accumulation of the endpoint rotation, the cap extension, and the higher-dimensional frame argument. No human review or proof-assistant verification is claimed.





Chawin, Dror, and Ishay Haviv. 2025. “New Hardness Results for Low-Rank Matrix Completion.” In *50th International Symposium on Mathematical Foundations of Computer Science*, 345:37:1–18. LIPIcs. <https://doi.org/10.4230/LIPIcs.MFCS.2025.37>.





Chmieliński, Jacek. 2006. “Orthogonality Preserving Property, Wigner Equation, and Stability.” *Journal of Inequalities and Applications* 2006: 76489. <https://doi.org/10.1155/JIA/2006/76489>.





———. 2008. “Report of Meeting: 12th International Conference on Functional Equations and Inequalities, będlewo, September 7–14, 2008.” *Annales Academiae Paedagogicae Cracoviensis, Studia Mathematica* 7: 125–59. <https://rep.up.krakow.pl/xmlui/handle/11716/9953>.





Cuesta, Javier, and Michael M. Wolf. 2019. “Are Almost-Symmetries Almost Linear?” *Journal of Mathematical Physics* 60: 082101. <https://doi.org/10.1063/1.5087539>.





Pankov, Mark, and Thomas Vetterlein. 2020. “A Geometric Approach to Wigner-Type Theorems.” <https://arxiv.org/abs/2012.02063>.





Pitowsky, Itamar. 2006. “Quantum Mechanics as a Theory of Probability.” In *Physical Theory and Its Interpretation*, 213–40. Springer. <https://arxiv.org/abs/quant-ph/0510095>.





Turnšek, Aleksej. 2007. “On Mappings Approximately Preserving Orthogonality.” *Journal of Mathematical Analysis and Applications* 336: 625–31. <https://doi.org/10.1016/j.jmaa.2007.03.016>.





———. 2010. “Stability of Mappings Approximately Preserving Orthogonality and Related Topics.” In *Functional Equations, Difference Inequalities and Ulam Stability Notions*, edited by John Michael Rassias, 177–89. Nova Science Publishers.




