# Original question

> “Prove or disprove that if the pedal triangle of any triangle $T$, if it exists, is a billiard triangle in $T$, then $M$ is an ellipse.” *Lángi (Lángi 2011, 4, Question 2); Question 1 in the revised manuscript.*

The journal article appeared in 2013 (Lángi 2013). This is the question about pedal triangles, not the paper’s theorem about angular bisectors.

#### Set-up.

Write $F=\|\cdot\|$ and $g(x)=DF(x)$ for $x\ne0$. The gradient is continuous, odd, and homogeneous of degree zero under positive scaling. Strict convexity gives each nonzero linear functional a unique maximizing point on the unit ball. Consequently $g$ maps the positive rays bijectively to the dual unit circle. For $x\ne0$, $x\perp_B d$ means $g(x)(d)=0$. The foot on a line of direction $d$ is the oblique projection along its Birkhoff normal. That direction is unique: take the unit maximizing point of either nonzero functional annihilating $d$. It varies continuously with the line direction, by compactness and uniqueness. Thus the feet vary continuously. In Lángi’s billiard definition, if the rays from a bounce to the other orbit vertices have vectors $r,s$, then $$\bigl[g(r)+g(s)\bigr](d)=0
  \tag{1}$$ by differentiation of the sum of the two distances along the side. We use (1) only when all three feet are distinct and in open sides; the limiting triangles need not have billiard pedal triangles.

# The triangle condition forces symmetric orthogonality

Take unit $u,v$ with $u\perp_B v$, and use them as the coordinate basis. Then $g(u)=(1,0)$, and only $\pm u$ attain the bounds $x=\pm1$ on the unit ball. If $n=(n_x,n_y)$ maximizes $y$, then $n_y\ge1$ because $v$ is a unit point and $|n_x|<1$. The foot of $v$ on the $u$-axis is $\alpha u$, with $\alpha=-n_x/n_y$, since $n$ is normal to $u$. If $v\not\perp_B u$, then $\alpha\ne0$, and replacing $v$ by $-v$ if necessary gives $0<\alpha<1$.

Consider $A=0,B=u+\varepsilon v,C=v$ with $\varepsilon>0$ small. The foot $h_B$ on $AC$ is $\varepsilon v$; the foot $h_C$ on $AB$ tends to $\alpha u$. The limiting foot $h_A^0$ on $[u,v]$ is interior: in direction $v-u$ the norm derivatives at the endpoints are $-1$ and $1-g(v)(u)>0$. The second inequality follows from strict convexity because $u\ne v$ are unit points. Thus all three feet are interior for small positive $\varepsilon$. Apply (1) at $h_B$, with $d=v$, and let $\varepsilon\to0$. Since $g(\alpha u)(v)=0$, we get $g(h_A^0)(v)=0$. This would place $h_A^0$ in the unique normal direction $u$, although it lies strictly inside $[u,v]$. Therefore $v\perp_B u$.

# A second limit forces each axial reflection

Again take these unit basis vectors. Now $g(v)=(0,1)$ as well. Each component of $g(x,y)$ has the sign of the corresponding coordinate: for a fixed nonzero other coordinate this follows from strict convexity in that coordinate, with derivative zero on the opposite axis. The axes themselves follow by homogeneity.

For small $\eta>0$, set $w_\eta=(\eta,1)$. A normal to $w_\eta$ is $n_\eta=(1,-\rho_\eta)$, where $\rho_\eta>0$ and $\rho_\eta\to0$: the unit point maximizing $x-\eta y$ tends to $u$, and it has $y<0$, as otherwise the maximum is attained at $u$, whose unique normal functional is horizontal. Rescale its positive first coordinate to one.

Fix $\lambda>0$ and use the triangle $A=0,B=u,C=\lambda w_\eta$. The two near-apex feet are $$h_C=(\lambda\eta,0),\qquad h_B=b_\eta(\eta,1),\qquad
 b_\eta=\frac{\rho_\eta}{1+\eta\rho_\eta},$$ by projection along $v$ and $n_\eta$, respectively. Both are inside their sides for small positive $\eta$. The limiting foot $h_A^0(\lambda)$ on $[u,\lambda v]$ is interior, because the derivatives in direction $\lambda v-u$ at its two endpoints are $-1,\lambda$. Hence all three feet are interior and distinct for small $\eta$. Let $g(h_A^0(\lambda))=(\alpha_\lambda,\beta_\lambda)$, both components strictly positive. For $r_\eta=h_C-h_B=(\eta(\lambda-b_\eta),-b_\eta)$, (1) at $h_C$ and $h_B$, respectively, gives $$g(r_\eta)(u)=g(h_A-h_C)(u),\qquad
 g(r_\eta)(w_\eta)=-g(h_A-h_B)(w_\eta).
 \tag{2}$$ Along a subsequence independent of $\lambda$, let $b_\eta/\eta\to k\in[0,\infty]$. With $\lambda=1$, the endpoint $k=0$ would give $0=-\beta_1$ in the second equation of (2), and $k=\infty$ would give $0=\alpha_1$ in the first. Thus $0<k<\infty$. Using this same subsequence for every fixed $\lambda>0$ gives $$g(\lambda,-k)=(\alpha_\lambda,-\beta_\lambda).$$ The reflected covector is $g(h_A^0(\lambda))$, also on the dual unit circle. The rays $(\lambda,-k)$ cover the fourth quadrant, and the coordinate-sign property and bijection for $g$ give all dual boundary points in that quadrant. Their reflections give the entire first quadrant of the dual unit circle, since each positive ray meets it only once. Central symmetry and continuity give the other quadrants and axes. By duality the original unit ball is invariant under the map $(x,y)\mapsto(x,-y)$ in the $u,v$ basis.

Since $u$ was arbitrary, the unit ball $M$ admits a linear reflection fixing any prescribed line. Let $Q=\int_M xx^\top\,dx$ in fixed Euclidean coordinates. It is positive definite, and any linear symmetry $R$ of $M$ has $|\det R|=1$ and $RQR^\top=Q$. Thus the conjugated reflections of $Q^{-1/2}M$ are ordinary Euclidean reflections about every line, so that body is a disk. This proves $M$ is an ellipse.

Conversely, an elliptical norm is linearly isometric to the Euclidean norm. For every triangle with three distinct interior pedal feet, the Euclidean pedal triangle is the classical Fagnano orbit. No extension to nonsmooth or non-strictly-convex norms is claimed.

# Related Work

Glutsyuk and Matveev (Glutsyuk and Matveev 2025) obtain a Euclidean characterization under a projective reflection-law hypothesis; here the assumption concerns only pedal triangles.

# AI Usage

OpenAI Dot developed the two limiting triangle constructions: one yields symmetry of Birkhoff orthogonality, and the other gives a linear reflection fixing each line. The proof uses no computation.

# AI Reviewers

An independent OpenAI reviewer checked the original question, strict interiority of the pedal feet, both limiting reflection arguments and the concluding ellipse characterization.





Glutsyuk, Alexey A., and Vladimir S. Matveev. 2025. “If a Minkowski Billiard Is Projective, Then It Is the Standard Billiard.” *Sbornik: Mathematics* 216 (5): 638–53. <https://www.mathnet.ru/eng/sm10182>.





Lángi, Zsolt. 2011. “Ellipsoid Characterization Theorems.” <https://arxiv.org/pdf/1105.3334v1>.





———. 2013. “Ellipsoid Characterization Theorems.” *Advances in Geometry* 13 (1): 145–54. <https://doi.org/10.1515/advgeom-2012-0031>.




