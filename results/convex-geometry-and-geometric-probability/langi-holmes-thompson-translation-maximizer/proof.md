# The question

For a plane convex body $K$, write $|K|$ for its area, $M=(K-K)/2$ for its central symmetral, and $M^*$ for the polar. Lángi [@langi14 Definition 1] introduced the affine-invariant functional $$c_{\rm tr}^{\rm HT}(K)=\max_{w\in K-K}
\frac{|M^*|}{\pi}\,|\operatorname{conv}(K\cup(K+w))|.$$ His Theorem 2.2 gives the sharp maximum (approximately $7.81111$), attained by a particular four-ellipse-arc body $M_0$. In version 3 of the preprint, dated 20 November 2014, Problem 1 of Section 5 asks whether every maximizer is an affine image of $M_0$. That uniqueness question was repeated as Open Problem 10 in [@bezdeklangi19]. The earlier sector result of Böröczky and Makai [@bm14] identifies an elliptical maximizing sector by polygon approximation; we give a direct strict inequality for arbitrary sectors.

::: theorem
**Theorem 1**. *Every maximizer is affinely equivalent to $$M_*=\{(x,y):x^2+y^2+2c|xy|\le1\},
\qquad c=(\sqrt5-1)/2.$$ This is Lángi's body $M_0$; the uniqueness question therefore has an affirmative answer.*
:::

# Compact normalization and symmetry

For any $w$, $\operatorname{conv}(K\cup(K+w))=K+[0,w]$ has area $|K|$ plus $|w|$ times the width perpendicular to $w$. The widths and allowed $w$ are the same for $K$ and $M$, while $|K|\le |M|$ by Brunn--Minkowski, with equality only if $K$ is centrally symmetric up to translation. Thus a maximizer may be translated to a centrally symmetric body $M$.

Put $D(M)=\max\{|\det(x,y)|:x,y\in M\}$. Its objective is $$c_{\rm tr}^{\rm HT}(M)=(|M|+4D(M))|M^*|/\pi.$$ By an affine change taking a maximizing pair to $e_1,e_2$, arrange $D(M)=1$ and $$P=\operatorname{conv}\{\pm e_1,\pm e_2\}\subset M\subset[-1,1]^2=Q.$$ The normalized family is compact; continuity of the objective gives existence of a maximizer.

We record an elementary symmetry reduction so that no strictness assumption about Steiner symmetrization is needed. In orthonormal coordinates with the symmetrization axis horizontal, the vertical slices of any centered body $C$ have intervals $[m(x)-r(x),m(x)+r(x)]$ for $x\in[-a,a]$, with $r$ even concave, $m$ odd, and both locally Lipschitz in the interior of the projection interval. Let $S C$ center these slices. For fibers at $x,z$ the largest absolute determinant is $$|x m(z)-z m(x)|+|x|r(z)+|z|r(x),$$ so centering cannot increase $D$ and preserves area. In particular symmetrizing about either original horizontal axis or diagonal preserves $P\subset C$ and hence preserves $D=1$.

For $0\le v\le1/r(0)$ the section of $C^*$ at vertical coordinate $v$ is the intersection, over $0<x\le a$, of intervals in its horizontal coordinate, with centers $-v m(x)/x$ and radii $$f_v(x)=(1-vr(x))/x.$$ This follows by testing the two opposite fibers at $\pm x$; the fiber at $0$ gives the stated upper bound on $v$. The section is nonempty throughout the interval, including the endpoint (a support line at $(0,r(0))$). The polar of $SC$ instead has all those intervals centered, so its section length $2\inf_x f_v(x)$ is no smaller. Symmetry supplies the negative values of $v$. Thus $|(SC)^*|\ge|C^*|$.

If the polar areas agree, the sections have equal lengths throughout the closed projection interval, by continuity of convex-body section lengths (including at endpoints by convexity and compactness). At any differentiability point $0<x<a$ of $r$, set $v=1/(r(x)-xr'(x))\in(0,1/r(0)]$. Concavity of $r$ shows that $f_v$ is minimized at $x$, where $f_v'(x)=0$. The polar intersection has the full length of the interval at $x$, so it equals that interval. Containment in the interval at any $z>0$ gives $$v|m(z)/z-m(x)/x|\le f_v(z)-f_v(x)=o(|z-x|).$$ Consequently $(m/x)'=0$ almost everywhere; local Lipschitz continuity, oddness, and the endpoint limits yield $m(x)=kx$ for a constant $k$. In particular $C$ is a linear shear of its symmetral $SC$.

Starting with any normalized maximizer alternate symmetrizations about the horizontal axis and the diagonal. Every iterate is a maximizer, since area and $D$ are unchanged and the polar area cannot decrease. By the preceding equality argument, each is linearly equivalent to the original maximizer. The moment $\int_C |z|^2\,dz$ is nonincreasing, and its drop under one symmetrization is $\int_{-a}^a 2r(x)m(x)^2\,dx$, vanishing only for a symmetric body. Select a convergent subsequence of even iterates in the compact family $P\subset C\subset Q$. Its limit $N$ is symmetric about both axes of symmetrization, because the drops tend to zero and Steiner symmetrization is continuous here.[^1] Hence $N$ has the full dihedral symmetry of the square. Furthermore $N$ is linearly equivalent to the original maximizer: all the invertible linear maps and their inverses are uniformly bounded, since the bodies all contain and are contained in fixed balls, so the maps have an invertible subsequential limit.

For this dihedrally symmetric maximizer, rotation of any point by $90^\circ$ yields $D(N)\ge|z|^2$. Thus the normalized maximizer is affinely equivalent to a dihedrally symmetric body $M$ with $P\subset M\subset B_2$, the unit disk.

# A strict angular transport inequality

::: lemma
**Lemma 1**. *Let $0<\alpha\le\pi/4$ and let $f,g$ be positive continuous functions on $[0,\alpha]$ satisfying $$\sqrt{f(x)g(y)}\le\sec(x-y).$$ Then $(\int f)(\int g)\le\alpha^2$, with equality only for constant functions of complementary values.*
:::

*Proof.* Set $F=\int f$, $G=\int g$, and let $T$ be the increasing quantile map from $f/F$ to $g/G$. It is continuously differentiable with $T'=Gf/(Fg(T))>0$. Therefore $$\sqrt{FG}=\int_0^\alpha\!\sqrt{f(x)g(T(x))T'(x)}\,dx
\le\int_0^\alpha\frac{\sqrt{T'(x)}}{\cos(x-T(x))}\,dx.$$ Use increasing coordinate $s=(x+T(x))/2$ and $d(s)=(T(x)-x)/2$. Then $|d|\le\alpha/2$, $|d'|<1$, and $d$ vanishes at both endpoints. The last integral equals $$\int_0^\alpha\frac{\sqrt{1-d'(s)^2}}{\cos(2d(s))}\,ds.$$ Since $\sqrt{1-q^2}\le1-q^2/2$, $1-\cos(2d)\le2d^2$, and $\cos(2d)\ge\cos\alpha>0$, it is at most $$\alpha+\frac{2}{\cos\alpha}\int_0^\alpha d^2-\frac12\int_0^\alpha(d')^2
\le\alpha+\left(\frac{2}{\cos\alpha}-\frac{\pi^2}{2\alpha^2}\right)\int_0^\alpha d^2,$$ by the Dirichlet Poincaré inequality. The coefficient is negative for $0<\alpha\le\pi/4$. Equality thus requires $d=0$, i.e., $T$ is the identity, and consequently $f/F=g/G$. Equality in the first integrated inequality gives $fg=1$ everywhere, proving the assertion. $\square$

# Strict sector rigidity and the maximizer

The normalized dihedrally symmetric $M$ has area $A\in[2,\pi]$. At the endpoints it is $P$ or $B_2$, respectively. Otherwise choose the unique $0<\alpha<\pi/4$ with $$A=4\alpha/\sin(2\alpha).$$ This expression increases strictly from $2$ to $\pi$. Define the comparison body $$E_\alpha=\{x^2+y^2+2\cos(2\alpha)|xy|\le1\}.$$ It is convex as its defining function is the maximum of two positive definite quadratic forms, and it contains $P$ and lies in $B_2$. Rotate coordinates to the first-quadrant bisector and perpendicular. The sector endpoints are $(1/\sqrt2,\pm1/\sqrt2)$, and the comparison arc belongs to the ellipse with semiaxes $$a=(\sqrt2\cos\alpha)^{-1},\qquad b=(\sqrt2\sin\alpha)^{-1}.$$ The map $U=\operatorname{diag}(1/a,1/b)$ sends the primal sector to the cone $|\theta|\le\alpha$, and sends the comparison arc to the unit circular arc. Its determinant is $\sin(2\alpha)$, so the comparison body has area exactly $A$.

Apply $U$ to the rotated $M$, and $U^{-\mathsf T}$ to its polar. The dual sector cone becomes $|\phi|\le\beta$, where $\beta=\pi/2-\alpha$. Both transformed radial functions are even about the bisector. On $[0,\alpha]$ let $f$ be the squared primal radial function and $g$ the squared dual radial function. The polar pairing gives $\sqrt{f(x)g(y)}\cos(x-y)\le1$. Since $\int_0^\alpha f=A\sin(2\alpha)/4=\alpha$, the lemma gives $\int_0^\alpha g\le\alpha$, with equality only if $f=g=1$.

For $\phi\in[\alpha,\beta]$ the primal endpoint $(\cos\alpha,\sin\alpha)$ gives $g(\phi)\le\sec^2(\phi-\alpha)$. Thus $\int_\alpha^\beta g\le\cot(2\alpha)$, and transforming the area back shows $$|M^*|\le4\bigl(\alpha\sin(2\alpha)+\cos(2\alpha)\bigr).$$ Equality holds for $E_\alpha$: a dual normal in the original first quadrant has a support point in that quadrant by sign symmetry. After transformation it therefore sees a circular arc, with support $1$ for $0\le\phi\le\alpha$ and $\cos(\phi-\alpha)$ for $\alpha\le\phi\le\beta$. Conversely equality requires $f=1$ by the lemma, hence $M=E_\alpha$ by dihedral symmetry.

It remains to maximize the sharp fixed-area objective. Write $t=2\alpha$, $s=\sin t$, $c=\cos t$. Up to the factor $16/\pi$, the objective is $$H(t)=(1+t/(2s))(ts/2+c)=c+\tfrac{t}{2}(s+\cot t)+t^2/4.$$ Continuous limits give the endpoint bodies. For $0<t<\pi/2$ its derivative factors as $$H'(t)=\frac{(c-s^2)(s-tc)}{2s^2}.$$ Since $\tan t>t$, this is positive until $c=s^2$ and negative thereafter. The unique maximum occurs at $c=(\sqrt5-1)/2$. The long ellipse semiaxis there is $b=1/\sqrt{1-c}=(1+\sqrt5)/2$, and the short one is $a=b/\sqrt{2b^2-1}$, exactly the four rotated arcs of the body $M_0$ in the original question. Its objective is $16H(\arccos c)/\pi=7.8111128989\ldots$, consistent with the known value.

Together with the compact symmetry reduction and its affine equivalence, the strictness proves that there are no other affine classes of maximizing bodies. $\square$

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the strict angular transport argument, the self-contained affine symmetry reduction, and the exact one-variable optimization.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified the original uniqueness question, polar-slice equality and shear reduction, transport inequality and strictness, affine sector scaling, polarity, and scalar maximum.

[^1]: Hausdorff convergence of bodies containing a fixed ball yields multiplicative inner and outer inclusions with factors tending to one. Steiner symmetrization preserves inclusions and positive homotheties. The same inclusions give continuity of the second moment and of polarity.
