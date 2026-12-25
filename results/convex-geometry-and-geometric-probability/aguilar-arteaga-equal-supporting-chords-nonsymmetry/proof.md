# Equal opposite supporting chords without central symmetry (2023)

[Original source](https://arxiv.org/pdf/2308.02956v2#page=3) · [PDF](note.pdf).

## Question

Conjecture 1 of (Aguilar-Arteaga et al. 2023, 2026), printed page 3, concerns planar convex bodies $K,L$ with $L\subset\operatorname{int}K$ and $L$ centrally symmetric. If every pair of parallel chords of $K$ on supporting lines of $L$ have equal length, must $K$ be centrally symmetric? Their Theorem 1 establishes much stronger rigidity in dimensions at least three. Here the exact planar question has a negative answer.

> Then $K$ is also centrally symmetric.

<div class="theorem">

**Theorem 1**. *Fix an odd integer $k\ge3$ and $\alpha_0\in(0,\pi/2)$ such that $\cos(k\alpha_0)=0$, and put $r_0=\cos\alpha_0$. For every sufficiently small nonzero $\varepsilon$, there exist positively curved real-analytic convex bodies $L_\varepsilon\subset\operatorname{int}K_\varepsilon$ in the plane with $L_\varepsilon=-L_\varepsilon$ and equal lengths for every pair of parallel chords of $K_\varepsilon$ supporting $L_\varepsilon$, but $K_\varepsilon$ is not centrally symmetric about any point. The outer radial function is exactly $$\rho_\varepsilon(\varphi)=1+\varepsilon\cos(k\varphi),$$ and the inner support function converges in $C^\infty$ to the constant $r_0$. For example, take $k=3$ and $r_0=\sqrt{3}/2$.*

</div>

<div class="proof">

*Proof.* Write $u_\theta=(\cos\theta,\sin\theta)$ and $v_\theta=(-\sin\theta,\cos\theta)$. For small $|\varepsilon|$, the radial curve $\rho_\varepsilon u_\varphi$ has positive curvature, since $\rho_\varepsilon^2+2(\rho_\varepsilon')^2-\rho_\varepsilon\rho_\varepsilon''$ converges uniformly to 1. It bounds a strictly convex body $K_\varepsilon$ containing $(1-|\varepsilon|)B^2$.

Let $\ell_\varepsilon(\theta,r)$ be the chord length of $K_\varepsilon$ on $\{x:\langle x,u_\theta\rangle=r\}$, for $r$ in a neighborhood of $r_0$ compactly contained in $(0,1)$. The two endpoints have coordinates $r u_\theta+s_\pm v_\theta$, where $$\sqrt{r^2+s_\pm^2}
=1+\varepsilon\cos\bigl(k(\theta+\arctan(s_\pm/r))\bigr).$$ At $\varepsilon=0$ the two values are $s_\pm=\pm\sqrt{1-r^2}$ and the derivative of the left side minus the right side with respect to $s_\pm$ is nonzero. The analytic implicit function theorem and compactness of the angular circle give two uniform analytic branches for all small $|\varepsilon|$. Strict convexity identifies them with the actual chord endpoints, so $\ell_\varepsilon=s_+-s_-$ is analytic.

Define $$D(\varepsilon,\theta,r)=\ell_\varepsilon(\theta,r)-
\ell_\varepsilon(\theta+\pi,r).$$ It vanishes at $\varepsilon=0$. Rotational and reflection symmetries of $K_\varepsilon$ give period $2\pi/k$ and evenness in $\theta$, while $D(\theta+\pi)=-D(\theta)$. Since $k$ is odd, $D(\theta+\pi/k)=-D(\theta)$. Consequently $D$ vanishes for all $\varepsilon,r$ at each $\theta=(j+1/2)\pi/k$. These are exactly the simple zeros of $\cos(k\theta)$. Therefore $$G(\varepsilon,\theta,r)=\frac{D(\varepsilon,\theta,r)}
{\varepsilon\cos(k\theta)}$$ extends jointly analytically across all apparent singularities: first divide analytically by $\varepsilon$, then at each indicated angle divide by $\theta-(j+1/2)\pi/k$ and the remaining nonvanishing analytic cosine factor. The extensions agree by continuity. The resulting function is $\pi$-periodic in $\theta$.

Put $\alpha=\arccos r$. Differentiating the endpoint equation at $\varepsilon=0$ gives $$\partial_\varepsilon s_\pm=\frac{\cos(k(\theta\pm\alpha))}{\pm\sqrt{1-r^2}},
\qquad
\partial_\varepsilon\ell_\varepsilon
=\frac{2\cos(k\theta)\cos(k\alpha)}{\sqrt{1-r^2}}.$$ It follows, including at the removable angular singularities, that $$G(0,\theta,r)=\frac{4\cos(k\arccos r)}{\sqrt{1-r^2}},\qquad
\partial_rG(0,\theta,r_0)=\frac{4k\sin(k\alpha_0)}{1-r_0^2}\ne0.$$ Choose a compact interval about $r_0$ on which the derivative at $\varepsilon=0$ has constant nonzero sign and the endpoint values have opposite signs. By compactness, these properties persist uniformly in $\theta$ for sufficiently small $|\varepsilon|$. Thus a unique root $h_\varepsilon(\theta)$ exists in the interval for every angle, and local analytic implicit functions patch by uniqueness. The function $h$ is jointly analytic in $(\varepsilon,\theta)$, is $\pi$-periodic in $\theta$, and equals $r_0$ at $\varepsilon=0$. In particular $h_\varepsilon\to r_0$ in every fixed $C^j$ norm.

Hence $h_\varepsilon>0$ and $h_\varepsilon+h_\varepsilon''>0$ for small $|\varepsilon|$. This is an analytic support function of a positively curved convex body $L_\varepsilon$: its support-point parametrization is $$X(\theta)=h_\varepsilon(\theta)u_\theta+
h_\varepsilon'(\theta)v_\theta,\qquad
X'(\theta)=(h_\varepsilon+h_\varepsilon'')v_\theta.$$ Indeed $\langle X(\phi),u_\theta\rangle$ has derivative $(h_\varepsilon+h_\varepsilon'')(\phi)\sin(\theta-\phi)$ and a unique maximum at $\phi=\theta$. Thus its convex hull has the asserted support function, boundary curve and positive curvature. Periodicity gives $L_\varepsilon=-L_\varepsilon$. Since $\max h_\varepsilon\to r_0<1$, this body is strictly inside $K_\varepsilon$.

Every pair of parallel supporting lines of $L_\varepsilon$ has offsets $h_\varepsilon(\theta)$ measured along $u_\theta$ and $h_\varepsilon(\theta+\pi)=h_\varepsilon(\theta)$ measured along $-u_\theta$. Their two chords of $K_\varepsilon$ have equal lengths because $$D(\varepsilon,\theta,h_\varepsilon(\theta))=
\varepsilon\cos(k\theta)G(\varepsilon,\theta,h_\varepsilon(\theta))=0.$$ These equalities hold exactly for every angle, including the symmetry zeros.

Finally, boundedness makes any center of symmetry unique. Rotation of $K_\varepsilon$ by $2\pi/k$ would fix that center, forcing it to be the origin. But $\rho_\varepsilon(\varphi+\pi)=1-\varepsilon\cos(k\varphi)$ differs from $\rho_\varepsilon(\varphi)$ for nonzero $\varepsilon$. This proves the claimed nonsymmetry. ◻

</div>

## Scope and priority

This refutes Conjecture 1 in its full stated planar scope, including the positive-curvature analytic subclass. We do not require one common chord length across different directions, a prescribed circular inner body, or a counterexample to the higher-dimensional theorem. We do not address the other conjectures of (Aguilar-Arteaga et al. 2023, 2026). Targeted related-work searches and the complete 88,261-row live Left to Solve export found no exact prior for this conjecture; no absolute historical priority claimed.

## AI Usage

OpenAI Dot’s independent geometry research lane identified the original question, screened related literature, developed the analytic symmetry-factor argument, and wrote the exposition.

## AI Reviewers

On 25 December 2026 the coordinating OpenAI Dot independently checked the analytic factorization, root equation, uniform implicit construction, support curvature and nonsymmetry. No formal proof or independent human review is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-aajm23" class="csl-entry">

Aguilar-Arteaga, Victor A., Rafael Iván Ayala-Figueroa, Jesús Jerónimo-Castro, and Efrén Morales-Amaya. 2023. “An Equichordal Characterization of the Ellipsoid and the Sphere.” <https://arxiv.org/pdf/2308.02956v1#page=3>.

</div>

<div id="ref-aajm26" class="csl-entry">

———. 2026. “An Equichordal Characterization of the Ellipsoid and the Sphere.” <https://arxiv.org/pdf/2308.02956v2#page=3>.

</div>

</div>
