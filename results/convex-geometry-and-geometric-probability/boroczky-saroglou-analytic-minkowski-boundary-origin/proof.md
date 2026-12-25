# Positive analytic Minkowski densities with a boundary origin (2023)

## Original question

In Remark 1.7 of (Böröczky and Saroglou 2023), the authors ask (paraphrase) whether a full-dimensional convex body $L$ with $0\in\partial L$ can have $dS_{q,L}=f\,d\sigma$ with $q\in(-n,0)$ and $f>0$ real analytic. Here $dS_{q,L}=h^{1-q}dS_L$ and $h$ denotes the nonnegative support function.

## Construction

For $2-n<q<0$, let $\alpha=(n-1)/(n-q)\in(1/2,1)$, and set $h(u)=(1+u_n)^\alpha$ on $S^{n-1}$. Write $x=u_n$. Away from the south pole, the eigenvalues of $\nabla_S^2h+hI$ are $$A=(1+x)^{\alpha-1}[1+(1-\alpha)x],$$ of multiplicity $n-2$, and $$B=(1+x)^{\alpha-1}[1+\alpha^2-\alpha+(1-\alpha^2)x],$$ of multiplicity one. Indeed $\nabla_S^2x=-xI$ and $\|\nabla_Sx\|^2=1-x^2$. Both brackets are strictly positive on $[-1,1]$, with minima $\alpha$ and $\alpha(2\alpha-1)$.

Extend $h$ to $H(v)=|v|h(v/|v|)$, $H(0)=0$. Near the negative $e_n$ ray away from the origin, $$1+v_n/|v|=\frac{|v_\perp|^2}{|v|(|v|-v_n)}.$$ Thus $H$ is a smooth positive factor times $|v_\perp|^{2\alpha}$ and is $C^1$ across that ray, with zero gradient there. Its Hessian is positive semidefinite elsewhere by the eigenvalue computation. On lines not through the origin, the directional derivative is nondecreasing including across the ray by continuity. On a line through the origin, nonnegativity orders the two one-sided slopes. Hence $H$ is convex and positively homogeneous, thus a compact convex body’s support function. Its nonnegativity implies $0\in L$; its only spherical zero is $-e_n$, so $L$ cannot lie in a proper linear subspace. It is full-dimensional and the origin is on its boundary. Differentiability of $H$ at every nonzero point gives singleton support faces; the south-pole face is exactly $\{0\}$.

The smooth support-function area formula gives density $A^{n-2}B$ for $S_L$ off that point. The exceptional normal has no atom because its face is a singleton. Multiplication by $h^{1-q}$ cancels the power, since $\alpha(n-q)=n-1$. Thus globally $$f(u)=[1+(1-\alpha)u_n]^{n-2}
 [1+\alpha^2-\alpha+(1-\alpha^2)u_n].$$ This strictly positive polynomial is real analytic, as required.

## Necessity

The threshold for positive continuous density is known (Bianchi, Böröczky, and Colesanti 2019). For completeness, let $C$ be the zero cone of $H$. It is nontrivial, closed, convex, proper and pointed (a line contradicts full dimension). Choose a unit boundary vector $u_0\in C$ and a nonzero supporting functional $w$ to $C$ there, with $\langle w,u_0\rangle=0$. For half the tangent directions $\eta\in S^{n-2}\subset u_0^\perp$, those with $\langle w,\eta\rangle>0$, points $u=\cos r\,u_0+\sin r\,\eta$ lie outside $C$. Lipschitz continuity yields $0<h(u)\le Rr$. On that half-neighborhood $dS_L=h^{q-1}f\,d\sigma$, with $f$ having a positive minimum. Ordinary area measure dominates a positive multiple of $$\int_0^\epsilon r^{q-1}(\sin r)^{n-2}\,dr .$$ This diverges for $q\le2-n$, a contradiction.

## Related Work

Chou–Wang’s necessity and the positive continuous density construction in Bianchi–Böröczky–Colesanti (Bianchi, Böröczky, and Colesanti 2019) already give the threshold without analyticity. The added step is the explicit polynomial density and singleton boundary face. The original paper’s near-constant uniqueness problem is separate. No exact analytic construction was located in searches through December 2026; not a priority claim.

## AI Usage

OpenAI Dot produced the support-function construction and threshold proof. Root review checked Hessian eigenvalues, convex extension and measure at the pole.

## AI Reviewers

The mathematical and source review was performed by OpenAI Dot; no human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-bbc" class="csl-entry">

Bianchi, Gabriele, Károly J. Böröczky, and Andrea Colesanti. 2019. “<span class="nocase">Smoothness in the $L_p$ Minkowski Problem for $p<1$</span>.” *Journal of Geometric Analysis*. <https://doi.org/10.1007/s12220-019-00161-y>.

</div>

<div id="ref-original" class="csl-entry">

Böröczky, Károly J., and Christos Saroglou. 2023. “<span class="nocase">Uniqueness when the Lp curvature is close to be a constant for p in \[0,1)</span>.” <https://arxiv.org/pdf/2308.03367v1>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

</div>
