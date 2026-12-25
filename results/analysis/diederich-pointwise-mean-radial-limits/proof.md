# Zero boundary means with prescribed radial discontinuities (1974)

## The historical question

Diederich (Diederich 1974, 65) defines the mean boundary value of a superharmonic $u$ relative to $f$ on the unit ball $D\subset\mathbb R^d$, $d\ge3$, through the quantity $$\frac{1}{|D\cap B(\xi,r)|}\int_{D\cap B(\xi,r)}
                           |u(x)-f(\xi)|\,dx .$$ He asks on p. 70:

<div class="center">

*“it is not clear that mean continuity at $y_0$ implies a radial limit at $y_0$ for superharmonic functions.”*

</div>

The preceding question about almost-everywhere failure for $L^1$ Green potentials is distinct and already answered negatively by the author’s 1975 footnote. Our examples instead have mean continuity everywhere.

<div class="theorem">

**Theorem 1**. *Let $d\ge2$, $D=B(0,1)\subset\mathbb R^d$, and let $E=\{\xi_i:i\in I\}\subset\partial D$ be finite or countable, with distinct points. For each $i$ let $h_i>0$, and suppose each set $\{i:h_i\ge\eta\}$ is finite for $\eta>0$. There is a bounded, nonnegative, smooth Green potential $u$ of a finite positive measure, with the following properties: $$\sup_{\xi\in\partial D}\frac{1}{|D\cap B(\xi,r)|}
                \int_{D\cap B(\xi,r)}u(x)\,dx\longrightarrow0
 \qquad(r\downarrow0).$$ The radial liminf is zero at every boundary point (uniformly along a common sequence of radii). At each $\xi_i$ both the radial and the unrestricted approach limsup are $h_i$; at every $\xi\notin E$ the unrestricted limit is zero. In particular the set of radial nonconvergence is exactly $E$.*

</div>

## Separated Green sources

For empty $E$ take $u=0$. Otherwise choose a sequence $i(j)$ in which every index appears infinitely often. Let $$\delta_j=2^{-j-3},\quad a_j=(1-\delta_j)\xi_{i(j)},\quad
 \epsilon_j=\begin{cases}
     \delta_j^2,&d\ge3,\\
     \delta_j\exp(-\delta_j^{-2}),&d=2 .
   \end{cases}$$ Choose a nonnegative smooth radial probability bump $\varphi$ supported in the unit ball. Write $G_D$ for the positive Dirichlet Green function of $D$ and define $$\begin{gathered}\varphi_j(z)=\epsilon_j^{-d}\varphi((z-a_j)/\epsilon_j),\\
 v_j(x)=\int_D G_D(x,z)\varphi_j(z)\,dz,\qquad
 u_j(x)=m_jv_j(x),\quad m_j=\frac{h_{i(j)}}{v_j(a_j)}.\end{gathered}$$ Thus $u_j(a_j)=h_{i(j)}$. Write $H=\sup_i h_i<\infty$.

Use the fundamental kernel $\Phi(x)=c_d|x|^{2-d}$ for $d\ge3$ and $\Phi(x)=c_2\log(2/|x|)$ for $d=2$. The Green function is $\Phi(x-z)-H_z(x)$, where $H_z\ge0$ is harmonic on $D$. In $d\ge3$ this follows from the Kelvin image formula $H_z(x)=|z|^{2-d}\Phi(x-z/|z|^2)$; in $d=2$ it follows from $H_z(x)=c_2\log(2/|1-\bar z x|)$ on the complex disc. All our sources are supported away from the origin.

The full-space convolution $W_j=\Phi*\varphi_j$ is nonincreasing radially about $a_j$ by the radial Poisson equation, and has its maximum at $a_j$. For $d\ge3$, $W_j(a_j)=C_\varphi\epsilon_j^{2-d}$, while in $d=2$, $W_j(a_j)=c_2\log(1/\epsilon_j)+O(1)$. For $z$ in the source bump the image point is at distance at least $\delta_j$ from $a_j$; hence the image term is $O(\delta_j^{2-d})$ when $d\ge3$. In $d=2$, $|1-\bar z a_j|\asymp\delta_j$ and the image term is $O(1+\log(1/\delta_j))$. Consequently $v_j(a_j)=W_j(a_j)(1-o(1))$, uniformly in directions. Since $0\le v_j\le W_j$, this gives $$m_j\le
 \begin{cases}CH\epsilon_j^{d-2},&d\ge3,\\
              CH\delta_j^2,&d=2,\end{cases}
 \qquad
 \sup_D u_j\le (1+o(1))h_{i(j)} .$$ In particular $\sum_j m_j<\infty$.

Let $B_j=B(a_j,\delta_j/4)$. These enlarged balls are disjoint: for $i<j$, $|a_i-a_j|\ge\delta_i-\delta_j\ge\delta_i/2>
(\delta_i+\delta_j)/4$. Outside $B_j$, the distance to every source point is at least $3\delta_j/16$. The bound $G_D\le\Phi$ therefore gives $$\sup_{D\setminus B_j}u_j\le s_j:=
 \begin{cases}
 CH(\epsilon_j/\delta_j)^{d-2},&d\ge3,\\
 CH\delta_j^2(1+\log(1/\delta_j)),&d=2 .
 \end{cases}$$ Here $\sum_j s_j<\infty$.

Now let $u=\sum_j u_j$. At most one local term can exceed its summable off-ball bound; the local suprema are uniformly bounded. This proves boundedness. The source supports leave every compact subset of $D$; on each compact the sufficiently late terms are harmonic and sum uniformly by the same tail bound. Thus their limit is harmonic. The earlier terms are smooth potentials of smooth compactly supported densities, so $u\in C^\infty(D)$ and $-\Delta u\ge0$. Tonelli and $\sum_j m_j<\infty$ identify $u$ as the Green potential of the finite measure with locally finite smooth density $\sum_j m_j\varphi_j$. Each individual $u_j$ is continuous on the closed ball and vanishes on the boundary.

## Uniform zero boundary mean

For $0<r<1$ the cap volume $|D\cap B(\xi,r)|\ge c_d r^d$ uniformly in $\xi$, by the inscribed ball of radius $r/2$ centered at $(1-r/2)\xi$. If $\delta_j>2r$, every point of the cap is outside $B_j$, so that $u_j\le s_j$ there. For any fixed $j$ its cap means tend uniformly to zero by the continuous zero boundary value. Dominated summation by $\sum s_j$ handles all these terms.

For the other terms, with $\delta_j\le2r$, radial monotonicity of the fundamental kernel gives, uniformly in $z\in D$, $$\int_{D\cap B(\xi,r)}\Phi(x-z)\,dx\le
 \begin{cases}
 Cr^2,&d\ge3,\\
 Cr^2(1+\log(1/r)),&d=2 .
 \end{cases}$$ Indeed the integral of the decreasing nonnegative kernel over a subset of volume at most that of the radius-$r$ ball is bounded by the centered integral (within the distances at issue). The normalized cap contribution of the near-depth terms is thus at most $$\begin{cases}
 CHr^{2-d}\displaystyle\sum_{\delta_j\le2r}\epsilon_j^{d-2}
       \le CHr^{d-2},&d\ge3,\\
 CH(1+\log(1/r))\displaystyle\sum_{\delta_j\le2r}\delta_j^2
       \le CHr^2(1+\log(1/r)),&d=2 .
 \end{cases}$$ Both converge uniformly to zero. This proves the asserted mean continuity.

## Exact boundary behavior

The spheres of radius $1-3\delta_j/4$ avoid every open enlarged ball $B_k$, because $|\delta_k-3\delta_j/4|\ge\delta_k/4$ for the geometric depths. Along these spheres the finitely many initial summands tend uniformly to zero, and all later terms are bounded by their summable off-ball tails. Hence $u$ tends uniformly to zero along this common sequence of radii. Nonnegativity gives radial liminf zero.

At $\xi_i$ the infinitely many centers $a_j$ with $i(j)=i$ give radial limsup at least $h_i$. For the reverse bound, consider any $x\to\xi$ inside $D$. The initial finitely many summands tend to zero. Outside all enlarged balls the remaining tail is bounded by the sum of its $s_j$’s. Inside one enlarged ball $B_j$, the only additional local term is at most $(1+o(1))h_{i(j)}$. Necessarily $j\to\infty$ along such an approach, and its direction $\xi_{i(j)}\to\xi$ since $|\xi_{i(j)}-x|\le5\delta_j/4$. For each $\eta>0$, only finitely many directions have height $\ge\eta$. If $\xi\notin E$, those directions stay a positive distance from $\xi$, so the local heights tend to zero. If $\xi=\xi_i$, the same argument for heights exceeding $h_i$ bounds their limsup by $h_i$. Letting the initial finite cutoff grow, the nonlocal tail goes to zero. Thus the unrestricted approach limsup is precisely the claimed height at every $\xi_i$, and the unrestricted limit is zero elsewhere. The theorem follows.

## Related Work

Diederich’s references to Tolsted (Tolsted 1950) and Solomentseff concern almost-everywhere radial limits of Green potentials, and the Zygmund example concerns failure under nontangential approach. The full Tolsted primary article could not be inspected directly; the distinctions here are based on the statements and citations in (Diederich 1974). The adjacent $L^1$ almost-everywhere question is explicitly marked negatively answered in Diederich’s January 1975 footnote and is not claimed new. His separate elliptic equation result (Diederich 1975) has different hypotheses. The present construction is a pointwise counterexample in every source dimension $d\ge3$, with a logarithmic extension to $d=2$ and exact countable exceptional-set control. No all-null-set characterization or absolute priority is claimed.

## AI Usage

An OpenAI Dot research agent derived the separated normalized Green sources, the uniform cap estimates, and the prescribed exceptional-set construction.

## AI Reviewers

A separate OpenAI Dot parent independently reviewed the primary pointwise question and the complete proof, including the normalization, layer separation, summability, radial troughs and exact limsup estimates. No human verification or formalization is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-diederich1974" class="csl-entry">

Diederich, J. R. 1974. “Representation of Superharmonic Functions Mean Continuous at the Boundary of the Unit Ball.” *Pacific Journal of Mathematics* 54 (1): 65–70. <https://doi.org/10.2140/pjm.1974.54.65>.

</div>

<div id="ref-diederich1975" class="csl-entry">

———. 1975. “Application of Serrin’s Kernel Parametrix to the Uniqueness of $L^1$ Solutions of Elliptic Equations in the Unit Ball.” *Proceedings of the American Mathematical Society* 47 (2): 341–47. <https://doi.org/10.1090/S0002-9939-1975-0355308-0>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-tolsted1950" class="csl-entry">

Tolsted, Elmer. 1950. “Limiting Values of Subharmonic Functions.” *Proceedings of the American Mathematical Society* 1 (5): 636–47. <https://doi.org/10.1090/S0002-9939-1950-0039862-7>.

</div>

</div>
