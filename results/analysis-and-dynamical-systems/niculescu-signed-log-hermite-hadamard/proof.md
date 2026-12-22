# Original question

Niculescu (Niculescu 2012, Problem 2, p. 667) asks to characterize the signed Borel measures $\mu$ of mass one on $[a,b]$, $a<b$, for which $$\int_a^b f\,d\mu\ \le\
 \int_a^b \exp\left(
 \frac{b-x}{b-a}\log f(a)+\frac{x-a}{b-a}\log f(b)
 \right)d\mu(x)$$ holds for every positive log-convex function $f$ on $[a,b]$.

# The criterion

The inequality holds exactly when, for all $s\in\mathbb R$ and $a<t<b$, $$(b-t)\int_{[a,t]} (x-a)e^{sx}\,d\mu(x)
 +(t-a)\int_{(t,b]}(b-x)e^{sx}\,d\mu(x)\ \ge\ 0.$$ It suffices to test $t$ in the support of the negative part of $\mu$. For finite support this leaves finitely many exponential polynomials. Endpoint masses do not affect the tests.

#### Proof.

Put $G_t(x)=(\min(x,t)-a)(b-\max(x,t))/(b-a)$. This is the nonnegative Dirichlet Green tent. Every test function can be written $f=e^{L-h}$, where $L$ is the affine chord interpolating $\log f$ at the endpoints and $h$ is nonnegative, concave, and zero at the endpoints. Conversely every such $L,h$ defines a test function. Since $\log f$ is bounded above by its chord and below by a finite supporting affine function at an interior point, $h$ is bounded.

With $L(x)=sx$ and $h=\varepsilon G_t$, the inequality says $\int e^{sx}(1-e^{-\varepsilon G_t(x)})\,d\mu(x)\ge0$. Divide by $\varepsilon$ and apply dominated convergence as $\varepsilon\downarrow0$. The result is $\int e^{sx}G_t(x)\,d\mu(x)\ge0$, which is the stated criterion after multiplication by $b-a$.

For sufficiency, $1-e^{-h}$ is concave, nonnegative, and zero at the endpoints. Its polygonal interpolants on meshes tending to zero are nonnegative linear combinations of the tents at the mesh points: the coefficients are the downward jumps of the slopes. The interpolants are uniformly bounded and converge pointwise, using continuity on $(a,b)$ and exact interpolation at the endpoints. Thus the tent tests and signed dominated convergence give $\int e^{L}(1-e^{-h})\,d\mu\ge0$. This allows jumps at the endpoints of $f$.

For the restriction on $t$, the potential $U_s(t)=\int e^{sx}G_t(x)\,d\mu(x)$ is continuous and vanishes at $a,b$. It has distributional second derivative $-e^{st}\mu$ on $(a,b)$. On each component outside the support of the negative part it is therefore concave, and is bounded below by the chord joining its endpoint values.

#### One negative interior atom.

Write $\mu=\nu-c\delta_y$, with $\nu\ge0$, $c\ge0$, and $a<y<b$; endpoint atoms of either sign may be added for mass normalization. For any interior $t$, concavity shows that $G_t(x)/G_t(y)\ge G_y(x)/G_y(y)$: on each side of $y$ the right-hand side is the chord joining the prescribed values at $a,y,b$. The tent criterion thus reduces exactly to $$c\ \le\ \inf_{s\in\mathbb R}
 \int e^{s(x-y)}\frac{G_y(x)}{G_y(y)}\,d\nu(x).$$ In particular, for $\nu=A\delta_u+B\delta_v$, with $A,B>0$ and $a<u<y<v<b$, set $P=A(u-a)/(y-a)$, $Q=B(b-v)/(b-y)$ and $\theta=(v-y)/(v-u)$. The infimum is the minimum over $s$ of $P e^{s(u-y)}+Qe^{s(v-y)}$, namely $(P/\theta)^\theta(Q/(1-\theta))^{1-\theta}$ by weighted AM–GM with equality attained. For example, on $[0,1]$, $\delta_{1/4}-\delta_{1/2}+\delta_{3/4}$ has mass one and satisfies the inequality. The coefficient of the negative atom is sharp with these two positive atoms fixed, even if an endpoint mass is allowed to normalize the total.

# Related Work

Florea and Niculescu (Florea and Niculescu 2007) characterize the signed upper Hermite–Hadamard inequality for ordinary convex functions by a Green-function test; see also (“Uniform Treatment of Integral Majorization Inequalities with Applications to Hermite–Hadamard–Fejér-Type Inequalities and $f$-Divergences” 2023, Theorem 7(b) and Remark 5). Here the Green test is applied to every exponential tilt. Niculescu cites Fink (Fink 2000) for partial results; his full text was not independently inspected.

# AI Usage

OpenAI Dot proved the tilted criterion and sharp negative-atom threshold by first variation and concavity.

# AI Reviewers

An independent OpenAI reviewer checked the question and proof.





Fink, A. M. 2000. “Hadamard’s Inequality for Log-Concave Functions.” *Mathematical and Computer Modelling* 32: 625–29. <https://doi.org/10.1016/S0895-7177(00)00159-X>.





Florea, Aurelia, and Constantin P. Niculescu. 2007. “A Hermite–Hadamard Inequality for Convex-Concave Symmetric Functions.” *Bulletin Mathématique de La Société Des Sciences Mathématiques de Roumanie* 50 (2): 149–56.





Niculescu, Constantin P. 2012. “The Hermite–Hadamard Inequality for Log-Convex Functions.” *Nonlinear Analysis* 75: 662–69. <https://www.math.ucv.ro/~niculescu/articles/2012/Niculescu_NATMA2012.pdf>.





“Uniform Treatment of Integral Majorization Inequalities with Applications to Hermite–Hadamard–Fejér-Type Inequalities and $f$-Divergences.” 2023. *Entropy* 25: 954. <https://doi.org/10.3390/e25060954>.




