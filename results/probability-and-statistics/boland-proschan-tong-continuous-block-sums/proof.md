# Continuous block sums can destroy Schur-concavity (1987)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Question

For equal-dimensional vectors, $x\succeq x'$ means that $x$ majorizes $x'$: their coordinate sums agree, and for each $j$ the sum of the $j$ largest coordinates of $x$ is at least that of $x'$. A function $f$ is Schur-concave if $x\succeq x'$ implies $f(x)\le f(x')$.

Boland, Proschan and Tong's [1987 report, Conjecture 1, pp. 7–8](https://dtic.minsky.ai/index/ADA188207/pdf#page=12) ([DOI](https://doi.org/10.21236/ADA188207)) asks whether for all positive integers $m,k$ the block sums
$$Z_j=\sum_{i=(j-1)m+1}^{jm}X_i,\qquad j=1,\ldots,k,$$
of a vector $X$ with a Schur-concave joint density have a Schur-concave joint density themselves. Their [1990 chapter, p. 89](https://scispace.com/pdf/some-majorization-inequalities-for-functions-of-exchangeable-2qj1trq92r.pdf#page=5) ([DOI](https://doi.org/10.1214/lnms/1215457551)) repeats the conjecture without assuming nonnegative random variables. They give a discrete counterexample and explicitly leave the continuous case open.

**Result.** The continuous assertion fails for $m=k=2$, even with a strictly positive real-analytic input density.

## 1. A compactly supported Schur-concave density

For $x\in\mathbb R^4$, let $c(x)=\frac14\sum_i x_i$ and $d_i(x)=x_i-c(x)$. Set
$$
D=\{x: |c(x)|\le1,\ \min_i d_i(x)\ge-1
\ \text{or}\ \max_i d_i(x)\le1\},
$$
where the mean bound applies to both alternatives.

Since $\sum_i d_i=0$, either alternative bounds each $d_i$ between $-3$ and $3$. Thus $D$ is bounded and has nonempty interior. If $x\succeq x'$ then $x'=Qx$ for a doubly stochastic matrix $Q$. The mean stays fixed and $d(x')=Qd(x)$, whose coordinates are between the smallest and largest coordinates of $d(x)$. Either one-sided bound is preserved. The indicator $\mathbf1_D$, and hence its normalized density, is Schur-concave.

## 2. Distribution of the pair sums

Let $y_1=x_1+x_2$, $y_2=x_3+x_4$, and write
$$
c=\frac{y_1+y_2}{4},\quad a=\frac{y_1-y_2}{4},\quad
x=(c+a+u,c+a-u,c-a+v,c-a-v).
$$
The change of variables from $(y_1,y_2,u,v)$ to $x$ has absolute Jacobian one, by taking determinants of the two pair maps $(y_i,w)\mapsto(y_i/2+w,y_i/2-w)$.

For $|c|\le1$ and $|a|\le1$, the fiber of $D$ at $(y_1,y_2)$ is the union of the rectangles
$$
\begin{aligned}
R_1(a)&=\{|u|\le1+a,\ |v|\le1-a\},\\
R_2(a)&=\{|u|\le1-a,\ |v|\le1+a\}.
\end{aligned}
$$
The first is imposed by the lower bound on every difference, the second by the upper bound. Outside the specified bounds on $c,a$ the fiber is empty. Each rectangle has area $4(1-a^2)$ and their intersection has area $4(1-|a|)^2$. The union area is therefore
$$
A(a)=4(1+2|a|-3a^2),\qquad |a|\le1.
$$
The absolute determinant of $(c,a)\mapsto(y_1,y_2)=(2c+2a,2c-2a)$ is eight. Integrating gives
$$
\operatorname{vol}_4(D)=8\int_{-1}^1dc\int_{-1}^1A(a)\,da=128.
$$
Thus the Schur-concave input density is $f(x)=\mathbf1_D(x)/128$, and the pair-sum density is
$$
g(y_1,y_2)=
\begin{cases}
(1+2|a|-3a^2)/32,& |c|\le1,\ |a|\le1,\\
0,&\text{otherwise}.
\end{cases}
$$
Choose $y=(2/3,-2/3)$ and $y'=(1/3,-1/3)$. Then $y\succeq y'$ but
$$
g(y)=\frac{1}{24}>\frac5{128}=g(y').
$$
This disproves the continuous conjecture.

Nor can a change of density version restore Schur-concavity. Let $P$ interchange the two coordinates and set $T=(3I+P)/4$. This invertible doubly stochastic map preserves $c$ and sends $a$ to $a/2$. For all $|c|<1$, $0<a<1/3$ the explicit density satisfies $g(y)>g(Ty)$ because it increases in $a$ there. This is an open positive-measure set. A different density $h=g$ almost everywhere must satisfy both $h(y)=g(y)$ and $h(Ty)=g(Ty)$ almost everywhere, by invertibility. It too violates the required inequality.

## 3. Analytic positive input density

The classical theorem of [Marshall and Olkin (1974)](https://doi.org/10.1214/aos/1176342873) says that convolution of Schur-concave densities in the same dimension preserves Schur-concavity. Here is a short explanation. Holding the other coordinates and the sum of a chosen pair fixed, a Schur-concave density is even and nonincreasing in the absolute difference of that pair. Conversely a symmetric function with these pairwise monotonicities is Schur-concave, by the finite transfer characterization of majorization. In a convolution, change orthogonally to the pair sum, difference and remaining coordinates. For every fixed value of the integration variables apart from the difference, the inner integral is a one-dimensional convolution of even decreasing functions. Such a convolution is even and decreases in the absolute translation, by the layer-cake representation and monotonicity of overlap lengths of centered intervals when one is translated. Tonelli and permutation symmetry give the assertion.

Let $f_\varepsilon=f*\gamma_\varepsilon$, where $\gamma_\varepsilon$ is the centered four-dimensional Gaussian density with covariance $\varepsilon^2 I$. The convolution is Schur-concave and strictly positive everywhere. It is real analytic: integration of the entire Gaussian kernel against compactly supported $f$ extends holomorphically to the complex coordinates, with locally uniform bounds. Its pair sums have density $g_\varepsilon=g*\overline\gamma_\varepsilon$ with $\overline\gamma_\varepsilon$ the centered two-dimensional Gaussian of covariance $2\varepsilon^2 I$. At the previous two points the bounded $g$ is continuous, so
$$
\lim_{\varepsilon\downarrow0}\bigl(g_\varepsilon(y)-g_\varepsilon(y')\bigr)=1/384>0.
$$
The strict violation persists for small $\varepsilon$. Since $g_\varepsilon$ is continuous and $y'=Ty$, it persists on an open neighborhood, again ruling out any Schur-concave version.

## Prior results and scope

The discrete Example 1 in the 1987 report assigns equal mass to all permutations of $(3,1,1,1)$, $(2,2,2,0)$ and $(2,2,1,1)$. These are the integer points of total sum six with all coordinates at least one or all at most two. The present construction adopts the same reflected-simplex geometry in centered coordinates, scales and thickens in the mean direction, and calculates actual fiber volumes rather than lattice counts. The continuous calculation is the contribution, not a new discrete counterexample.

[Dean and Verducci (1990)](https://doi.org/10.1016/0024-3795(90)90339-E) characterize majorization-preserving injections, exchangeability-preserving surjections, and Schur-concavity preservation by nonsingular square maps. Their conclusions (p. 137) leave characterization of dimension-reducing linear maps preserving Schur-concavity of densities open. We refute the specific equal-block map and do not claim a general classification. The symmetric log-concave subclass is positive by [Prékopa's marginal log-concavity theorem (1971)](https://acta.bibl.u-szeged.hu/14319/), which gives a log-concave block-sum density, while equal block sizes preserve permutation symmetry. This already addresses the 1987 report's separate Conjecture 2; no additional result is claimed.

**AI Usage.** OpenAI Dot developed the mathematical argument and drafted the note.

**AI Reviewers.** A separate OpenAI Dot research agent independently checked the full proof, original source statements and scoped prior literature.
