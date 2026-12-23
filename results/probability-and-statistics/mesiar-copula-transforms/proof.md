# Original questions

An $n$-copula $C$ is the joint distribution function of a random vector on $[0,1]^n$ with uniform one-dimensional marginals. In Problems 4.1 and 4.2 of the FSTA 2014 list (Mesiar and Stupňanová 2015, 114–15), Radko Mesiar asked:

1.  Is $C(x)-\prod_{i=1}^{n}(x_i-C(x))$ an $n$-copula for every $n$-copula $C$? If not, characterize the copulas $C$ for which it is.

2.  For $C$ bivariate and $C^*(x,y)=x+y-C(x,y)$, does $C/(1+\lambda-\lambda C^*)$ remain a copula for all $\lambda\in[0,1]$? If not, for which parameters?

The first question has a minus sign in its displayed formula (2). The preceding bivariate construction (1) has a plus sign. We distinguish these signs below. The list appeared online in July 2014 and in print in 2015.

# The product perturbation

Write $I=\{1,\ldots,n\}$, let $\mu$ be the law giving $C$, and let $\mu_B$ denote its marginal on each nonempty $B\subseteq I$. Choose a regular conditional distribution of the remaining coordinates given the coordinates in $B$; let $r_B(x)$ be its value on $\prod_{i\notin B}[0,x_i]$ at conditioning point $x_B$, and put $r_I=1$. For a partition $P$ of $I$, write $\nu_P=\bigotimes_{B\in P}\mu_B$ on the original coordinates. Set $$\tau=\sum_P\nu_P,\qquad w_P=\frac{d\nu_P}{d\tau}.$$ All kernels below are multiplied by the weight of a partition containing their own block, so versions on $\mu_B$-null sets do not affect the formula.

For a polynomial $\Phi(x,c)$ let $\partial_E^x$ differentiate in the distinct coordinates in $E\subseteq I$, holding $c$ fixed. Define $$\begin{aligned}
  \mathcal L_\Phi(x)
  &=\sum_{E\subseteq I}
    \ \sum_{\pi\text{ partition of }I\setminus E}
    (\partial_E^x\partial_c^{|\pi|}\Phi)(x,C(x))
    \\[-1pt]
  &\qquad\cdot
    w_{\pi\cup\{\{j\}:j\in E\}}(x)
    \prod_{B\in\pi}r_B(x).
    \label{eq:law}
\end{aligned}$$ The partition of the empty set and empty products have their usual conventions.



**Theorem 1**. *Let $n\ge2$ and $\lambda\in\mathbb R$. The function $$\Phi(x,C(x)),\qquad \Phi(x,c)=c-\lambda\prod_{i\in I}(x_i-c),$$ is an $n$-copula if and only if $\mathcal L_\Phi\ge0$ $\tau$-almost everywhere. For $\lambda=1$, this gives the characterization in Problem 4.1, and the condition is not automatic.*





*Proof.* Expand $\Phi$ in monomials $c^k\prod_{i\in S}x_i$. Each one has either $k\ge1$ or $S=I$, so every coordinate has an input for the following maximum. Take $k$ independent vectors with copula $C$ and, for each $i\in S$, an extra independent uniform variable affecting only coordinate $i$. The monomial, evaluated at $c=C(x)$, is the distribution function of their coordinatewise maximum.

In every coordinate the candidates are independent and continuous, hence the winner is unique almost surely. Let $E\subseteq S$ be the coordinates won by their extra uniforms. Partition $I\setminus E$ into blocks $\pi$ according to the winning vector. For a fixed injection of these blocks into the $k$ labelled vectors, the winning coordinates have law $\nu_{\pi\cup\{\{j\}:j\in E\}}$. The unused coordinates of each winning vector must stay below $x$, supplying factor $r_B(x)$. Every unused vector supplies $C(x)$ and every unused extra uniform in coordinate $j$ supplies $x_j$. Integration over the winning coordinates, with $(k)_{|\pi|}$ injections, gives exactly the corresponding monomial term in <a href="#eq:law" data-reference-type="eqref" data-reference="eq:law">[eq:law]</a>. An impossible allocation contributes zero, as does its derivative. No boundary measure is omitted: each coordinate of each maximum has continuous distribution.

Linearity now gives the transformed signed distribution $\mathcal L_\Phi\,d\tau$. The function is grounded, because if $x_i=0$ then $C(x)=0$, and its margins are uniform, because setting all but $x_i$ to one gives $C(x)=x_i$. Thus it is a copula exactly when the signed distribution is positive. In particular no tests on the *output* law have to be supplied in <a href="#eq:law" data-reference-type="eqref" data-reference="eq:law">[eq:law]</a>.

For a counterexample take coordinates $U,1-U,U,\ldots,U$ with $U$ uniform. At $x_i=1/3$ for all $i$, the copula is zero and the literal minus-sign transform is $-3^{-n}$. ◻



All coefficients in <a href="#eq:law" data-reference-type="eqref" data-reference="eq:law">[eq:law]</a> can be read directly from $C$. For example, with $a_i=x_i-C(x)$ and $k=|\pi|$, the derivative applied to the product term before multiplication by $-\lambda$ equals $$(-1)^k k!\!\!
 \sum_{\substack{J\subseteq I\setminus E\\|J|=k}}
     \prod_{i\notin E\cup J} a_i .$$ Equivalently, writing $P(x,c)=\prod_i(x_i-c)$, the allowed nonnegative minus-sign coefficients are those not exceeding the essential infimum of $w_{\{I\}}/\mathcal L_P$ on $\{\mathcal L_P>0\}$, taken to be infinity if that set is null. When the input law has a density, the contribution from a partition in <a href="#eq:law" data-reference-type="eqref" data-reference="eq:law">[eq:law]</a> becomes the product of the distinct-coordinate partial derivatives $\prod_{B\in\pi}\partial_B C$, times its displayed coefficient, against Lebesgue measure. Indeed a block marginal density times its conditional distribution function is precisely the partial derivative $\partial_B C$ almost everywhere. Formula <a href="#eq:law" data-reference-type="eqref" data-reference="eq:law">[eq:law]</a> itself does not require a density.

#### The bivariate condition.

For $n=2$ let $\mu=c_{\mathrm{ac}}\,dx\,dy+\mu_s$ be the Lebesgue decomposition. In <a href="#eq:law" data-reference-type="eqref" data-reference="eq:law">[eq:law]</a> the kernels on singleton blocks are $C_x,C_y$ almost everywhere. At $\lambda=1$ the transformed signed measure is $$(1+x+y-2C)\mu
 -\bigl[(1-C_x)(1-C_y)+C_xC_y\bigr]\,dx\,dy .$$ The coefficient of $\mu$ is nonnegative. Hence the exact condition is $$c_{\mathrm{ac}}(1+x+y-2C)\ \ge\
 (1-C_x)(1-C_y)+C_xC_y
 \qquad\text{almost everywhere}.$$ For a purely singular copula this forces $C_x+C_y=1$ almost everywhere: both nonnegative products on the right must vanish, and $0\le C_x,C_y\le1$. On almost every line of fixed $x-y$, absolute continuity of the Lipschitz function $C$, the derivative sum, and the lower-edge boundary condition give $C(x,y)=\min(x,y)$. Continuity extends the equality everywhere. Conversely $\min(x,y)$ passes trivially, since the product perturbation vanishes.

#### The plus sign.

In dimension two the known construction $C+\lambda(x-C)(y-C)$ is universal for $\lambda\in[0,1]$ (Mesiar, Komorníková, and Komorník 2015). The same formula confirms it: the coefficient of $\mu$ is $1-\lambda(x+y-2C)$ and the Lebesgue term has the positive sign, while $x+y-2C\le1$. For $\lambda>1$ the coefficient is negative on the support of the antidiagonal copula, and for $\lambda<0$ the zero-cell example shows failure.

In every dimension $n\ge3$ even the plus sign fails to give a universal perturbation for any $\lambda>0$. Take the first two coordinates equal to $U$, and independently choose the third to be $U$ or $1-U$ with equal chances. Append uniform coordinates if needed and set their arguments to one. When $\max(x,y)<z<1-\max(x,y)$ the copula on this face is $c=\tfrac12\min(x,y)$. The increment of the plus perturbation between two fixed such $z$-levels is $\lambda\,\Delta z$ times $G=(x-c)(y-c)(1-c)^{n-3}$. Its increment in the square $[s,s+\epsilon]^2$ is, apart from that positive factor, $$A(s+\epsilon)-A(s)-s\epsilon(1-s/2)^{n-3},
  \qquad A(s)=\frac{s^2}{4}(1-s/2)^{n-3}.$$ Indeed the two off-diagonal terms share $c=s/2$. For any fixed $s\in(0,1/3)$ the derivative at $\epsilon=0$ is strictly negative. Choose the levels strictly between $s+\epsilon$ and $1-s-\epsilon$. The resulting box increment is negative for small $\epsilon>0$. Thus the universal real plus coefficient set is $\{0\}$ for $n\ge3$, while <a href="#eq:law" data-reference-type="eqref" data-reference="eq:law">[eq:law]</a> continues to decide either sign for an individual $C$.

# The quotient



**Theorem 2**. *For every bivariate copula $C$ the transform $C/(1+\lambda-\lambda C^*)$ is a copula if $0\le\lambda\le1$. No other real $\lambda$ works for every $C$.*





*Proof.* Write $g=1-x-y+C\ge0$ and $h=1+\lambda g$. On each smooth cell, $C_{xy}\ge0$, $0\le C_x,C_y\le1$, and $g_x,g_y\le0$. Hence $$\begin{aligned}
 \partial_{xy}(C/h)
 &=\frac{h-\lambda C}{h^2}C_{xy}
   -\frac{\lambda}{h^2}(C_xg_y+C_yg_x)
   +\frac{2\lambda^2 C}{h^3}g_xg_y\ \ge\ 0 ,
\end{aligned}$$ because $h-\lambda C=1+\lambda(1-x-y)\ge0$. For a general input, distribute the mass of each square of a uniform grid uniformly on that square. The new copula agrees with $C$ at grid vertices and is bilinear in each cell. The derivative argument on cells, and splitting rectangles at grid lines, prove nonnegative increments of the quotient everywhere. These copulas converge uniformly to $C$; $h\ge1$ guarantees uniform convergence also of the quotients. The limit has nonnegative increments, and grounding and uniform margins follow directly from the formula.

For sharpness take $C=\min(x,y)$, so $C^*=\max(x,y)$. The quotient gives the square $[s,s+\epsilon]^2$ increment $$\frac{\epsilon[1+\lambda(1-2s)]}
  {(1+\lambda(1-s))(1+\lambda(1-s-\epsilon))}.$$ When $\lambda>1$, take $(1+1/\lambda)/2<s<1$ and $0<\epsilon<1-s$. The increment is negative. When $\lambda<0$, at points $x<y$ near one the expression $x/(1+\lambda(1-y))$ is well defined and strictly decreasing in $y$, also impossible for a copula. ◻



# Related Work

Mesiar, Komorníková and Komorník (Mesiar, Komorníková, and Komorník 2015) give the bivariate plus-sign perturbation, whose dependence measures are studied further in (Komorník, Komorníková, and Kalická 2017). The original problem list also gives the quotient for its three motivating copulas and credits the earlier product construction $CC^*$ to Kolesárová, Mesiar and Kalická (Kolesárová, Mesiar, and Kalická 2013). We treat the arbitrary-input quotient and the product perturbation as distinct transformations. The partition formula uses standard maxima and conditional distributions, with separate marginal-product measures to handle singular inputs.

# AI Usage

OpenAI Dot found the questions, derived the partition formula and counterexamples, proved the quotient range by checkerboards, checked the original signs, and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the source and related work, the partition argument for singular laws and boundaries, and all criteria, limits and counterexamples.





Kolesárová, Anna, Radko Mesiar, and Jana Kalická. 2013. “On a New Construction of 1-Lipschitz Aggregation Functions, Quasi-Copulas and Copulas.” *Fuzzy Sets and Systems* 226: 19–31. <https://doi.org/10.1016/j.fss.2013.01.005>.





Komorník, Jozef, Magda Komorníková, and Jana Kalická. 2017. “Dependence Measures for Perturbations of Copulas.” *Fuzzy Sets and Systems* 324: 100–116. <https://doi.org/10.1016/j.fss.2017.01.014>.





Mesiar, Radko, Magda Komorníková, and Jozef Komorník. 2015. “Perturbation of Bivariate Copulas.” *Fuzzy Sets and Systems* 268. <https://doi.org/10.1016/j.fss.2014.04.016>.





Mesiar, Radko, and Andrea Stupňanová. 2015. “Open Problems from the 12th International Conference on Fuzzy Set Theory and Its Applications.” *Fuzzy Sets and Systems* 261: 112–23. <https://doi.org/10.1016/j.fss.2014.07.012>.




