# The problem

At the 2007 AIM workshop on algorithmic convex geometry, O’Donnell asked whether preserving variance one characterizes cylinders in the corresponding direction, and whether variance $1-\varepsilon$ implies a small symmetric difference with such a cylinder (O’Donnell 2007, Problem 4, p. 1). We take symmetric difference in standard Gaussian measure. The rate below is uniform over convex sets in each dimension; it does not assert dimension-independent stability.



**Theorem 1**. *Let $K\subset\mathbb R^n$ be a convex set of positive standard Gaussian measure, and let $\theta$ be a unit vector. Put $\varepsilon=1-\operatorname{Var}
(\langle X,\theta\rangle)$, where $X$ is standard Gaussian conditioned on $K$. There is a cylinder $C$ with convex base and axis $\mathbb R\theta$ such that $$\gamma_n(K\triangle C)\le C_0 n^{1/6}\varepsilon^{1/3}.$$ Here the empty base is allowed. At $\varepsilon=0$ this gives a cylinder up to Gaussian-null sets, hence literally if $K$ is closed. No estimate tending to zero with $\varepsilon$ can hold uniformly for the ratio $\gamma_n(K\triangle C)/\gamma_n(K)$.*



# A product coupling along the given axis

Write $\mu=\gamma_n(\cdot\mid K)$, $a=\gamma_n(K)$, and $m=\mathbb E_\mu\langle X,\theta\rangle$. We may take $K$ closed since its convex boundary is null. Use Caffarelli’s contraction theorem (Caffarelli 2000) for the gradient transport $T$ from $\gamma_n$ to $\mu$. The target potential is $|x|^2/2+I_K$, where $I_K$ is zero on $K$ and $+\infty$ elsewhere; the hard constraint follows as well by approximating $I_K$ with convex squared-distance penalties.

For $Z\sim\gamma_n$ the derivative satisfies $0\preceq DT\preceq I$ almost everywhere. Poincaré gives $\mathbb E\|DT\,\theta\|^2\ge1-\varepsilon$, and $\|DT\,\theta\|^2\le\langle DT\,\theta,\theta\rangle$. Therefore $$\mathbb E\|(DT-I)\theta\|^2\le\varepsilon.$$ Write $Z=(Z_1,Z')$ and $T=(T_1,T')$ in the coordinates of the axis and its orthogonal complement. Poincaré gives $\mathbb E|T_1(Z)-Z_1-m|^2\le\varepsilon$. If $W_1$ is an independent standard scalar Gaussian, one-dimensional conditional Poincaré gives $$\mathbb E\| T'(Z_1,Z')-T'(W_1,Z')\|^2
 =2\mathbb E\operatorname{Var}(T'(Z_1,Z')\mid Z')
 \le 2\varepsilon ,$$ where the conditional variance is summed over coordinates. The vector $(Z_1,T'(W_1,Z'))$ has law $\nu=\gamma_1\otimes\mu_{\theta^\perp}$. This coupling proves $$W_2^2(\mu,\nu)\le 3\varepsilon+m^2. \label{eq:transport}$$

# The conditioning-mass factor

Suppose $a<1$, as otherwise there is nothing to prove. Let $F(t)=\gamma_n(K+t\theta)$ and $g(t)=\Phi^{-1}(F(t))$, with $\Phi,\phi$ the standard scalar Gaussian distribution and density. Ehrhard’s inequality (Ehrhard 1983) says $g$ is concave, since Minkowski interpolation of the translates gives the intermediate translate. At zero, differentiation under the translated Gaussian integral gives $(\log F)'=-m$ and $(\log F)''=-\varepsilon$. Writing $\lambda=\phi/\Phi$ and using $\lambda'(x)=-\lambda(x)(x+\lambda(x))$ gives $$\varepsilon\ge\frac{g(0)+\lambda(g(0))}{\lambda(g(0))}\,m^2.$$ The denominator of $\phi(x)/(x+\lambda(x))$ is positive, and this ratio is universally bounded. For $x\ge0$ the ratio is at most $\Phi(x)$. For $x=-r<0$, $x+\lambda(x)$ is the mean excess above $r$ for a standard normal conditioned to exceed $r$. It is at least $c/(1+r)$: its numerator in the ratio of excess integrals is bounded below by integrating $u\exp(-ru-u^2/2)$ over $[(1+r)^{-1},2(1+r)^{-1}]$, and its denominator is at most $\min(\sqrt{\pi/2},1/r)$. It follows that $a m^2\le C\varepsilon$. Combined with <a href="#eq:transport" data-reference-type="eqref" data-reference="eq:transport">[eq:transport]</a>, this proves the *weighted* bound $$\gamma_n(K)\,W_2^2(\mu,\nu)\le C\varepsilon. \label{eq:weighted}$$ An unweighted estimate of this form need not hold for the unshifted product.

# From the coupling to a cylinder

Let $c(z)$ be the scalar Gaussian mass of the fiber of $K$ above $z\in\theta^\perp$. By Prékopa’s theorem the base $\{c\ge1/2\}$ is convex; closedness of $K$ and reverse Fatou give a closed base. Its cylinder $C$ minimizes the Gaussian symmetric difference over measurable cylinders, since it takes the better choice independently in each fiber. In particular $$\gamma_n(K\triangle C)
 =\int \min(c,1-c)\,d\gamma_{n-1}
 \le 2\int c(1-c)\,d\gamma_{n-1}
 = 2a\,\nu(K^c).$$ The density of $\nu$ relative to $\gamma_n$ is $c(z)/a\le1/a$. For $r>0$ and the closed $r$-neighborhood $K_r$, any coupling to $\mu$ bounds the mass of $\nu$ outside $K_r$ by its mean squared distance divided by $r^2$. Thus <a href="#eq:weighted" data-reference-type="eqref" data-reference="eq:weighted">[eq:weighted]</a> gives $$\gamma_n(K\triangle C)
 \le 2\gamma_n(K_r\setminus K)+C\varepsilon/r^2.$$ The Gaussian area of the boundary of each convex parallel set is at most $4n^{1/4}$ by Ball’s bound (Ball 1993). Coarea for distance to $K$ therefore bounds the first term by $8n^{1/4}r$. For $\varepsilon>0$ take $r=\varepsilon^{1/3}n^{-1/12}$, and for $\varepsilon=0$ let $r$ tend to zero. Two closed full-dimensional convex sets with null symmetric difference coincide, proving the exact statement for closed sets. The converse for cylinders is immediate from Gaussian independence.

# Relative error

In dimension two let $\theta=e_1$ and $$K_\delta=\{x:\delta x_1+\sqrt{1-\delta^2}\,x_2\ge1/\delta\}.$$ Conditionally on $K_\delta$, $X_1=\delta U+\sqrt{1-\delta^2}V$, where $U$ is standard normal conditioned to exceed $1/\delta$ and $V$ is an independent standard normal. The variance deficit is between $0$ and $\delta^2$. For $R=1/\delta$, translating the normal tail integral gives $\Pr(U-R>s)\le e^{-Rs}$ for $s\ge0$, so $\delta U$ tends to $1$. Consequently the marginal of $X_1$ tends to $N(1,1)$, whereas for every positive-mass cylinder it is $N(0,1)$. Testing $X_1\ge1/2$ bounds the total variation distance below uniformly. For Gaussian restrictions to two sets, total variation is at most the symmetric difference divided by the first set’s mass, by first comparing the two indicators with the same normalization. This proves the relative obstruction.

# Related work

The equality case follows from Gaussian Brascamp–Lieb rigidity; see Livshyts (Livshyts 2024). Vempala’s finite-facet and spectral-subspace result uses Gaussian total variation (Vempala 2010, sec. 4.4). De Philippis and Figalli, and subsequently Courtade and Fathi, established quantitative Gaussian product splitting in transport distances (De Philippis and Figalli 2017; Courtade and Fathi 2020). Here the direction is prescribed and the conclusion is a Gaussian symmetric-difference bound for the set itself, with no facet-count assumption.

# AI Usage

OpenAI Dot identified the AIM question, derived the prescribed-axis product coupling and conditioning-mass estimate, converted them into a convex-cylinder comparison, and constructed the relative-error example.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, weighted transport estimate, mean and boundary-layer bounds, and rare-halfspace obstruction.





Ball, Keith. 1993. “The Reverse Isoperimetric Problem for Gaussian Measure.” *Discrete & Computational Geometry* 10: 411–20. <https://doi.org/10.1007/BF02573986>.





Caffarelli, Luis A. 2000. “Monotonicity Properties of Optimal Transportation and the FKG and Related Inequalities.” *Communications in Mathematical Physics* 214: 547–63. <https://doi.org/10.1007/s002200000257>.





Courtade, Thomas A., and Max Fathi. 2020. “Stability of the Bakry–Émery Theorem on $\mathbb R^n$.” *Journal of Functional Analysis* 279: 108523. <https://doi.org/10.1016/j.jfa.2020.108523>.





De Philippis, Guido, and Alessio Figalli. 2017. “Rigidity and Stability of Caffarelli’s Log-Concave Perturbation Theorem.” *Nonlinear Analysis* 154: 107–14. <https://arxiv.org/abs/1605.09702>.





Ehrhard, Antoine. 1983. “Symétrisation Dans l’espace de Gauss.” *Mathematica Scandinavica* 53: 281–301. <https://doi.org/10.7146/math.scand.a-12035>.





Livshyts, Galyna V. 2024. “On a Conjectural Symmetric Version of Ehrhard’s Inequality.” *Transactions of the American Mathematical Society* 377: 5027–85. <https://doi.org/10.1090/tran/9177>.





O’Donnell, Ryan. 2007. “Problem 4 in Problems from the AIM Workshop on Algorithmic Convex Geometry.” American Institute of Mathematics, Palo Alto, November 5–9, p. 1; compiled by Navin Goyal. <https://aimath.org/WWN/convexgeometry/convexgeometry.pdf#page=1>.





Vempala, Santosh S. 2010. “Learning Convex Concepts from Gaussian Distributions with PCA.” In *51st Annual IEEE Symposium on Foundations of Computer Science*, 124–30. <https://doi.org/10.1109/FOCS.2010.19>.




