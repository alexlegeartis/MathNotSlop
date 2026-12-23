# The conjecture

Let $\lambda$ be uniform on $E=[-1/2,1/2]^2$ with Euclidean distance. For two independent $n$-point samples from $\lambda$, let $T_n$ be the minimum total length of a bipartite matching. Ganesh and O’Connell (Ganesh and O’Connell 2007, sec. 4, eq. (4.21)) consider the variance supremum over centered $1$-Lipschitz observables and conjecture:

> *We conjecture that, in (4.21), the supremum is achieved at $f=\varphi\in\mathcal F_0$* , $\displaystyle \varphi(x,y)=\frac{x+y}{\sqrt2}$.

They also propose the diagonal projection as maximizer of the symmetrized log-moment-generating function at every parameter, and finally of every even cumulant. These proposals predict explicit rate functions. We disprove the rate predictions themselves, not merely a sufficient condition for them.

# A transverse cubic



**Theorem 1**. *There is a centered $1$-Lipschitz $f:E\to\mathbb R$ with $\operatorname{Var}_\lambda f>1/12$.*





*Proof.* For $X$ uniform on $E$, set $$e=(1,2)/\sqrt5,\quad v=(-2,1)/\sqrt5,\qquad T=e\cdot X,\quad S=v\cdot X .$$ On $E$ the gradient of $S^3$ is perpendicular to $e$ and has norm at most $L=27/20$, since $|S|\le3/(2\sqrt5)$. Hence the odd polynomial $$f(X)=\frac{T+\varepsilon S^3}{\sqrt{1+\varepsilon^2 L^2}},
 \qquad \varepsilon=\frac1{100},$$ is centered and $1$-Lipschitz. Each coordinate has second moment $1/12$ and fourth moment $1/80$. Independence and symmetry give $$\mathbb ETS^3=\frac{-6/80+18/144}{25}=\frac1{500}.$$ Thus $(1+\varepsilon^2L^2)(\operatorname{Var}f-1/12)$ is at least $2\varepsilon/500-\varepsilon^2L^2/12>0$. ◻



Every unit projection has variance $1/12$. The perturbation wins because the covariance term is first order, whereas restoring the Lipschitz constant costs only second order.

#### Consequences for the matching rates.

Put $V=\sup_{\operatorname{Lip}(g)\le1}\operatorname{Var}_\lambda g$. By the variational principles in (Ganesh and O’Connell 2007; Barthe and O’Connell 2009), the moderate-deviation rate is $J_1(x)=x^2/(4V)<3x^2$ for every $x>0$. For the large-deviation rate, set $$L_g(\theta)=\log\mathbb Ee^{\theta g}+\log\mathbb Ee^{-\theta g}.$$ Since $g$ is bounded, $L_g(\theta)=\operatorname{Var}(g)\theta^2+O(\theta^4)$ near zero. Therefore $L_f(\theta)>L_\varphi(\theta)$ for every sufficiently small nonzero $\theta$. For any nonconstant $g$, strict local convexity and inversion of $L_g'$ give $L_g^*(x)=x^2/(4\operatorname{Var}(g))+O(x^4)$ for its Legendre transform near zero. Global convexity ensures that the local maximizer in this transform is global. Hence $I_1(x)=\inf_g L_g^*(x)\le L_f^*(x)<L_\varphi^*(x)$ throughout some interval $0<x<x_0$. The even-cumulant conjecture fails already for the second cumulant. These conclusions do not identify the true maximizing function, compute its variance, or concern the distinct bottleneck-matching problem.

# What makes a linear observable extremal?



**Theorem 2**. *Let $X$ be centered in $\mathbb R^d$, $d\ge2$, with $\operatorname{Cov}X=\sigma^2 I$, $\sigma>0$. If$$\sup_{\operatorname{Lip}(f)\le1}\operatorname{Var}(f(X))=\sigma^2,$$then the law of $X$ is invariant under every orthogonal transformation.*





*Proof.* Take orthogonal unit vectors $e,v$ and a bounded $L$-Lipschitz function $g$ on the line. The function $$x\longmapsto\frac{e\cdot x+\varepsilon g(v\cdot x)}
                        {\sqrt{1+\varepsilon^2L^2}}$$ is $1$-Lipschitz by Cauchy–Schwarz on the two orthogonal projections. If its variance cannot exceed that of $e\cdot X$, the first-order term must vanish for both signs of $\varepsilon$: $\mathbb E[(e\cdot X)g(v\cdot X)]=0$. This is the orthogonal regression criterion of Eaton (Eaton 1986); for completeness, take sine and cosine tests. The characteristic function $\psi(\xi)=\mathbb Ee^{i\xi\cdot X}$ is $C^1$ and has zero tangential derivative on every centered sphere. Such spheres are connected in dimension at least two, so $\psi$ is radial. Uniqueness of characteristic functions proves the assertion. ◻





**Corollary 1**. *Among uniform laws on full-dimensional convex bodies in isotropic position, affine functions maximize Lipschitz variance exactly for Euclidean balls. Among centered isotropic laws with independent coordinates, they do so exactly for Gaussian laws.*





*Proof.* Spherical symmetry of a uniform law forces its support, the entire closed body, to be rotationally invariant, hence a ball. Sufficiency is the ball theorem of Barthe and O’Connell (Barthe and O’Connell 2009). For a product law, spherical symmetry forces the coordinate characteristic functions to be identical and real-even, say $h$. By independence, $H(s+t)=H(s)H(t)$ for $s,t\ge0$, with $H(t)=h(\sqrt t)$. Continuity, $H(0)=1$, and $H(t)=H(t/2)^2$ imply strict positivity, and then the additive logarithm is linear. The variance fixes $h(u)=e^{-\sigma^2u^2/2}$. This is the classical Herschel–Maxwell argument. Gaussian sufficiency is the Gaussian Poincaré inequality. No sufficiency for general radial measures is asserted. ◻



# Related Work

Ganesh and O’Connell supplied the matching variational formulas (Ganesh and O’Connell 2007). Barthe and O’Connell solved the Gaussian and ball problems and observed that a vertex-distance beats affine functions on the equilateral triangle (Barthe and O’Connell 2009, Remark 2). Bobkov and Houdré treated product laws for the different $\ell_1$ metric (Bobkov and Houdré 1996). Eaton’s regression theorem predates the radial criterion used here (Eaton 1986). Our contribution is the Euclidean square witness, its consequences for both matching rates, and the reduction of Lipschitz-variance optimality to that criterion.

# AI Usage

OpenAI Dot developed the transverse perturbation, computed the square witness, derived its matching and rigidity consequences, checked the original question and related literature, and drafted the note.

# AI Reviewers

A separate OpenAI Dot reviewer verified the cubic covariance and gradient bound, the strict moderate- and large-deviation comparisons, and the radial necessity argument and its use of prior results. No human or proof-assistant verification is claimed.





Barthe, Franck, and Neil O’Connell. 2009. “Matchings and the Variance of Lipschitz Functions.” *ESAIM: Probability and Statistics* 13: 400–408. <https://doi.org/10.1051/ps:2008018>.





Bobkov, S. G., and C. Houdré. 1996. “Variance of Lipschitz Functions and an Isoperimetric Problem for a Class of Product Measures.” *Bernoulli* 2: 249–55. <https://doi.org/10.3150/bj/1178291721>.





Eaton, Morris L. 1986. “A Characterization of Spherical Distributions.” *Journal of Multivariate Analysis* 20: 272–76. <https://doi.org/10.1016/0047-259X(86)90083-7>.





Ganesh, Ayalvadi, and Neil O’Connell. 2007. “Large and Moderate Deviations for Matching Problems and Empirical Discrepancies.” *Markov Processes and Related Fields* 13: 85–98. <https://maths.ucd.ie/~noconnell/pubs/goc06.pdf>.




