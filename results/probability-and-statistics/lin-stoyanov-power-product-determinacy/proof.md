# Original question

A law with all moments finite is moment determinate if there is no other probability law on the specified state space with the same moments. In March 2014, Lin and Stoyanov (Lin and Stoyanov 2015, sec. 2) asked:

> Is it true that the random variables $X_n$ and $Y_n$ share the same moment determinacy property?

Here $X_n=X^n$, $Y_n=X_1\cdots X_n$ for independent copies of $X$, and the question is on the nonnegative half-line. The article appeared in print in 2015. Stoyanov stated the positive-law conjecture in October 2014 (Stoyanov 2014, Question 6, slide 18). The separate signed-real comparison is not the subject of this note.



**Theorem 1**. *There is a positive $X$ with moments of every order such that each $X^n$ is Hamburger moment determinate, while each $X_1\cdots X_n$ for $n\ge2$ is Stieltjes moment indeterminate. The same separation can be realized by a $C^\infty$ density positive on $(1,\infty)$.*



# An explicit mixed law

Let $X$ be the equal mixture of the uniform law on $[1,2]$ and the discrete law with weights proportional to $e^{-j^3}$ at $2^j$, $j\ge1$. All moments are finite.

#### The powers.

Fix $n\ge1$, put $a=2^n$, and write $\mu$ for the law of $X^n$. We show that polynomials are dense in $L^2((1+y^2)\mu(dy))$. Let $f$ be continuous and compactly supported, and choose $J\ge2$ so that its support in $[1,\infty)$ is contained in $[1,a^{J-1}]$. On this interval the product $$P(y)=\prod_{j\ge J}(1-y/a^j)$$ converges uniformly to a strictly positive continuous function. If $P_N$ is its truncation through $N$, approximate $f/P$ on that interval by a fixed polynomial $R$. Then $RP_N$ is close to $f$ on the interval for large $N$, and vanishes at every intermediate atom $a^j$ with $J\le j\le N$. If $d=\deg R$, the squared error from atoms with $j>N$ is bounded by $$C\sum_{j>N}\exp\{-j^3+(2N+2d+2)j\log a\}
 \longrightarrow0.$$ Indeed $|P_N(a^j)|\le a^{Nj}$ and $N<j$, so the exponent is eventually at most $-j^3/2$. This gives density, since continuous compactly supported functions are dense.

For completeness, if $\nu$ on $\mathbb R$ has the same moments as $\mu$, fix a nonreal $z$ and approximate $1/(y-z)$ by polynomials $Q$ in the weighted norm. Then $\|(y-z)Q-1\|_{L^2(\mu)}$ tends to zero. This norm is identical under $\nu$, by equality of the integral of its polynomial square. Dividing by $|y-z|$ shows that $Q$ also approximates the resolvent in $L^2(\nu)$. The means of the polynomials agree, proving equality of the Cauchy transforms and hence of the measures.

#### The products.

The product $X_1X_2$ contains a continuous component with density at least $c e^{-j^3}2^{-j}$ on $(2^j,2^{j+1})$: take the first factor uniform and the second at $2^j$. This component dominates a positive constant multiple of $$d(x)=\frac1{24}e^{-(x-2)^{1/4}}\mathbf 1_{\{x\ge2\}} .$$ On finitely many tiles this follows from a positive lower bound, and on the tail the term $2^{j/4}$ in the exponent of $d$ outgrows $j^3+j\log2$. The two distinct densities $d(x)(1\pm\tfrac12\sin((x-2)^{1/4}))$ have the same moments as $d$; this is the classical sine perturbation (Lin 2017), translated by two. With $t=(x-2)^{1/4}$, it suffices to check $$\int_0^\infty t^{4k+3}e^{-t}\sin t\,dt
   =\Gamma(4k+4)\operatorname{Im}(1-i)^{-4k-4}=0
 \qquad(k\ge0).$$ Replacing the dominated submeasure by either perturbation keeps all moments and gives distinct positive laws.

This distinction persists on multiplication by any independent factor supported on $[1,\infty)$. Indeed two distinct laws supported there differ in some negative integer moment, by uniqueness of the moments of their reciprocals on $[0,1]$. Multiplication by a common independent factor multiplies this negative moment by a strictly positive number, while preserving equality of all nonnegative integer moments. This applies to every higher iid product.

# A smooth density with positive tail

We give a smooth version to distinguish the example from regularity results that impose a tail shape, not just smoothness and positivity. Start with a smooth bump supported on $[1,8]$, positive on $(1,8)$, of mass one. For each $j\ge1$ reserve a smooth bump $u_j$ of mass $e^{-j^3}$ supported in $[(1-\eta_j)2^j,(1+\eta_j)2^j]$, with $0<\eta_j\le0.01$. Also reserve a bump $v_j$ with a strictly positive mass at most $e^{-j^3}$, supported on $[0.995\cdot2^j,1.005\cdot2^{j+1}]$ and positive on its interior. Sum all these bumps and normalize. This will give a locally finite smooth density positive on $(1,\infty)$. The widths and the masses of $v_j$ are chosen next.

Enumerate the tests $(n,z,\epsilon)$ with $n$ a positive integer, $z=i(1+1/k)$ for $k\ge1$, and $\epsilon=1/\ell$ for $\ell\ge1$. At each test, fix the bumps successively through a new finite index. Our goal for this test is a polynomial $Q$ with $\|(y-z)Q(y)-1\|_{L^2}<\epsilon$ for $y=X^n$, uniformly over choices still to be made.

Choose $J\ge4$ past the assigned indices, so $4\sum_{j\ge J}e^{-j^3}<\epsilon^2/4$, and assign any unused bumps through $J-1$ within their bounds. Their supports, the base and any allowed $u_J$ lie in $[1,1.02\cdot2^J]$. On the corresponding compact $y$-interval the product $P(y)=\prod_{j>J}(1-y/2^{nj})$ is uniformly convergent and positive. Approximate $1/[(y-z)P(y)]$ there by a fixed polynomial $R$. For all large $N$, the polynomial $$Q_N(y)=R(y)\prod_{J<j\le N}(1-y/2^{nj})$$ then gives squared error at most $\epsilon^2/4$ on the compact head, using the common upper bound on the total unnormalized mass. On all supports of index $j>N$, $x\le2^{j+2}$, so for $y=x^n$ the squared residual is at most $C(1+2^{n(j+2)})^{2(\deg R+N+1)}$. With their masses this gives a summable tail bounded by $C\sum_{j>N}\exp(-j^3+O(j^2))$ for the fixed test. Enlarge $N$ to make it smaller than $\epsilon^2/4$.

For $J<j\le N$, choose the widths of $u_j$ so $|(x^n-z)Q_N(x^n)|\le1$ on their supports, possible by the zero at $2^j$. Their contribution is at most $4\sum_{j\ge J}e^{-j^3}$. For $J\le j\le N$ choose the masses of $v_j$ positive and small enough that their total contribution is less than $\epsilon^2/4$. All current errors are now fixed uniformly over future choices. The enumeration guarantees arbitrarily small residuals for every $(n,z)$; normalization cannot increase the squared errors since the base has mass one. The previous resolvent argument gives agreement of the Cauchy transforms at the prescribed $z$’s, and holomorphy then gives agreement everywhere in the upper half-plane. Thus every power is Hamburger determinate.

Finally the base has a positive minimum on $[2,6]$. Conditional on one factor from $u_j$ and one from the base, the product density is bounded below by $c e^{-j^3}2^{-j}$ on $[2.9\cdot2^j,5.8\cdot2^j]$: dividing by any point in the $u_j$ support leaves a point in $[2,6]$. These intervals tile a whole tail. Use the same shifted sine perturbation, now starting at six, and the same multiplication argument as before. This proves the smooth extension.

# Related Work

Lin and Stoyanov (Lin and Stoyanov 2015) prove agreement for generalized gamma and half-logistic examples. Kopanov and Stoyanov (Kopanov and Stoyanov 2017) obtain conditional agreement using Lin’s tail condition on the logarithmic derivative of a density. The smooth construction here does not satisfy that extra shape assumption. Stoyanov, Lin and DasGupta (Stoyanov, Lin, and DasGupta 2014) give counterexamples for real-valued variables; the question on nonnegative variables is separate. The present construction uses sparse tails for polynomial approximation and multiplication by a compactly supported component to fill their gaps.

# AI Usage

OpenAI Dot identified the exact nonnegative question, constructed the sparse-tail witness and its smooth extension, derived the polynomial and density bounds, and drafted this note.

# AI Reviewers

An independent OpenAI review checked the source scope, weighted resolvent approximation, product density and sine replacement, and the diagonal smooth construction for all powers and products.





Kopanov, Petar, and Jordan Stoyanov. 2017. “Lin’s Condition for Functions of Random Variables and Moment Determinacy of Probability Distributions.” *Comptes Rendus de l’Académie Bulgare Des Sciences* 70 (5): 611–18. <https://eprints.ncl.ac.uk/238787>.





Lin, Gwo Dong. 2017. “Recent Developments on the Moment Problem.” *Journal of Statistical Distributions and Applications* 4: 5. <https://doi.org/10.1186/s40488-017-0059-2>.





Lin, Gwo Dong, and Jordan Stoyanov. 2015. “Moment Determinacy of Powers and Products of Nonnegative Random Variables.” *Journal of Theoretical Probability* 28 (4): 1337–53. <https://doi.org/10.1007/s10959-014-0546-z>.





Stoyanov, Jordan. 2014. “On the Moment (in)determinacy of Probability Distributions.” St Petersburg Seminar in Probability, 10 October 2014. <https://www.mathnet.ru/PresentFiles/9529/stpeter_10_oct_2014.pdf#page=18>.





Stoyanov, Jordan, Gwo Dong Lin, and Anirban DasGupta. 2014. “Hamburger Moment Problem for Powers and Products of Random Variables.” *Journal of Statistical Planning and Inference* 154: 166–77. <https://doi.org/10.1016/j.jspi.2013.11.002>.




