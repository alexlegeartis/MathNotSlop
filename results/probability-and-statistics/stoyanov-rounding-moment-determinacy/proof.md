# Original question

In his St Petersburg seminar of 10 October 2014, Stoyanov (Stoyanov 2014, Question 4, slide 18) introduced floor and nearest-integer rounding and conjectured that $X$ and $\lfloor X\rfloor$ share the same moment determinacy property. Moment determinacy means uniqueness among laws with the same moments on the specified state space.



**Theorem 1**. *There is a positive random variable $X$ with a $C^\infty$ density and all moments finite that is indeterminate even on the nonnegative half-line. Both $\lfloor X\rfloor$ and $\lfloor X+1/2\rfloor$ are moment determinate even on $\mathbb R$. In fact, the two rounded variables agree.*



# Three nearby points in each bin

Set $a=4$ and $x_{j,s}=a^j+s/8$ for $j\ge1$ and $s=0,1,2$. The canonical product $$F(z)=\prod_{j\ge1}\prod_{s=0}^2(1-z/x_{j,s})$$ converges locally uniformly, since $\sum_{j,s}x_{j,s}^{-1}$ is finite. These are all its zeros, and they are simple. We claim that the residues $c_{j,s}=1/F'(x_{j,s})$ satisfy $$|c_{j,s}|\le C a^{-3j^2/2+9j/2},
 \qquad
 \sum_{j,s}x_{j,s}^k c_{j,s}=0
 \quad(k=0,1,\ldots).
 \label{eq:residues}$$

For the uniform product estimates, note that $x_{j,s}\le(17/16)a^j$ and that $\prod_{j\in I,s}x_{j,s}\le C a^{3\sum_{j\in I}j}$ for every finite index set $I$: the excess factors are bounded by the convergent full product $\prod_j(1+a^{-j}/4)^3$. On $|z|=R_N=a^{N+1/2}$, for $j\le N$ write $$|1-z/x_{j,s}|\ge (R_N/x_{j,s})(1-x_{j,s}/R_N),$$ and for $j>N$ use $|1-z/x_{j,s}|\ge1-R_N/x_{j,s}$. The ratios inside the parentheses are at most $17/32$ and have sum uniformly bounded by geometric series. Their product is thus bounded below by a positive constant. The extracted factors give $$\min_{|z|=R_N}|F(z)|
 \ge c\,R_N^{3N}a^{-3N(N+1)/2}=c\,a^{3N^2/2}.$$ Thus $\oint_{|z|=R_N}z^k/F(z)\,dz$ tends to zero for every fixed $k$.

At $x_{j,s}$ the differentiated factor and the other two same-bin factors contribute at least $c a^{-3j}$ to $|F'(x_{j,s})|$, because the gaps are at least $1/8$. Extract $x_{j,s}/x_{i,t}$ from every factor of index $i<j$, contributing at least $c a^{3j(j-1)/2}$. The remaining losses, from ratios of points in different bins, again have a uniformly bounded sum and lie uniformly below one. Their product is bounded below. Hence $|F'(x_{j,s})|\ge c a^{3j^2/2-9j/2}$. This proves absolute convergence after every polynomial weight. The residue theorem on the above circles proves the vanishing sums in <a href="#eq:residues" data-reference-type="eqref" data-reference="eq:residues">[eq:residues]</a>.

# Indeterminacy before rounding

Let $w_j$ be the normalized weights proportional to $a^{-5j^2/4}$, and give $x_{j,s}$ mass $w_j/3$ in a law $\sigma$. By <a href="#eq:residues" data-reference-type="eqref" data-reference="eq:residues">[eq:residues]</a>, $\sup_{j,s}|c_{j,s}|/(w_j/3)$ is finite. Thus for sufficiently small fixed $\delta>0$ the two perturbations $$\sigma_\pm=\sigma\pm\delta\sum_{j,s}c_{j,s}\delta_{x_{j,s}}$$ are distinct positive probability laws with the same moments as $\sigma$. Convolve all three laws with the same smooth probability bump supported on $[0,1/16]$. Their moments still agree by the binomial formula, and the translates have disjoint supports, so the laws remain distinct. Let $X$ have the baseline convolution law. Its density is smooth by local finiteness of the bump sum, and it is indeterminate on the half-line.

All points in the $j$th cluster of $X$ lie in $[a^j,a^j+5/16]$. Both rounding operations therefore give the same law $\mu$, with mass $w_j$ at $a^j$.

# Determinacy after rounding

We show that polynomials are dense in $L^2((1+y^2)\mu(dy))$. Let $f$ be a finitely supported function on the atoms and choose $J$ past its support. Use $P_N(y)=\prod_{\ell=J}^N(1-y/a^\ell)$. The limit $P_\infty(a^j)>0$ exists for $j<J$. Choose a polynomial $R$ by finite interpolation so that $R(a^j)P_\infty(a^j)=f(a^j)$ at all $j<J$. Then $RP_N$ converges to $f$ at that finite head and vanishes on all atoms with $J\le j\le N$. For $j>N$, $$\begin{aligned}
 |P_N(a^j)|^2
 &\le a^{\,2(N-J+1)j-N(N+1)+J(J-1)}
 \le C_J a^{j^2},
\end{aligned}$$ by $2Nj-N^2\le j^2$. Including the degree of $R$, the weights $w_j$, and $1+a^{2j}$, the remaining squared error is bounded by $C\sum_{j>N}a^{-j^2/4+C'j}$, tending to zero. This proves density.

If $\nu$ on $\mathbb R$ has the same moments as $\mu$, approximate $1/(y-z)$ for nonreal $z$ by complex polynomials $Q$ in the weighted norm. The residual $\|(y-z)Q-1\|_{L^2(\mu)}$ tends to zero, and this norm is identical for $\nu$ by equality of polynomial moments. Since $|y-z|\ge|\operatorname{Im}z|$, the expectations of $Q$ converge to the Cauchy transforms under both measures. They agree, proving $\nu=\mu$.

# Related Work

Canonical-product residues and weighted polynomial approximation are classical tools in the Hamburger moment problem; see Borichev and Sodin (Borichev and Sodin 1998). Ostrovska and Turan (Ostrovska and Turan 2020) study discrete Stieltjes classes on geometric lattices. The construction here uses three nearby points to obtain indeterminacy before rounding, while one point per bin gives a determinate rounded law. No converse assertion is made.

# AI Usage

OpenAI Dot identified the source conjecture, constructed the three-point clusters and the smooth laws, and derived the residue and rounded-tail estimates.

# AI Reviewers

An independent OpenAI review checked the exact original scope, the circle and derivative bounds for the canonical product, the preservation of distinct equal-moment laws under smoothing, and the interpolation proof after rounding.





Borichev, Alexander, and Mikhail Sodin. 1998. “Density of Polynomials and the Hamburger Moment Problem.” *Comptes Rendus de l’Académie Des Sciences, Series I, Mathematics* 327 (1): 23–28. <https://doi.org/10.1016/S0764-4442(98)80095-5>.





Ostrovska, Sofiya, and Mehmet Turan. 2020. “Stieltjes Classes for Discrete Distributions of Logarithmic Type.” *Filomat* 34 (8): 2533–40. <https://doi.org/10.2298/FIL2008533O>.





Stoyanov, Jordan. 2014. “On the Moment (in)determinacy of Probability Distributions.” St Petersburg Seminar in Probability, 10 October. <https://www.mathnet.ru/PresentFiles/9529/stpeter_10_oct_2014.pdf#page=18>.




