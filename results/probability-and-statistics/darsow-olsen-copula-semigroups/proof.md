# Source and conventions

A copula is a bivariate distribution function with uniform margins on $[0,1]$. Write $\mathcal C$ for their set, $M(x,y)=\min(x,y)$ for the identity of the Markov product, and $\Pi(x,y)=xy$ for the independent copula. A semigroup satisfies $C_s*C_t=C_{s+t}$. On the real span of $\mathcal C$ the Minkowski norm is $$\|A\|_M=\inf\left\{\sum_j|b_j|: A=\sum_jb_jD_j,\quad D_j\in\mathcal C\right\}.$$ Darsow and Olsen (Darsow and Olsen 1995, sec. 6, p. 434) ask, using strong measurability on compact parameter intervals:

> *It is an open question whether a semigroup which is measurable in the sense of the uniform norm is necessarily continuous.*

On the same page they ask whether uniform-norm right continuity at zero forces Minkowski measurability, and whether the generator in their Theorem 6.3 must be a difference $C-E$ with $E*E=E$ and $E*C=C*E=C$.

# Two measurability questions



**Theorem 1**. *If $t\mapsto C_t$ is strongly measurable in the uniform norm, it is continuous on $(0,\infty)$ in $W^{1,p}$ for each $1\le p<\infty$ and in the uniform norm. In contrast, a uniformly continuous curve of copulas forming a semigroup need not be strongly Minkowski measurable.*





*Proof.* For the first assertion it suffices to combine two facts already proved by Darsow and Olsen. Their Theorem 4.4 identifies the uniform topology on $\mathcal C$ with its weak $W^{1,2}$ topology. Thus $t\mapsto C_t$ is weakly measurable in $W^{1,2}$ and strongly measurable by separability. The uniform bound and the multiplication bound in their Theorem 6.2 hold for the $W^{1,1}$ copula seminorm: the multiplier bound is $2$ by (Darsow and Olsen 1995, (6.1), p. 434). Consequently that theorem gives $W^{1,1}$ continuity on $(0,\infty)$; the finite Sobolev topologies agree on $\mathcal C$ by their Lemma 4.1. Equi-Lipschitzness on the compact square upgrades $L^1$ convergence to uniform convergence. At zero, the measurable example $C_0=M$, $C_t=\Pi$ for $t>0$ shows that no such conclusion need hold.

For the other assertion take $C_t$ to be the law of $(U,U+t\bmod1)$ with $U$ uniform. Composition gives the semigroup law. For each rectangle $[0,x]\times[0,y]$, translating the second circular interval changes its preimage by measure at most twice the circular displacement. Hence $t\mapsto C_t$ is Lipschitz in the uniform norm. For distinct $s,t\in(0,1)$ the two graph measures are mutually singular, so their difference has total variation norm $2$. This norm is bounded above by the Minkowski norm, which in turn is at most $2$ for the difference of two copulas. No conull subset of a nondegenerate interval in $(0,1)$ has separable Minkowski image, contradicting a necessary condition for strong measurability. ◻



# The least jump rate

Suppose $\|C_t-E\|_M\to0$ as $t\downarrow0$, with $E=C_0$. Darsow and Olsen’s Theorem 6.3 gives $C_t=\exp_E(tA)$, $A\in\operatorname{span}(\mathcal C)$, with $EA=AE=A$; the constant term of the exponential is $E$. We write juxtaposition for the Markov product.



**Theorem 2**. *For $a>0$, there is a copula $C$ with $EC=CE=C$ and $A=a(C-E)$ if and only if $a\ge\|A\|_M/2$. Thus the literal unit-rate formula holds exactly when $\|A\|_M\le2$. At any permitted rate, $$C_t=e^{-at}\left(E+\sum_{j\ge1}\frac{(at)^j}{j!}C^{j}\right).$$ For $A=0$ the semigroup is constant.*





*Proof.* Identify copulas with doubly stochastic Markov operators on the real space $L^2[0,1]$ via conditional transition kernels; the product is composition (Darsow, Nguyen, and Olsen 1992). They preserve constants and integrals and are contractions by Jensen’s inequality. Thus $\|A\|_{\mathrm{op}}\le\|A\|_M$, and $A$ is also the operator-norm derivative at zero. In particular $A\mathbf 1=A^*\mathbf 1=0$, with $A^*$ the Hilbert adjoint. Every representation of $A$ as a linear combination of copulas has coefficients summing to zero. Collecting signs gives $A=b(D-F)$ with $D,F\in\mathcal C$ and $\inf b=\|A\|_M/2=:m$.

As an idempotent contraction on a Hilbert space, $E$ is an orthogonal projection: contractivity on $f+th$ for $f$ in the range and $h$ in the kernel gives $f\perp h$. Its fixed real subspace is closed under absolute values, since $E|f|\ge|Ef|=|f|$ for each fixed $f$, and integrals coincide. Hence it is a closed lattice containing constants. All level indicators of a fixed $f$ are fixed: approximate $\mathbf 1_{\{f>c\}}$ in $L^2$ by $\min(1,n(f-c)_+)$. Intersections and complements of fixed indicators are fixed as well. Two nonnegative fixed functions can therefore be approximated in $L^2$ by positive or zero step functions on common finite partitions with fixed indicators.

For distinct cells $U,V$ of any such partition, differentiating $\langle\mathbf 1_U,C_t\mathbf 1_V\rangle\ge0$ at zero gives $\langle\mathbf 1_U,A\mathbf 1_V\rangle\ge0$, since $E\mathbf 1_V=\mathbf 1_V$. On a diagonal cell, $A=b(D-F)$ gives $$\langle\mathbf 1_U,A\mathbf 1_U\rangle\ge-b\langle\mathbf 1_U,F\mathbf 1_U\rangle
 \ge-b|U|.$$ Taking the infimum over representations proves $\langle\mathbf 1_U,(A+mE)\mathbf 1_U\rangle\ge0$. The partition approximation gives $\langle f,(A+mE)g\rangle\ge0$ for every pair of nonnegative fixed functions. For arbitrary nonnegative $f,g$ replace them by $Ef,Eg$ using $E=E^*$ and $EAE=A$. Thus $A+mE$ is positive on the whole space.

For $a\ge m$, $a>0$, it follows that $C=E+A/a$ is positive, preserves constants and integrals, and lies in the span of copulas. The resulting linear combination of distribution functions has nonnegative rectangle increments by positivity of the operator and uniform margins, hence it is a copula. We have $EC=CE=C$. Conversely $A=a(C-E)$ implies $\|A\|_M\le2a$. Exponentiation gives the stated series, with $E$ acting as the identity on the range in question. ◻



For a concrete unit-rate failure, take $C_t=e^{-bt}M+(1-e^{-bt})\Pi$ with $b>1$. Its generator $b(\Pi-M)$ has norm $2b$, by mutual singularity of area measure and diagonal measure. No difference of two copulas, even with a different idempotent, can have that norm.

# Related Work

Darsow, Nguyen and Olsen (Darsow, Nguyen, and Olsen 1992) introduced the Markov product. Darsow and Olsen (Darsow and Olsen 1995) prove the analytic representation for bounded generators and already construct semigroups from a Poisson series with arbitrary rate. Thus the literal fixed-rate counterexample is implicit in their construction, and the positive-time continuity proof is a reduction to their own theorems. Lagerås (Lagerås 2010, Example 6) explains why a Poisson representation cannot cover *all* time-homogeneous Markov copulas. The rate theorem above concerns the smaller Minkowski-continuous class and gives an exact constant.

# AI Usage

OpenAI Dot developed the fixed-space positivity argument and rotation example, checked the original norm conventions, and wrote the note.

# AI Reviewers

An independent OpenAI Dot review checked the semigroup hypotheses, Markov-operator reduction, fixed-indicator approximation, sharp normalization and the graph-measure obstruction.





Darsow, William F., Bao Nguyen, and Elwood T. Olsen. 1992. “Copulas and Markov Processes.” *Illinois Journal of Mathematics* 36 (4): 600–642. <https://doi.org/10.1215/ijm/1255987328>.





Darsow, William F., and Elwood T. Olsen. 1995. “Norms for Copulas.” *International Journal of Mathematics and Mathematical Sciences* 18 (3): 417–36. <https://doi.org/10.1155/S0161171295000536>.





Lagerås, Andreas N. 2010. “Copulas for Markovian Dependence.” *Bernoulli* 16 (2): 331–42. <https://doi.org/10.3150/09-BEJ214>.




