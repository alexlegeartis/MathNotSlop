For a positive integrable weight $w$ on a bounded interval $[a,b]$, let $x_1<\cdots<x_n$ be its Gaussian nodes and $L_j$ their fundamental interpolation polynomials. Set $U_{ij}=\int_a^{x_i}L_j(t)w(t)\,dt$. The weighted form of Stenger’s 2015 conjecture (Stenger, Baumann, and Koures 2015), as formulated in (Gautschi and Hairer 2019, Eq. (3)), asks for all eigenvalues to have positive real part, also with integrals from $x_i$ to $b$. Gautschi and Hairer gave a positive-weight size-nine counterexample (Gautschi and Hairer 2019, Example 10). We determine the least unstable size for this weighted problem, not for unweighted integrals at weighted nodes or for sinc matrices.

# Sizes one and two

Size one is positive. For size two, affinely normalize the two nodes to $0,1$ and absorb the Jacobian in the weight. Write $A,B$ for the integrals of $1-t,t$ from $a$ to $0$ against the weight, and $C,D$ for the corresponding integrals from $0$ to $1$. Then $$U=\begin{pmatrix}A&B\\A+C&B+D\end{pmatrix}.$$ Its trace is $A+B+D>0$, since $A+B$ integrates $1$. Its determinant is $AD-BC>0$, since $A,C,D>0>B$. Thus both eigenvalues have positive real part.

# An exact three-node construction

Consider four atoms at $(-5,1,11,30)$ with masses $(18183,385000,380625,990)$ on $[-6,31]$. For $p(t)=t(t-10)(t-20)$, the three sums $\sum_i w_i p(t_i)t_i^k$ vanish for $k=0,1,2$. Indeed the masses are proportional to $1/[p(t_i)\prod_{j\ne i}(t_i-t_j)]$, and the elementary interpolation of $t^k$ at four points has zero cubic coefficient. Thus the Gaussian nodes are $0,10,20$. Evaluating the fundamental polynomials $(t-10)(t-20)/200$, $t(20-t)/100$, $t(t-10)/200$ gives the left-integration matrix $M/8$, where $$M=\begin{pmatrix}
 272745&-181830&54549\\
 2906145&403370&-84051\\
 2769120&3417920&83424
 \end{pmatrix}.$$ In $\det(sI+M)=s^3+Ts^2+Bs+C$, the coefficients are $$\begin{aligned} T&=759539,& B&=831072580800,\\ C&=654839361792000000,& TB-C&=-23607324843748800. \end{aligned}$$ This violates the cubic Hurwitz condition. In fact there are two roots in the open right half-plane: the Routh column $1,T,(TB-C)/T,C$ has two sign changes. Thus $M/8$ has two eigenvalues with negative real part.

As in (Gautschi and Hairer 2019, sec. 8), strict instability persists when the weight is made positive everywhere. Replace each atom by a nonnegative smooth bump of equal mass supported in its $\varepsilon$-neighborhood, and add the constant $\varepsilon>0$. The moments through degree five converge. The limiting Hankel matrix for the monic cubic is positive definite because a nonzero polynomial of degree at most two cannot vanish at all four atoms. The cubic coefficients therefore converge, and its three simple real zeros converge to $0,10,20$. No limiting zero is an atom. The fundamental polynomials converge uniformly on the fixed interval, and for each row the moving endpoint eventually lies outside all four bump supports and cuts off exactly the designated bumps. The integration matrices converge to $M/8$. The strict coefficient signs and $TB<C$ persist for all sufficiently small $\varepsilon$. Reflection before integration, followed by reversing the node order, gives the same conclusion for backward integration.

# Related Work

The 2019 example and continuity method already refute stability in the weighted polynomial setting. The new calculation determines the exact minimum dimension.

# AI Usage

An OpenAI research agent found the atomic example and the size-two determinant argument, and derived the positive-weight approximation.

# AI Reviewers

A separate OpenAI research agent independently recomputed the orthogonality sums, all nine matrix entries, the cubic coefficients and Hurwitz gap in exact integer arithmetic, and checked the smoothing, reflection and historical scope.





Gautschi, Walter, and Ernst Hairer. 2019. “On Conjectures of Stenger in the Theory of Orthogonal Polynomials.” *Journal of Inequalities and Applications* 2019: 159. <https://doi.org/10.1186/s13660-019-2107-6>.





Stenger, Frank, Gerd Baumann, and Vasilios G. Koures. 2015. “Computational Methods for Chemistry and Physics, and Schrödinger in $3+1$.” In *Concepts of Mathematical Physics in Chemistry*, 71:265–98. Advances in Quantum Chemistry. Academic Press. <https://doi.org/10.1016/bs.aiq.2015.02.005>.




