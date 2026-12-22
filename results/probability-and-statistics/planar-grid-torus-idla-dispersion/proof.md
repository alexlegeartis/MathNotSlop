# Original question

In the model of (Rivera et al. 2019, 2018), $n$ particles perform simple random walks from a common origin, each settling on its first available unoccupied vertex. Walkers are released one at a time in the sequential model and move simultaneously in the parallel model. The dispersion time is the maximum number of steps performed by one particle. The parameters $t_{\mathrm{seq}}$ and $t_{\mathrm{par}}$ are its expected values maximized over origins. The authors left a logarithmic gap for the two-dimensional square grid and torus.

> “Determine the dispersion time for the 2d-grid/torus.” *[Rivera, Sauerwald, Stauffer, and Sylvester, Open Problem 1 (2018 preprint)](https://arxiv.org/pdf/1808.09219v1#page=27); [SPAA 2019, Section 6.1](https://livrepository.liverpool.ac.uk/3169003/1/Dispersion.pdf#page=10).*



**Theorem 1**. *On the $L\times L$ square grid and square torus with $n=L^2$, both $t_{\mathrm{seq}}$ and $t_{\mathrm{par}}$ are $\Theta(n\log^2 n)$. From a corner of the grid and any vertex of the torus, the same order holds with probability tending to one. The upper bound holds uniformly over starts.*



# The Green function

Take the origin $s=(0,0)$, a corner on the grid. Use the symmetric transition matrix $P$ that attempts each lattice direction with probability $1/4$ and stays put if the attempt exits the grid. The ordinary grid walk is its jump chain. On the torus there is no holding. The unit-attempt-rate continuous-time chain with generator $P-I$ is a product of two independent one-dimensional walks with directional rates $1/4$. Write $I_*$ for the far endpoint on the path, or the farthest one or two points on the cycle, and $d(x)$ for one-dimensional graph distance to $I_*$. For the mean-zero Green matrix $$G(x,y)=\int_0^\infty
        [e^{v(P-I)}(x,y)-1/n]\,dv,\qquad x_*\in I_*^2,$$ we will use $$\|G\|_\infty\le C\log n,\qquad
 G(s,x)-G(s,x_*)\ge \frac{c}{L^2}
                   \bigl(d(x_1)^2+d(x_2)^2\bigr).
 \label{eq:green}$$

The one-dimensional eigenvalues of minus the generator are $(1-\cos\theta_j)/2$, with $\theta_j=\pi j/L$ for path cosines $\cos(\theta_j(x+1/2))$, or $\theta_j=2\pi j/L$ for cycle characters. Pair the cycle characters for $1\le j\le\lfloor L/2\rfloor$, except a possible single last term. The eigen-expansions bound each one-dimensional kernel by $C(1+v)^{-1/2}$ for $v\le L^2$ and bound its difference from $1/L$ by $(C/L)e^{-cv/L^2}$ for $v\ge L^2$. Products and integration give the first bound of <a href="#eq:green" data-reference-type="eqref" data-reference="eq:green">[eq:green]</a>.

The one-dimensional kernel from 0 is decreasing toward the far set at every time. Its consecutive differences on the path or half-cycle start nonnegative and solve a linear system with nonnegative off-diagonal entries. In the interior, the equation is $4D_j'=D_{j-1}-2D_j+D_{j+1}$. At path endpoints omit the missing neighbor; at the near cycle endpoint the diagonal coefficient is $-3$, and at the far cycle endpoint it is $-3$ for even length and $-2$ for odd length, by reflection. The far pair for odd length has equal values.

For $v\in[C_0L^2,(C_0+1)L^2]$ we get a quantitative gap from the first cosine. Let $u$ be the angular distance to the continuous antipode or reflecting far endpoint, and $u_0$ the closest such distance among the vertices. Thus on the path $u=\pi(L-x-1/2)/L$, $u_0=\pi/(2L)$; on a cycle $u=2\pi|x-L/2|/L$, $u_0=0$ or $\pi/L$. Since $u-u_0\ge c d(x)/L$, $\cos u_0-\cos u\ge c(u^2-u_0^2)$. The absolute difference for mode $j$ is at most $j^2(u^2-u_0^2)/2$, by integrating the sine. The relative decay of that mode is $e^{-(\lambda_j-\lambda_1)v}$, where $\lambda_j-\lambda_1\ge c(j^2-1)/L^2$, by the cosine difference formula. The first coefficient in the kernel from 0 is bounded below by $c/L$ before the exponential factor, and all other coefficients are bounded by $2/L$. Taking the absolute constant $C_0$ large ensures the higher terms use at most half the first difference. The first exponential is bounded below on this time interval. Thus the one-dimensional gap at these times is at least $(c/L)d(x)^2/L^2$. All the one-dimensional kernels are at least $1/(2L)$ on that interval by the eigen-expansion. Multiply the kernels, integrate on this interval of length $L^2$, and use nonnegative gaps at all other times to obtain the second bound of <a href="#eq:green" data-reference-type="eqref" data-reference="eq:green">[eq:green]</a>.

# Late vacancies

Release $N=n-\lfloor n^{1/4}\rfloor$ sequential walkers using $P$. Let $V_0$ be the remaining holes, $u(y)$ the number of attempted departures from $y$, and $\bar u=n^{-1}\sum_y u(y)$. We claim that with high probability $$u(x)-\bar u
 =NG(s,x)+\sum_{z\in V_0}G(x,z)+M_x,\qquad
 \max_x|M_x|\le C\sqrt n(\log n)^2 .
 \label{eq:odometer}$$

For each successive walker, choose a currently empty vertex $z$ before the walk is revealed. The walker settles no later than its first hit of $z$. For any $y\ne z$, its departures from $y$ before that hit are geometrically bounded with success probability $\mathbb P_y(T_z<T_y^+)=1/R_{\mathrm{eff}}(y,z)$: use edge conductances $P(y,w)$, with total state weight one including holds (Doyle and Snell 1984, sec. 1.3.4). The resistance equals $G(y,y)+G(z,z)-2G(y,z)$ by the unit-current equation. The success probability is therefore at least $c/\log n$. At $y=z$ there is no departure. Iterate the conditional geometric exponential-moment bound at a parameter of order $1/\log n$ over the walkers. It gives $u(y)\le Cn\log n$ except with probability $e^{-cn}$; a union bound works over $y$.

For each $x$ let $g(y)=G(x,y)$ and sum the martingale differences $g(w)-Pg(y)$ over all executed transitions $y\to w$, up to completion of walker $N$. The telescoping sum of $g(w)-g(y)$ is the sum of $g$ at settled vertices minus $Ng(s)$. Since $(I-P)g=\mathbf1_x-1/n$ and $\sum_y g(y)=0$, this yields the identity in <a href="#eq:odometer" data-reference-type="eqref" data-reference="eq:odometer">[eq:odometer]</a>. Each martingale jump is $O(\log n)$. Its stopped predictable variance is at most $$\bigl(\max_y u(y)\bigr)
   \sum_{y,w}P(y,w)(g(w)-g(y))^2
       =2G(x,x)\max_y u(y).$$ On the established departure bound this is $O(n\log^2 n)$. Freedman’s stopped inequality (Freedman 1975, Theorem 1.6) and a union bound over $x$ give the error in <a href="#eq:odometer" data-reference-type="eqref" data-reference="eq:odometer">[eq:odometer]</a>: the probability of exceeding that error jointly with the variance bound is $e^{-c(\log n)^2}$ for each $x$.

For a hole $x$, $u(x)=0\le u(x_*)$. Subtracting the identities bounds $N[G(s,x)-G(s,x_*)]$ by $O(|V_0|\log n+\sqrt n(\log n)^2)$. Hence <a href="#eq:green" data-reference-type="eqref" data-reference="eq:green">[eq:green]</a> puts every hole within $O(n^{1/4}\log n)$ of the far set. In particular with high probability all holes are in the deterministic box $$B=\{x:\max(d(x_1),d(x_2))\le r\},
 \qquad r=\lceil n^{1/3}\rceil .$$

# Some last walker takes $n\log^2 n$ steps

Let $Q_v$ be the continuous-time semigroup killed on entry into $B$, with the uniform stationary inner product. Write $d_\infty(x)=\max_i d(x_i)$, $R=\lfloor L/4\rfloor$. Take the trial function $f$ zero when $d_\infty\le r$, one when $d_\infty\ge R$, and equal to $\log(d_\infty/r)/\log(R/r)$ in between. Its squared norm is bounded below by an absolute positive constant. The shell between distances $j$ and $j+1$ has $O(j+1)$ edges, including when the far cycle set has two vertices. Neighboring differences of $f$ on this shell are $O((j\log(R/r))^{-1})$ for $r\le j<R$. Thus the Dirichlet energy of $f$, extended by zero on $B$, is $O(1/(n\log n))$. Positivity and spectral Jensen for the killed generator give $$\mathbb P_{\mathrm{unif}}(T_B>v)\ \ge\ \langle f,Q_v f\rangle
 \ \ge\ \|f\|_2^2
       \exp\bigl(-v\mathcal E(f,f)/\|f\|_2^2\bigr).$$ The source $s$ has maximal coordinate distances to $I_*$. For the product walk each distance is a continuous-time nearest-neighbor birth–death chain, by reflection (also with the two-point zero state on an odd cycle). Independent copies in each coordinate preserve their initial order up to first meeting because jumps are nearest-neighbor and not simultaneous; after meeting couple them identically. Thus the walk from $s$ avoids the lower rectangle $B$ at least as long as a walk from any other start.

Choose $v=c_0 n\log^2 n$ with $c_0>0$ sufficiently small. The previous display gives survival from $s$ of at least $n^{-1/8}$ for large $n$. The number of attempts through time $v$ is Poisson with mean $v$, and fewer than $v/2$ has exponentially small probability. Therefore an independent discrete $P$ walk from $s$ avoids $B$ for $\lfloor v/2\rfloor$ attempts with probability at least $\tfrac12 n^{-1/8}$.

Conditional on the revealed first $N$ trajectories and their localization event, the remaining $\lfloor n^{1/4}\rfloor$ walkers have independent paths from $s$. Each must enter $B$ before settling, since holes can only disappear. The probability all these paths hit $B$ by the threshold is at most $(1-\tfrac12 n^{-1/8})^{\lfloor n^{1/4}\rfloor}=o(1)$. This gives the sequential lower bound for attempts.

On the grid, condition on the jump paths of all walkers. They determine the occupied sets and settlement jump counts, because holds do not alter settlement. Attempts before each jump are then independent geometric variables of success probability $\deg(y)/4\ge1/2$ at the current vertex $y$. The conditional probability that any walker with $\le h$ jumps uses $\ge4h$ attempts is at most $ne^{-ch}$ by Chernoff. At $h=\lfloor v/10\rfloor$ this transfers the lower bound to ordinary simple random walk. The torus has no holds. The existing same-origin stochastic domination of sequential dispersion by parallel dispersion (Rivera et al. 2018, Theorem 4.1) transfers the lower bound, both in probability and in expectation.

# Upper bound and related work

The $O(n\log^2 n)$ upper bound was established by (Rivera et al. 2019, 2018). Indeed, $P$ has maximum mean hitting time $O(n\log n)$ by the formula $\mathbb E_x T_y=n[G(y,y)-G(x,y)]$; erasing holds cannot increase it. Markov’s inequality and restarting give exponential tails on this scale for a prescribed hit. Union bounding over all $n$ trajectories and $n$ targets, and integrating the tail, bounds their maximum cover time. Each particle must have settled by its own cover time. Infinite-lattice shape estimates (Jerison, Levine, and Sheffield 2012) give the prior finite-grid lower bound before the cluster interacts with the boundary. The argument here instead studies the finite graph close to full occupation, independent of any fine shape theorem.

# AI Usage

OpenAI Dot derived the stopped Green-function representation, the simultaneous localization of late vacancies, and the survival lower bound from a logarithmic test function. It compared these with the original upper bound and scheduling comparison.

# AI Reviewers

An independent OpenAI research agent checked the original scope, the Green-function gap including both torus parities, the stopped variance estimate, the killed Dirichlet trial, and the conditional last-walk and hold-removal arguments.





Doyle, Peter G., and J. Laurie Snell. 1984. *Random Walks and Electric Networks*. Mathematical Association of America. <https://arxiv.org/abs/math/0001057>.





Freedman, David A. 1975. “On Tail Probabilities for Martingales.” *Annals of Probability* 3 (1): 100–118. <https://doi.org/10.1214/aop/1176996452>.





Jerison, David, Lionel Levine, and Scott Sheffield. 2012. “Logarithmic Fluctuations for Internal DLA.” *Journal of the American Mathematical Society* 25 (1): 271–301. <https://doi.org/10.1090/S0894-0347-2011-00716-9>.





Rivera, Nicolás, Thomas Sauerwald, Alexandre Stauffer, and John Sylvester. 2019. “The Dispersion Time of Random Walks on Finite Graphs.” In *Proceedings of the 31st ACM Symposium on Parallelism in Algorithms and Architectures*, 103–13. ACM. <https://doi.org/10.1145/3323165.3323204>.





Rivera, Nicolás, Alexandre Stauffer, Thomas Sauerwald, and John Sylvester. 2018. “The Dispersion Time of Random Walks on Finite Graphs.” <https://arxiv.org/abs/1808.09219>.




