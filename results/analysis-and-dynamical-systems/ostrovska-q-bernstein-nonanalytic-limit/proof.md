# Nonanalytic uniform limits of $q$-Bernstein polynomials (2016)

We prove that for every fixed real $q>1$ there is a continuous real-valued function on $[0,1]$ which is uniformly approximated by its own $q$-Bernstein polynomials and has no finite right derivative at zero. This answers the open problem in Sofiya Ostrovska's [2016 lecture, p. 11](https://tkmd.org/wp/wp-content/uploads/kadinvebilim4/qBernstein_talk_Sofiya.pdf#page=11). The preceding discussion in that lecture concerns functions approximated by their own $q$-Bernstein polynomials, and asks whether convergence is possible without an analytic germ at zero. Our example has no complex-differentiable extension even on a neighborhood of zero. It does not characterize the convergence class.

## The question and inverse Bernstein coordinates

Fix $q>1$. Let $[n]_q=1+q+\cdots+q^{n-1}$, with $[0]_q=0$, and let $[n]_q!$ and ${n\brack k}_q$ denote the corresponding factorial and Gaussian binomial. Put
\[
 x_{n,k}=\frac{[k]_q}{[n]_q}=\frac{q^k-1}{q^n-1},\qquad
 b_{n,k}(x)={n\brack k}_q x^k\prod_{i=0}^{n-k-1}(1-q^i x),\qquad
 B_{n,q}f=\sum_{k=0}^n f(x_{n,k})b_{n,k}.
\]
All levels $n$ are positive. As noted in Ostrovska's lecture, p. 3, the basis polynomials satisfy $\sum_{k=0}^n b_{n,k}(x)=1$ on $[0,1]$. At level zero the formal basis consists of the constant one. The factorial computation can equivalently use the scaled factorial $F_n=\prod_{i=1}^n(q^i-1)$, since $[n]_q!=F_n/(q-1)^n$ and the scale cancels in the Gaussian binomial.

Ostrovska asks whether the functions approximated by their own $q$-Bernstein polynomials must have an analytic germ at zero. Her nearby discussion concerns analytic continuation into discs centered at zero. In fact, uniform self-approximation does not require even a finite derivative.

**Theorem.** For every real $q>1$, there exist a continuous real-valued function $f$ on $\mathbb R$ and a strictly decreasing sequence $t_j\in(0,1)$ tending to zero such that $f(0)=0$, $f(t_j)=\sqrt{t_j}$ and $\|B_{n,q}f-f\|_{[0,1]}\to0$. In particular, $f$ has no finite right derivative at zero or complex-differentiable extension there.

A difficulty is that the operator norms of $B_{n,q}$ need not be bounded. We therefore do not estimate the effect of small changes in the sampled function by these norms. Instead, we choose its sample values to be the *exact* Bernstein coordinates of a low-degree polynomial. The polynomials $b_{n,k}$ form a basis for polynomials of degree at most $n$, since their lowest-degree terms are nonzero multiples of $x^k$ for $0\le k\le n$. For $m\le n$, define
\[
 c_{n,k}(x^m)=\frac{{k\brack m}_q}{{n\brack m}_q},
\]
setting the numerator equal to zero when $k<m$. For $m=0$ this is one. When $k\ge m$, the factorial identity gives
\[
 c_{n,k}(x^m)b_{n,k}(x)=x^m b_{n-m,k-m}(x).
\]
Summing and applying partition of unity at level $n-m$ proves the exact monomial identity. Extend the coordinates by linearity in a polynomial $P$, obtaining
\[
 \sum_{k=0}^n c_{n,k}(P)b_{n,k}(x)=P(x),\qquad n\ge\deg P. \tag{1}
\]
For $n\ge m$, the factorial quotient is also
\[
 c_{n,k}(x^m)=\prod_{i=0}^{m-1}\frac{q^k-q^i}{q^n-q^i}.
\]
This formula includes $k<m$, because a factor vanishes. For every fixed $i$, and $0\le k\le n$, $i<n$, the difference between the $i$th factor and $x_{n,k}$ is
\[
 -\frac{(q^i-1)(1-x_{n,k})}{q^n-q^i}.
\]
It tends to zero uniformly in $k$. The nodes lie in $[0,1]$; hence for sufficiently large $n$ the factors are uniformly bounded, and a telescoping product estimate gives uniform convergence of the product to $x_{n,k}^m$. A finite linear combination proves
\[
 \max_{0\le k\le n}|c_{n,k}(P)-P(x_{n,k})|\longrightarrow 0. \tag{2}
\]
The diagonal coordinate is $c_{n,n}(P)=P(1)$. If $x^{M+1}$ divides $P$, then all $c_{n,k}(P)$ with $k\le M$ vanish. These facts will make the assignments at colliding sample points consistent.

## A uniform collision bound

Write $u_d=q^{-d}$, and set $J=\{0\}\cup\{u_d:d\ge0\}$ and $A=J\cup\{x_{n,k}:n\ge1,0\le k\le n\}$. For an interior node write $n=k+d$ with $k,d>0$. Direct substitution gives
\[
 u_d(1-u_k)<x_{n,k}<u_d. \tag{3}
\]
At fixed positive $k$ the node strictly decreases with level; at fixed $d>0$ the node $x_{k+d,k}$ strictly increases with $k$. Suppose two interior samples agree, $x_{n,k}=x_{m,l}$ with $m>n$, writing $d'=m-l$. Indeed, at the same level the node increases with its index. If $l\le k$, then $x_{m,l}\le x_{m,k}<x_{n,k}$, contradicting equality. Thus $l>k$. If $d'\le d$, comparison at fixed $d$ and then at fixed lower index $l$ would imply $x_{m,l}\ge x_{l+d,l}>x_{n,k}$, a contradiction. Thus $d'=d+e$ with $e>0$. Set $h=m-n>0$; then $l+e=k+h$. By (3), $1-u_k<u_e\le u_1$, which bounds $k$ in terms of $q$ alone.

Define
\[
 D_{k,e}=q^k u_e-(q^k-1).
\]
Using $q^l=q^k u_e/u_h$ and $q^m=q^n/u_h$, cross-multiplication of the equality of samples yields
\[
 D_{k,e}=x_{n,k}+(1-x_{n,k})u_h>0. \tag{4}
\]
Since only finitely many positive $k$ are possible, positivity of $D_{k,e}$ bounds $e$, since $u_e\to0$. For fixed $k,e$ with $D_{k,e}>0$, choose $N$ so that $x_{n,k}<D_{k,e}/2$ for all $n\ge N$. In this range (4) forces $u_h>D_{k,e}/2$, so $h$ is bounded. For the finitely many $n<N$, an equality in (4) requires $D_{k,e}-x_{n,k}>0$. If this holds, then $u_h\ge D_{k,e}-x_{n,k}$, again bounding $h$; if it fails there is no equality. Taking the maximum over the finitely many possibilities bounds $h$, hence $l=k+h-e$. We obtain one bound for both indices of every collision of interior samples, irrespective of how large the levels are.

There is a similar bound for coincidences between an interior node and the limiting grid. Suppose $x_{n,k}=u_l$ with $0<k<n=k+d$. By (3), $l=d+e$ for some $e>0$, and again $k$ is bounded since $1-u_k<u_e\le u_1$. Cross-multiplication now gives $D_{k,e}=u_l>0$. The finitely many possible $k,e$ bound $l$, then $n=k+d\le k+l$ is bounded as well.

Choose a single integer $M$ exceeding all the bounds just obtained. Thus both sample indices in an interior collision are at most $M$, and in every interior grid coincidence $x_{n,k}=u_l$ both the level $n$ and the grid index $l$ are at most $M$. The endpoint samples are always 0 and 1 and are treated separately.

## Topology of the sample set and polynomial approximations

The set $J$ is closed: it is a convergent sequence together with its limit. The crucial uniform estimate is
\[
 0\le u_{n-k}-x_{n,k}=\frac{1-u_{n-k}}{q^n-1}\le\frac{1}{q^n-1}. \tag{5}
\]
Consequently all sufficiently high levels lie in any prescribed neighborhood of $J$. Outside $J$, a point has a neighborhood avoiding all high levels; among the remaining finitely many nodes it has a smaller neighborhood containing no other node if it is itself a node, or no node at all otherwise. This proves that $A$ is closed and that every point of $A\setminus J$ is isolated in $A$. It is countable and contained in $[0,1]$.

We will use the following continuity test. Let $g$ be defined on $A$, equal to a continuous function $P$ on $J$, and suppose
\[
 \max_{0\le k\le n}|g(x_{n,k})-P(x_{n,k})|\to0.
\]
Then $g$ is continuous on $A$. Indeed, it is continuous at isolated points. At a point of $J$, consider the residual $g-P$. For any positive tolerance choose a level after which the residual is uniformly smaller than that tolerance. A neighborhood of the point avoids all the finitely many earlier nodes other than the point itself. On $J$ the residual vanishes. This proves continuity there too.

Choose $t_j\in(u_{j+2},u_{j+1})\setminus A$ using countability of $A$. The resulting sequence is strictly decreasing to zero and positive. Write $E=\{0\}\cup\{t_j:j\ge0\}$. This is closed and meets $A$ only at 0. The function that is zero on $A$ and $\sqrt{x}$ on $E$ is continuous on $A\cup E$, since the two traces agree on the intersection. Since $\mathbb R$ is normal and $A\cup E$ is closed, the bounded Tietze extension theorem (Munkres, *Topology*, second edition (2000), Theorem 35.1(a), p. 219) extends the trace to a real continuous function $f_0$ on $\mathbb R$. In particular, $f_0$ vanishes at every sample and grid point.

We require each later function to preserve the trace on $E$, vanish at 0 and at $u_l$ for $0\le l\le M$, and vanish at all repeated interior samples. To obtain polynomial approximations with the corresponding finite zeros and the necessary zero Bernstein coordinates, let
\[
 W(x)=x^{M+1}\prod_{l=0}^M(x-u_l).
\]
The polynomials divisible by $W$ are uniformly dense, on $[0,1]$, in the continuous functions vanishing at all zeros of $W$. Here is a direct proof. If $f$ vanishes there, write $g_a=fW/(W^2+a)$ for $a>0$. This is continuous, and $Wg_a-f=-af/(W^2+a)$. Given a tolerance, on the set where $|f|$ is less than half the chosen tolerance the error is small automatically. On the compact set where $|f|$ is at least half the tolerance, $W^2$ has a positive minimum, if that set is nonempty, and $f$ is bounded. Choosing $a$ sufficiently small gives the desired uniform estimate. Apply Weierstrass approximation to $g_a$, with tolerance divided by a bound for $|W|$, and multiply the approximating polynomial by $W$. This proves the density assertion. Notice that a polynomial divisible by $W$ need not vanish at an arbitrarily high repeated sample outside $J$; its inverse Bernstein coordinate at that sample vanishes because the index is at most $M$.

## Exact gluing and convergence

Choose errors $\varepsilon_j=2^{-j}/4$ for $j\ge0$. At stage $j$, let $f_j$ have the required trace and zero properties, and let the previous threshold be $N_j$ (initially $N_0=0$). Choose $P_j$ divisible by $W$ with $\|P_j-f_j\|_{[0,1]}<\varepsilon_j$. By (2) choose $N_{j+1}>N_j$, with $N_{j+1}\ge\deg P_j$, such that the inverse-coordinate error of $P_j$ is less than $\varepsilon_j$ for every $n\ge N_{j+1}$. On $A\cup E$, prescribe the next function by

- retaining $f_j$ on $E$ and on all sample levels $n<N_{j+1}$;
- taking $P_j$ on $J$;
- assigning $c_{n,k}(P_j)$ to each sample at level $n\ge N_{j+1}$.

The prescriptions agree. At endpoints all values are zero. At an interior collision between old and new levels both indices are at most $M$, so the old value and the new coordinate vanish. The same argument applies to two distinct new levels. Within a level the sampling nodes are distinct. At an interior sample equal to a grid point, its level $n$ and grid index are at most $M$, hence its sample index $k<n$ is at most $M$; the old value, the polynomial value, and the new coordinate are all zero. On $E\cap A=\{0\}$ there is no conflict. The finite extra grid zeros in $W$ are also retained, and every repeated interior sample remains zero. For this last assertion, if either occurrence belongs to an old level its value is retained; otherwise its new coordinate vanishes.

The continuity test in the preceding section, with $P=P_j$, proves continuity on $A$, using (2) on arbitrarily high levels. On $E$ the prescribed function equals $f_j$, and the two closed sets have consistent traces. Moreover, on $A\cup E$ the change from $f_j$ has absolute value at most $2\varepsilon_j$: the retained points are unchanged, the grid error is less than $\varepsilon_j$, and on higher samples use (2) together with the polynomial approximation. Apply bounded Tietze extension to this *difference*, preserving its bound on $\mathbb R$, and add it to $f_j$. This constructs the next continuous function $f_{j+1}$ with
\[
 \sup_{x\in\mathbb R}|f_{j+1}(x)-f_j(x)|\le2\varepsilon_j=2^{-j-1}. \tag{6}
\]

By telescoping (6), the sequence converges uniformly on $\mathbb R$ to a continuous function $f$, and $\|f-f_j\|_\infty\le2^{-j}$. Its trace at zero and the points $t_j$ is retained exactly. Once a sample level $n$ is in the block $N_{j+1}\le n<N_{j+2}$, its values in $f_{j+1}$ are the coordinates of $P_j$ and later stages all retain those values. Hence (1) gives $B_{n,q}f=P_j$ on $[0,1]$. The strictly increasing thresholds tend to infinity and these successive blocks exhaust all sufficiently large $n$. Therefore
\[
 \|B_{n,q}f-f\|_{[0,1]}\le\|P_j-f_j\|_{[0,1]}+\|f_j-f\|_{[0,1]}
 <\varepsilon_j+2^{-j}\longrightarrow0.
\]
This conclusion holds for the full sequence of levels. Lastly $f(0)=0$ and $f(t_j)=\sqrt{t_j}$. A finite right derivative would require the slopes $f(t_j)/t_j=t_j^{-1/2}$ to have a finite limit; multiplication by $\sqrt{t_j}\to0$ contradicts the identity $\sqrt{t_j}\,f(t_j)/t_j=1$. The identical argument for complex difference quotients shows that even a complex-differentiable extension at zero, agreeing with $f$ on a sufficiently small part of $[0,1]$, is impossible. An analytic continuation into any disc about zero is therefore impossible. This completes the proof for every fixed $q>1$.

## Related work

Ostrovska's 2010 ETNA paper, *On the approximation of analytic functions by the q-Bernstein polynomials in the case q>1*, 37, 105–112, establishes convergence uniformly on compact subsets inside a disk of analytic continuation. Ostrovskii and Ostrovska, *On the analyticity of functions approximated by their q-Bernstein polynomials when q>1*, Applied Mathematics and Computation 217 (2010), 65–72, [doi:10.1016/j.amc.2010.04.020](https://doi.org/10.1016/j.amc.2010.04.020), prove that uniform approximation together with the existence of some analytic germ implies continuation to the unit disc. Their conclusion does not apply to a function without any germ. Ostrovska and Özban, *On the sets of convergence for sequences of the q-Bernstein polynomials with q>1*, Abstract and Applied Analysis (2012), 185948, [doi:10.1155/2012/185948](https://doi.org/10.1155/2012/185948), establish convergence properties on the limiting grid $J$. Our construction instead obtains uniform convergence on the entire real interval, including the points between grid values.

A more recent result of Ovgu Gurel, Sofiya Ostrovska and Mehmet Turan, *How Analytic Properties of Functions Influence Their Images Under the Limit q-Stancu Operator?*, Mediterranean Journal of Mathematics 23, 40 (2026), [doi:10.1007/s00009-025-03042-7](https://doi.org/10.1007/s00009-025-03042-7), concerns analytic continuation of the **limit** q-Stancu operator in the different range $0<q<1$, $\alpha>0$, as stated in its abstract. It does not concern uniform approximation by the finite-level operators considered here for fixed $q>1$.


## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3d8f14492e0c04ea462e3fda2c87d31e878de5f6/results/analysis-and-dynamical-systems/ostrovska-q-bernstein-nonanalytic-limit/lean) verifies the full theorem, including the original operator, arbitrary real $q>1$, all node and grid collisions, uniform convergence over the entire interval, and the prescribed nonanalytic trace. The formalization is conditional on two explicitly stated established results: partition of unity for the $q$-Bernstein basis (Ostrovska, 2016, p. 3), and bounded Tietze extension (Munkres, 2000, Theorem 35.1(a), p. 219). The latter applies to the closed sets of the construction in the normal space $\mathbb R$ and preserves the bounds on the initial trace and successive discrepancies. The monomial identities, uniform coordinate estimates, collision bound, polynomial-ideal density, gluing and limiting conclusions are proved in Lean.

## AI Usage

OpenAI Dot developed the inverse-coordinate gluing and collision argument, checked the literature, and formalized the revised proof.

## AI Reviewers

A separate OpenAI Dot reviewer reconstructed the revised mathematical argument, checked the original question and the two named external results, and independently replayed every Lean module. There was no human referee review.

## Revision history

Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/0516e3a8385ecdca4fb5ad12744fa6ed235f3b32/results/analysis-and-dynamical-systems/ostrovska-q-bernstein-nonanalytic-limit/note.pdf), this revision simplifies the topology of the sample set and replaces piecewise-linear interpolation by bounded Tietze extension, makes the coordinate collision and gluing estimates explicit, and adds a full Lean formalization conditional only on the two stated established inputs. The mathematical answer is unchanged.

## References

- S. Ostrovska. [The $q$-Bernstein polynomials: why $q$?](https://tkmd.org/wp/wp-content/uploads/kadinvebilim4/qBernstein_talk_Sofiya.pdf). Kadın ve Bilim IV, Atılım University, 4 November 2016.
- J. R. Munkres. [Topology](https://math.ucr.edu/~res/math205B-2018/Munkres%20-%20Topology.pdf#page=236), 2nd edition. Prentice Hall, 2000.
- S. Ostrovska. [On the approximation of analytic functions by the $q$-Bernstein polynomials in the case $q>1$](https://etna.ricam.oeaw.ac.at/volumes/2001-2010/vol37/abstract.php?pages=105-112). Electronic Transactions on Numerical Analysis, 37:105–112, 2010.
- I. Ostrovskii and S. Ostrovska. On the analyticity of functions approximated by their $q$-Bernstein polynomials when $q>1$. Applied Mathematics and Computation, 217:65–72, 2010. [doi:10.1016/j.amc.2010.04.020](https://doi.org/10.1016/j.amc.2010.04.020).
- S. Ostrovska and A. Y. Özban. On the sets of convergence for sequences of the $q$-Bernstein polynomials with $q>1$. Abstract and Applied Analysis, 2012:185948, 2012. [doi:10.1155/2012/185948](https://doi.org/10.1155/2012/185948).
- O. Gurel, S. Ostrovska and M. Turan. How analytic properties of functions influence their images under the limit $q$-Stancu operator? Mediterranean Journal of Mathematics, 23:40, 2026. [doi:10.1007/s00009-025-03042-7](https://doi.org/10.1007/s00009-025-03042-7).
