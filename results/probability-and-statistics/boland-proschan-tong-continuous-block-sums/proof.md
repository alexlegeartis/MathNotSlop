# Continuous block sums can destroy Schur-concavity (1987)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 29 December 2026; revised 1 January 2027.

## Abstract

We refute Boland, Proschan and Tong's 1987 conjecture on preservation of Schur-concavity by equal block sums. Their discrete counterexample left open the continuous case. A compactly supported Schur-concave Lebesgue density in four dimensions has a pair-sum density with a strict reversal of the majorization order that no almost-everywhere modification removes. The reversal persists for all sufficiently small Gaussian smoothing scales, yielding strictly positive real-analytic counterexamples.

For real vectors of the same dimension, write $x\succeq y$ when their coordinate sums are equal and, for every $j$, the sum of the $j$ largest coordinates of $x$ is at least the corresponding sum for $y$. A function $f$ is Schur-concave when $x\succeq y$ implies $f(x)\le f(y)$.

> If a random vector $X$ in $\mathbb R^{mk}$ has a Schur-concave joint Lebesgue density, must the equal block sums
>
> $$
> Z_j=\sum_{i=(j-1)m+1}^{jm}X_i,\qquad j=1,\ldots,k,
> $$
>
> have a Schur-concave joint density for arbitrary positive integers $m,k$?
>
> Boland, Proschan and Tong, Conjecture 1 (paraphrased), [pp. 7–8 (1987)](https://dtic.minsky.ai/index/ADA188207/pdf#page=12) [1]; [p. 89 (1990)](https://scispace.com/pdf/some-majorization-inequalities-for-functions-of-exchangeable-2qj1trq92r.pdf#page=5) [2].

The authors refuted the discrete assertion by giving equal mass to the fourteen distinct permutations of $(3,1,1,1)$, $(2,2,2,0)$ and $(2,2,1,1)$, precisely the integer vectors of sum six with minimum at least one or maximum at most two. We thicken the mean and replace counting fibers by measuring their areas. The 1990 chapter explicitly leaves the continuous case open without a nonnegativity restriction on the variables. A related problem is Tong's Open Problem 21 [9, pp. 64--65].

**Theorem 1**. *There is a compactly supported Schur-concave probability density on $\mathbb R^4$ such that the law of $(X_1+X_2,X_3+X_4)$ admits no Schur-concave Lebesgue density. The coordinates $X_i$ may all be strictly positive.*

*Proof.* The discrete counterexample of Boland, Proschan and Tong motivates a union of two reflected simplex sections: each is closed under decreasing majorization, but the overlap of their fibers shrinks as the pair sums become more unequal. For $x\in\mathbb R^4$, set $c(x)=\tfrac14\sum_i x_i$ and $d_i(x)=x_i-c(x)$. Set

$$
D=\{x: |c(x)|\le1,\quad (\min_i d_i(x)\ge-1
\ \text{or}\ \max_i d_i(x)\le1)\}.
$$

The mean condition is imposed in both alternatives. The set is closed and contains an open neighborhood of zero. Since $\sum_i d_i(x)=0$, either alternative bounds every $d_i$ between $-3$ and $3$. Thus $D\subset[-4,4]^4$ is compact.

The indicator of $D$ is Schur-concave. Indeed, the sum of the $j$ largest coordinates is the largest sum over a $j$-element coordinate subset. Hence if $x\succeq x'$, the means agree, the maximum coordinate cannot increase (take $j=1$), and the minimum cannot decrease (take $j=3$ and use equality of total sums). Each alternative defining $D$ is therefore preserved when moving from $x$ to $x'$. In particular $x\in D$ implies $x'\in D$.

Set $y_1=x_1+x_2$, $y_2=x_3+x_4$. To measure the fibers over the pair sums, write

$$
c=\frac{y_1+y_2}{4},\quad a=\frac{y_1-y_2}{4},\quad
x=(y_1/2+u,y_1/2-u,y_2/2+v,y_2/2-v).
$$

The determinant of the change of variables from $x$ to $(y_1,y_2,u,v)$ has absolute value one. The two alternatives in $D$ become the rectangles

$$
R_1=\{|u|\le1+a,\ |v|\le1-a\},\qquad
R_2=\{|u|\le1-a,\ |v|\le1+a\}.
$$

For $|c|\le1$ and $|a|\le1$, the fiber is exactly their union. If either bound fails the fiber is empty. Each rectangle has area $4(1-a^2)$; the intersection is the square of area $4(1-|a|)^2$. Thus their union has area

$$
A(a)=4(1+2|a|-3a^2),\qquad -1\le a\le1.
$$

The mean and imbalance parameterization $(c,a)\mapsto(2c+2a,2c-2a)$ has absolute determinant eight. Fubini's theorem gives the volume

$$
|D|=8\int_{-1}^1 dc\int_{-1}^1 A(a)\,da=128.
$$

The actual Lebesgue probability density $f=1_D/128$ is Schur-concave. By the determinant-one change of variables and Tonelli's theorem, the pushforward under the two pair sums has Lebesgue density

$$
g(y_1,y_2)=
\begin{cases}
(1+2|a|-3a^2)/32,& |c|\le1,\ |a|\le1,\\
0,&\text{otherwise.}
\end{cases}
$$

It integrates to one, as can also be checked from the same scalar integral. At

$$
p=(2/3,-2/3),\qquad q=(1/3,-1/3),
$$

we have $p\succeq q$ and the strict reversed inequality

$$
g(p)=1/24>5/128=g(q),\qquad g(p)-g(q)=1/384.
$$

It remains necessary to rule out changing the density on a null set. The doubly stochastic invertible map

$$
T(y_1,y_2)=((3y_1+y_2)/4,(y_1+3y_2)/4)
$$

satisfies $y\succeq Ty$ and $Tp=q$. The functions $g$ and $g\circ T$ are continuous at $p$: both $p,q$ satisfy the strict inequalities defining the support interior. Thus $g(y)>g(Ty)$ throughout a neighborhood of $p$. If a different density $h$ represents the same pushforward measure, it agrees almost everywhere with $g$. Since $T$ is nonsingular (its determinant is $1/2$), the two equalities $h(y)=g(y)$ and $h(Ty)=g(Ty)$ hold simultaneously almost everywhere. A nonempty open neighborhood has positive Lebesgue measure. Consequently the reversed inequality persists for $h$ at some point there, and no version is Schur-concave.

For nonnegative variables, translate $X$ by $5(1,1,1,1)$. The support is then contained in $[1,9]^4$. Translation by a constant vector preserves majorization, and the same translation of the pair-sum law, by $(10,10)$, preserves the strict reversal and the null-set argument. Thus the counterexample also works with strictly positive coordinates. ∎

## Gaussian smoothing

The compactly supported density is discontinuous at its boundary. Smoothing preserves Schur-concavity of the input under a classical convolution theorem, while continuity of its two decisive marginal values ensures that their reversed order survives.

**Theorem 2**. *The counterexample on $\mathbb R^4$ may be chosen strictly positive and real analytic. In fact, convolving the density of Theorem 1 before translation with an isotropic Gaussian of covariance $s^2 I$ gives such a counterexample for every sufficiently small $s>0$.*

*Proof.* Use the explicitly normalized Gaussian heat kernel on $\mathbb R^n$:

$$
K_{n,t}(z)=(4\pi t)^{-n/2}\exp(-|z|_2^2/(4t)),\qquad t>0.
$$

It is positive and has integral one by the one-dimensional Gaussian integral and Fubini. Its covariance is $2tI$. It is Schur-concave: the convex-sum inequality for the square function gives $|x|_2^2\ge |y|_2^2$ if $x\succeq y$ (cf. [6, Proposition C.1, p. 92]). One direct derivation, useful also for the exact majorization convention above, is as follows. For every $r$, choose the set of indices where $y_i>r$; the subset-sum formulation implies

$$
\sum_i(y_i-r)_+\le \sum_i(x_i-r)_+.
$$

Indeed, some equal-sized subset of the $x$ coordinates has at least as large a sum, and replacing its $x_i-r$ terms by nonnegative parts and adding all remaining terms can only increase the sum. Integrate this inequality from $L$ to $U$, with all coordinates of $x,y$ in $[L,U]$. The integral of $(z-r)_+$ is $(z-L)^2/2$. Equality of total sums cancels the linear terms, proving the square inequality.

Let $f_s=f*K_{4,s^2/2}$ with $s>0$. Marshall and Olkin's same-dimensional convolution theorem [5], restated as Theorem J.1 in [6, p. 146], ensures that $f_s$ is Schur-concave, since both factors are Schur-concave and their pointwise convolution integrals exist (one factor is integrable and the other bounded). It is a probability density, and it is strictly positive because the kernel is positive everywhere and $f$ has positive mass. It is analytic everywhere: treating convolution as the translated Gaussian expectation $\int f(x+z)K_{4,s^2/2}(z)\,dz$, the boundedness of $f$ implies it belongs to $L^2$ of this Gaussian probability. The heat kernel smoothing theorem [4, Theorem 9.2, p. 51] yields real analyticity in the entire real space. This conclusion also follows directly by integrating the holomorphic extension of the Gaussian against compactly supported $f$; on every compact complex set the integrand is uniformly bounded there.

The pair-sum density is

$$
g_s=g*K_{2,s^2}.
$$

Here is the exact covariance calculation. In the determinant-one fiber coordinates used above,

$$
|x|_2^2=|y|_2^2/2+2(u^2+v^2).
$$

Consequently $K_{4,t}(x)=K_{2,2t}(y)K_{2,t/2}(u,v)$; integrating the latter factor gives one. Thus the pair sums of a centered four-dimensional heat kernel have density $K_{2,2t}$. The pair-sum map is linear. Applying this map to the sum of two independent random vectors is the same as summing their images; the densities convolve by Fubini. Taking $t=s^2/2$ gives the displayed $g_s$ exactly.

At any continuity point $y$ of bounded $g$, the substitution $z=y-sw$ in the convolution gives

$$
g_s(y)=\int_{\mathbb R^2}g(y-sw)K_{2,1}(w)\,dw\longrightarrow g(y)\quad(s\downarrow0).
$$

This follows from dominated convergence, with a constant multiple of $K_{2,1}$ as majorant. In particular

$$
g_s(p)-g_s(q)\longrightarrow 1/384>0.
$$

Thus for every sufficiently small $s>0$ the reversed inequality remains strict. Both smoothed densities are real analytic and therefore continuous, as above. The same invertible map $T$ and the positive-measure neighborhood argument rule out all almost-everywhere modifications of the smoothed pair-sum density. The counterexample can therefore be chosen strictly positive and real analytic. ∎

## Related work

Dean and Verducci [3] studied injections preserving majorization, surjections preserving exchangeability, and nonsingular linear maps preserving Schur-concavity. The equal-block sum map here is dimension-reducing, and our example addresses this particular map rather than a general characterization. There is also no conflict with the positive log-concave subclass: Prékopa's marginal log-concavity theorem [8, Theorem 6, p. 342] (see also [7]), combined with symmetry under permutations of equal blocks, gives Schur-concavity. This is the known positive context of Conjecture 2 of the 1987 report, not a second result here.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/ff2325d3ff0ae5e2a2d21dc88c858bdb95f4dfc5/results/probability-and-statistics/boland-proschan-tong-continuous-block-sums/lean) refutes the original universal conjecture over positive block sizes by the actual finite-dimensional Lebesgue density at $m=k=2$. The compact example, its determinant-one transport, fiber areas, volume $128$, normalized input and marginal, gap $1/384$, and the impossibility of any almost-everywhere repair are proved without additional mathematical inputs. The translation to strictly positive coordinates is an elementary paper corollary.

The full formalization has two explicit established analytical inputs for the smoothing result: Marshall and Olkin's same-dimensional convolution theorem [5, 6] and Driver's Gaussian expectation analyticity theorem [4, Theorem 9.2]. The actual Gaussian probability and $L^2$ hypotheses, convolution identity, square-majorization inequality, positivity, covariance doubling, pushforward measure identity, dominated-convergence limit and arbitrarily small positive smoothing scales are verified. No step involving block-sum preservation or the counterexample is an assumption. All fourteen modules were independently replayed successfully; the final declarations depend only on standard Lean axioms, with the two cited theorems represented as explicit premises for the smoothing result. Thus the literal conjecture's refutation is checked without external premises, while the full note uses these two prior results.

## AI Usage

OpenAI Dot developed the original proof and prepared the matched mathematical and formal arguments.

## AI Reviewers

Separate AI reviewers checked the source question, the counterexample and analytic strengthening, and independently replayed the fourteen Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/boland-proschan-tong-continuous-block-sums/note.pdf) used the same construction. The revision gives explicit derivations of the square-majorization and Gaussian factorization identities, the exact measure-level checks and the scope of the analytical inputs, and clarifies the nonnegative-variable case.

## References

[1] Philip J. Boland, Frank Proschan, and Y. L. Tong. Some majorization inequalities for functions of exchangeable random variables. Technical Report M-769, Florida State University, 1987. [doi:10.21236/ADA188207](https://doi.org/10.21236/ADA188207).

[2] Philip J. Boland, Frank Proschan, and Y. L. Tong. Some majorization inequalities for functions of exchangeable random variables. In *Topics in Statistical Dependence*, IMS Lecture Notes–Monograph Series 16, pp. 85–91. Institute of Mathematical Statistics, 1990. [doi:10.1214/lnms/1215457551](https://doi.org/10.1214/lnms/1215457551).

[3] A. M. Dean and J. S. Verducci. Linear transformations that preserve majorization, Schur concavity, and exchangeability. *Linear Algebra and its Applications*, 127:121–138, 1990. [doi:10.1016/0024-3795(90)90339-E](https://doi.org/10.1016/0024-3795(90)90339-E).

[4] Bruce K. Driver. [Heat kernel weighted $L^2$-spaces](https://mathweb.ucsd.edu/~bdriver/Cornell%20Summer%20Notes%202010/Lecture_Notes/Heat%20kernel%20weighted%20L2%20spaces_ver2.pdf). Cornell Summer School lecture notes, 2010.

[5] Albert W. Marshall and Ingram Olkin. Majorization in multivariate distributions. *Annals of Statistics*, 2(6):1189–1200, 1974. [doi:10.1214/aos/1176342873](https://doi.org/10.1214/aos/1176342873).

[6] Albert W. Marshall, Ingram Olkin, and Barry C. Arnold. *Inequalities: Theory of Majorization and Its Applications*. Springer, 2nd edition, 2011. [doi:10.1007/978-0-387-68276-1](https://doi.org/10.1007/978-0-387-68276-1).

[7] András Prékopa. [Logarithmic concave measures with application to stochastic programming](https://acta.bibl.u-szeged.hu/14319/1/math_032_fasc_003_004_301-316.pdf). *Acta Scientiarum Mathematicarum (Szeged)*, 32:301–316, 1971.

[8] András Prékopa. [On logarithmic concave measures and functions](https://acta.bibl.u-szeged.hu/14411/1/math_034_335-343.pdf). *Acta Scientiarum Mathematicarum (Szeged)*, 34:335–343, 1973.

[9] Y. L. Tong. [Some useful notions for studying stochastic inequalities in multivariate distributions](https://www.jstor.org/stable/4355793). In *Multivariate Analysis and Its Applications*, IMS Lecture Notes–Monograph Series 24, pp. 55–71. Institute of Mathematical Statistics, 1994.
