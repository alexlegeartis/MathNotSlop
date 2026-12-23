# The averaged-power question

For a bivariate mean $m$, let $A(x,y)=(x+y)/2$ and denote the power mean of order $r$ by $A_r$. In Section 5, Problem 2 of (Raïssouli and Sándor 2016) the authors ask, for convex $m>A$ or concave $m<A$,

> When does $m<(A+A_r)/2$ for some $r>1$, or respectively $m>(A+A_r)/2$ for some $r<1$, and what is the best order?

All strict comparisons concern $x\ne y$. Neither symmetry nor homogeneity of $m$ is needed here. On $0\le t<1$, let $$U(t)=\sup_{s>0,\,\pm}\frac{m(s(1\pm t),s(1\mp t))}{s},\quad
 L(t)=\inf_{s>0,\,\pm}\frac{m(s(1\pm t),s(1\mp t))}{s},$$ using $U$ in the convex and $L$ in the concave case. Write $P_r(t)=A_r(1+t,1-t)$.



**Theorem 1**. *If $m>A$ is convex, the bound in Problem 2 exists if and only if $$U(t)-1=O(t^2)\quad(t\downarrow0),\qquad U(1-)<3/2.$$ If $m<A$ is concave, the reverse bound exists if and only if $$1-L(t)=O(t^2)\quad(t\downarrow0),\qquad L(1-)\ge1/2.$$ In each case the sharp order is characterized below by scalar power-mean inversion of the single normalized envelope.*



#### Proof.

The normalized envelope $U$ is even and convex, with $U(0)=1$ and $1<U(t)\le1+t$ for $t>0$. Similarly $L$ is even and concave, with $L(0)=1$ and $1-t\le L(t)<1$. Their endpoint limits exist. Necessity follows from $$P_r(t)=1+(r-1)t^2/2+O(t^4)$$ and the limit at $t=1$ of the averaged power mean. In particular any finite $r>1$ gives endpoint $(1+2^{1-1/r})/2<3/2$.

For convex $m$, quadratic contact permits a fixed large $r_0$ for which $U(t)<(1+P_{r_0}(t))/2$ on $0<t<\delta$. Convexity yields $U(t)\le1+(U(1-)-1)t$. Put $k=2(U(1-)-1)<1$. For $r>0$, $P_r(t)\ge2^{-1/r}(1+t)$; hence $P_r(t)-1>kt$ on $\delta\le t<1$ for sufficiently large $r$. Increasing the order only improves the bound near zero.

For concave $m$, quadratic contact similarly gives a fixed negative $r_0$ with $L(t)>(1+P_{r_0}(t))/2$ for $0<t<\delta$. Shrink $\delta$ so $L(\delta)>1-\delta/2$. The chord from $\delta$ to $1$ yields $$L(t)-1/2\ge K(1-t),\quad K=\frac{L(\delta)-1/2}{1-\delta}>1/2.$$ For $r<0$, $P_r(t)\le2^{-1/r}(1-t)$. Taking a sufficiently negative order $r\le r_0$ completes the reverse comparison. $\square$

#### The sharp order.

In the convex case, the conditions proved above give $1<2U(t)-1<1+t$. Let $r(t)>1$ be the unique root of $P_{r(t)}(t)=2U(t)-1$, and put $r_*=\sup_{0<t<1}r(t)$. In the concave case $1-t<2L(t)-1<1$ by the same chord estimate and quadratic contact. Define $r(t)<1$ via $P_{r(t)}(t)=2L(t)-1$, and $r_*=\inf_{0<t<1}r(t)$. These scalar inversions are unique by strict monotonicity of power means; the existence criterion ensures $r_*$ is finite. Every larger order in the convex case, or smaller order in the concave case, gives the strict bound. At $r_*$ the nonstrict bound holds. The strict comparison at the endpoint holds exactly when no pair attains the envelope at an interior $t$ with $r(t)=r_*$. For symmetric homogeneous means this is simply the absence of an interior contact. Thus this is a full order characterization in terms of the normalized profile of the given mean, rather than a universal numerical order for unspecified $m$.

# Duality without differentiability

Problem 4(i) of (Raïssouli and Sándor 2016) asks whether their Proposition 3.1 still holds without its twice-differentiability hypothesis. Its assertion is that the dual $$m^*(x,y)=1/m(1/x,1/y)$$ of a convex homogeneous monotone mean is concave. We prove this in arbitrary dimension, including strict concavity between nonproportional vectors under strict coordinate monotonicity. This is the meaningful strict form for homogeneous functions, which are linear on rays.



**Theorem 2**. *Let $m$ be a convex positive homogeneous coordinate-nondecreasing mean on the positive $d$-dimensional cone. Its dual $m^*(x)=1/m(1/x)$ is concave. If $m$ is strictly coordinate-increasing, then its dual is strictly concave between nonproportional vectors.*



#### Proof.

By convex support and homogeneity, $m(x)=\sup_{a\in K}a\cdot x$, where $K$ consists of supporting linear forms. Every positive point has an active support. The coefficients are nonnegative: a support at $x$ obeys $a_i\ge[m(x)-m(x-\delta e_i)]/\delta\ge0$. If the coordinate is strictly increasing this bound is strict. Thus $$m^*(x)=\inf_{a\in K}\left(\sum_i a_i/x_i\right)^{-1}.$$ Each nontrivial weighted harmonic expression is concave, since by Cauchy–Schwarz it equals $$\inf_{\sum_i\sqrt{a_i}z_i=1}\sum_i x_i z_i^2.$$ The infimum of concave functions is concave. When all weights are positive the harmonic expression is strictly concave between nonproportional points: equality in concavity would require the same unique minimizing vector $z_i=H_a(x)\sqrt{a_i}/x_i$ at both points, forcing proportionality. Choose an active support at the reciprocal of the interpolated point; its weights are positive under strict monotonicity, and the strict harmonic inequality proves strict concavity of $m^*$. $\square$

# The order does not imply curvature

Problem 4(ii) asks whether $m<A$ forces strict concavity and $m>A$ forces strict convexity for symmetric homogeneous strictly monotone means. Both answers are negative, even for smooth means. Set $$t=\frac{x-y}{x+y},\quad h(t)=t^2(1-t^2),\quad
 m_\pm(x,y)=A(x,y)(1\pm h(t)/20).$$ Since $0\le h(t)\le |t|$, these are means, and they are symmetric, homogeneous and smooth. Their coordinate derivatives are positive: they are respectively of the form $$\tfrac12[1\pm(h+(1-t)h')/20],\qquad
 \tfrac12[1\pm(h-(1+t)h')/20],$$ where $|h|\le1/4$, $|h'|\le6$. Off-diagonal $m_+>A>m_-$, but on the line $x+y=2$, their curvature is determined by $\pm h''(t)=\pm(2-12t^2)$, which changes sign. Neither implication holds.

# Related Work

The original paper provides sufficient comparisons for particular named means and notes that the contraharmonic mean has no requested upper bound. Our first theorem gives the general exact existence conditions. Its duality companion uses classical convex support and harmonic concavity to dispense with the differentiability assumption; the final examples refute both order-curvature implications. No assertion is made about Problem 1 or of absolute priority beyond the literature and public problem collections checked.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the envelope criterion, scalar order characterization, support-function proof and explicit smooth counterexamples.

# AI Reviewers

A separate OpenAI Dot agent independently reviewed the exact questions, both existence directions, sharp-order scope, support representation and monotonicity of the counterexamples. No formal verification is claimed.





Raïssouli, Mustapha, and József Sándor. 2016. “Sub-Super-Stabilizability of Certain Bivariate Means via Mean-Convexity.” *Journal of Inequalities and Applications* 2016: 273. <https://doi.org/10.1186/s13660-016-1212-z>.




