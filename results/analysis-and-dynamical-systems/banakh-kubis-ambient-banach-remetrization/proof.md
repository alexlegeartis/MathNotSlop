# Question

Banakh, Kubiś, Novosad, Nowak and Strobin (Banakh et al. 2015, Problem 6.16) consider a topologically contracting finite function system on a compact metrizable space $X$, whose restrictions to its attractor are Banach contractions in a compatible metric. They ask:

> *Is there an admissible metric on $X$ making the function system $\mathcal F$ Banach contracting?*

The ambient metric need not extend the given one. We rule out even the existence of an unrelated compatible ambient metric.

# The system

Write $S=[0,1]^2$, $I=[0,1]\times\{0\}$, and $h(y)=y/(1+y)$. Take $$F_i(x,y)=\left(\frac{x+i}{2},h(y)\right)\quad(i=0,1),
 \qquad G(x,y)=\left(\frac14+\frac{x}{2}+\frac{y}{4},\frac{y}{2}\right).$$ These are analytic embeddings of $S$ into itself. On $I$ they are the three similarities $x\mapsto x/2+b$, $b=0,1/2,1/4$. The first two already cover $I$.

A depth-$n$ cylinder is the image of $S$ under a composition of $n$ maps from this system. Write $H_n(d)$ for the largest $d$-diameter of such a cylinder.



**Theorem 1**. *The system is topologically contracting with attractor $I$. For every compatible metric $d$ on $S$, $H_n(d)\ge c_d/n$ for all sufficiently large $n$, with $c_d>0$. For the Euclidean metric, $H_n=O(1/n)$.*



#### Uniform shrinking.

After any $j$ maps the vertical coordinate is at most $h^j(1)=1/(j+1)$: the other vertical update is $y/2\le h(y)$. If the horizontal span is $W_j$, then $$W_{j+1}\le \tfrac12 W_j+\tfrac1{4(j+1)},\qquad
 W_n\le 2^{-n}+\tfrac14\sum_{j=0}^{n-1}\frac{2^{-(n-1-j)}}{j+1}=O(1/n).$$ Split the sum at $n/2$ and sum the two geometric tails. Nested prefix cylinders thus have singleton intersection; compact domination follows from invariance of $S$. This gives topological contractivity. For any nonempty compact seed $K$, its depth-$n$ images and those of $I$ meet the same cylinders. Since the images of $I$ cover $I$, the union for $K$ converges to $I$ in Hausdorff distance.

#### A short chain in every metric.

The depth-$n$ cylinders using only $F_0,F_1$ are exactly the rectangles $$[j2^{-n},(j+1)2^{-n}]\times[0,1/(n+1)],\qquad 0\le j<2^n .$$ Put $\Delta=2^{-n-1}$. After applying $G$, the left edge of the $j$th rectangle becomes the segment $(a+v/2,v)$, $0\le v\le 1/[2(n+1)]$, where $a=1/4+j\Delta$. Fix any such $a\in[1/4,1/2)$ and a positive multiple $\delta$ of $\Delta$ with $\delta\le 1/[4(n+1)]$ and $a+\delta\le1/2$. Two cylinders of depth $n+1$ suffice to advance from $(a,0)$ to $(a+\delta,0)$: the sheared cylinder contains $(a,0)$ and $(a+\delta,2\delta)$; an unsheared cylinder above $a+\delta$ contains the latter point and $(a+\delta,0)$, since $2\delta\le1/(n+2)$. This costs at most $2H_{n+1}(d)$ in any metric $d$.

For large $n$, the mesh size $\Delta\le1/[8(n+1)]$. Choose the largest multiple $D$ of $\Delta$ not exceeding $1/[4(n+1)]$, so $D\ge1/[8(n+1)]$. Advance from $1/4$ to $1/2$ in steps of $D$, shortening the last step if necessary. Because both endpoints are on the mesh, even the last step is admissible. There are at most $2(n+1)+1$ steps. Consequently $$0<d\big((1/4,0),(1/2,0)\big)\le(4n+6)H_{n+1}(d).$$ If all three maps were contractions with maximum ratio $\lambda<1$, then $H_n(d)\le\lambda^n\operatorname{diam}_d S$. Compactness bounds the latter diameter; the displayed inequality excludes this exponential decay.

# Related work

Kameyama (Kameyama 2000) studied compatible self-similar distances on attractors themselves. A failure of contractive metrization on the attractor does not address Problem 6.16, which assumes such a metric exists. The original paper proves the desired ambient metrization for finite attractors (Banakh et al. 2015, Proposition 6.15). The example above shows it already fails for an interval with ordinary similarities.

# AI Usage

OpenAI Dot constructed the triangular maps, estimated arbitrary mixed words, and derived the metric-independent chain obstruction.

# AI Reviewers

An independent OpenAI Dot review checked the exact original question, the embedding and attractor claims, and the dyadic chain including its endpoint steps. No human or proof-assistant verification is claimed.





Banakh, Taras, Wiesław Kubiś, Natalia Novosad, Magdalena Nowak, and Filip Strobin. 2015. “Contractive Function Systems, Their Attractors and Metrization.” *Topological Methods in Nonlinear Analysis* 46 (2): 1029–66. <https://doi.org/10.12775/TMNA.2015.076>.





Kameyama, Atsushi. 2000. “Distances on Topological Self-Similar Sets and the Kneading Determinants.” *Journal of Mathematics of Kyoto University* 40 (4): 601–72.




