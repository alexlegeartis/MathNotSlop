# The question

Kaufmann (Kaufmann 2013) fixed a compact metric space $K$ homeomorphic to a subset of $\mathbb R^n$ and asked:

> Does there exist $f:K\to\mathbb R^n$ which is one-to-one and Lipschitz?

In the discussion, Ivanov pointed out the earlier three-dimensional counterexample of Burago, Ivanov and Shoenthal (Burago, Ivanov, and Shoenthal 2007). Kaufmann singled out the two remaining cases $n=1,2$. We give a negative answer to both. The metric need not be intrinsic; there is no Lipschitz requirement on the inverse.

# Fold an arc at every scale



**Theorem 1**. *There is a metric $d$ compatible with the topology of $[0,1]$ for which every monotone Hölder function $([0,1],d)\to\mathbb R$ of positive exponent is constant.*



Set $M_j=3^{j^2}$ for $j\ge1$. On each interval $[a,a+h]$ of the $M_j$-grid, define $g_j$ by linear interpolation of the values $a,a+h,a,a+h$ at the four equally spaced nodes. Each $g_j$ is $3$-Lipschitz and within $1/M_j$ of the identity. Define $$h_i=\lim_{m\to\infty}g_i\circ g_{i+1}\circ\cdots\circ g_m .$$ Appending $g_{m+1}$ changes the composition by at most $3^{m-i+1}/M_{m+1}$, a summable bound. Thus $h_i$ is continuous and $h_i=g_i\circ h_{i+1}$. All folds of index at least $i$ preserve each $M_i$-grid cell, so $\|h_i-\mathrm{id}\|_\infty\le1/M_i$. Consequently $$d(s,t)=\sum_{i\ge1}3^{-i^3}|h_i(s)-h_i(t)|$$ separates points. This metric is continuous in the usual topology by uniform convergence, and induces that topology by compactness.

Now return to an $M_j$-cell $[a,a+h]$. The four marked points are grid nodes for all finer folds. Therefore $h_j(a)=h_j(a+2h/3)$ and $h_j(a+h/3)=h_j(a+h)$; every $h_i$ for $i\le j$ factors through $h_j$. Each of these two pairs has distance at most $W_j=\sum_{i>j}3^{-i^3}$. If $|f(s)-f(t)|\le C d(s,t)^\alpha$ and $f$ is monotone, its oscillation across the cell is at most $2C W_j^\alpha$: the two pairs span overlapping intervals covering the cell. Summing over the grid gives $$|f(1)-f(0)|\le 2CM_j W_j^\alpha \longrightarrow0
 \qquad(\alpha>0).$$ Thus $f$ is constant. A continuous injection of an interval into the line must be strictly monotone, proving the first negative answer.

# Area detects an injective circle foliation

Write $A=([0,1],d)$ and give $A\times S^1$ the sum of $d$ and chord distance.



**Theorem 2**. *There is no injective Lipschitz map $A\times S^1\to\mathbb R^2$. The same is true of a suitable compact metric disk.*



Suppose $F$ is such an injection, of Lipschitz constant $L$. Compactness makes it a homeomorphism onto its image. The slices $u_s(\theta)=F(s,e^{i\theta})$ are disjoint Jordan curves of length at most $2\pi L$. For $s<t$ their bounded interiors are strictly nested. Indeed, by invariance of domain the image of $(s,t)\times S^1$ is open. It is also connected and bounded, with boundary precisely the two slices, by compactness and injectivity. It is therefore an entire complementary component of the two curves. If their interiors were disjoint, only the unbounded component could have both curves in its boundary. Nested disjoint curves enclose strictly different areas, so the enclosed area $V(s)$ is injective.

For Lipschitz closed curves $u,v$ let $S(u)=\tfrac12\int u\times u'$ denote signed area, with the planar determinant as cross product. Integration by parts gives $$2(S(u)-S(v))=\int (u-v)\times(u'+v').$$ For a rectifiable Jordan curve its enclosed area is $|S(u)|$. Since $\|u_s-u_t\|_\infty\le Ld(s,t)$, the identity gives $|V(s)-V(t)|\le2\pi L^2d(s,t)$. This contradicts the arc theorem. To obtain a disk, glue a Euclidean closed unit disk to one end circle along their common chord metric. The metric amalgam preserves the metric of the annulus: excursions through the disk cannot shorten a chord. It is a compact topological disk and any injection would restrict to the forbidden injection of its annulus.

# Dimension

If $1/M_{k+1}<\delta=|s-t|\le1/M_k$, then for $i\le k$ the uniform error of cutting off the composition after $g_k$ is at most $C 3^k/M_{k+1}$, by summing the above approximation bounds. The cutoff is $3^k$-Lipschitz. For $i>k$ use $\|h_i-\mathrm{id}\|_\infty\le1/M_{k+1}$. This gives $\sup_i|h_i(s)-h_i(t)|\le C'3^k\delta$. Since $3^k\delta^{1-b}$ stays bounded for each $0<b<1$, the usual parametrization of $A$ is $b$-Hölder for every such $b$. The product parametrization has the same property. The Hausdorff dimensions of the arc and annulus are consequently at most one and two, respectively; topological dimension gives equality.

# Related Work

Burago, Ivanov and Shoenthal’s three-dimensional example (Burago, Ivanov, and Shoenthal 2007) is a length space. In contrast, the metric constructed here deliberately allows very short distances across an interval without shrinking its entire order diameter. The planar conclusion answers Kaufmann’s arbitrary-metric question, not the stronger question for intrinsic metric disks. Ivanov had suggested that a negative example without the intrinsic requirement might exist in dimension two. The area argument supplies such an example without linked curves.

# AI Usage

OpenAI Dot developed the folding metric, the order obstruction, and the conversion from a planar injection to a Lipschitz area coordinate. It checked the source question, prior scope and dimension estimates and drafted the note.

# AI Reviewers

A separate OpenAI Dot agent checked the paired-fold distances, the dimension bounds, nesting and the signed-area estimate, and the metric gluing argument. No human or formal verification is asserted.





Burago, Dmitri, Sergei Ivanov, and David Shoenthal. 2007. “Two Counterexamples in Low-Dimensional Length Geometry.” *Algebra i Analiz* 19 (1): 46–59. <https://doi.org/10.1090/S1061-0022-07-00984-3>.





Kaufmann, Pedro. 2013. “On Lipschitz Embeddability of Certain Compact Metric Spaces into $\mathbb R^n$.” MathOverflow, question 125283, 22 March; follow-up 26 March. <https://mathoverflow.net/q/125283>.




