# Original question

> “… each induces a non-degenerate measurable differentiable structure? If so, then must the structures have the same dimension?” *Gong, [Question 1.8, p. 5 (2012)](https://cvgmt.sns.it/media/doc/paper/2001/gong-derivs2.pdf#page=5)*

Gong (Gong 2012, 5), Question 1.8, asks whether mutually singular Radon measures, each fully supported on the same metric space, can both induce nondegenerate measurable differentiable structures, and whether their dimensions must then agree. We use the ambient definition: the first-order chart expansion of a Lipschitz function at $x$ must hold as $y\to x$ through the whole metric space, not just through the chart’s measurable domain.



**Theorem 1**. *For every pair of positive integers $d_0,d_1$ there is a compact geodesic metric space supporting mutually singular, fully supported Radon probability measures $\mu_0,\mu_1$ of constant differentiability dimensions $d_0,d_1$, respectively.*





*Proof.* Index Euclidean cubes $C_w$ by finite words $w$ in the positive integers. A cube has dimension $d_p$ when the depth of $w$ has parity $p$. Start with diameter $s_\varnothing=1$. Choose distinct dense interior points $a_{w,j}$ in each cube and attach a corner of $C_{wj}$ at $a_{w,j}$, with diameter $s_{wj}=4^{-(j+1)}s_w$.

Use the point-gluing length metric on the union of cubes and complete it to obtain $X$. The metric on each cube is unchanged: routes between cubes follow the unique route in the index tree, passing through their attachment points. The closure of a child’s whole subtree is within $R_{wj}=2s_{wj}$ of its root attachment, by the geometric series of diameters. For each $\epsilon>0$, only finitely many cubes have diameter at least $\epsilon$, and these form a prefix-closed tree if the root is included. The union is within $2\epsilon$ of this compact finite collection. Thus $X$ is compact. It is geodesic because the original union is geodesic and compactness supplies limits of approximating midpoints.

Let $\mu_p$ be a probability mixture, with strictly positive weights, of normalized Euclidean volume on all cubes of parity $p$. These Radon measures are mutually singular: the two unions of cubes meet only in a countable attachment set, which both measures neglect. Both have full support. A ball meeting the dense union contains a relative neighborhood in one cube, and within it a corner neighborhood in an opposite-parity child, by density of the attachments. Each relative neighborhood has positive volume.

Fix a cube $C=C_w$. Its gate $\pi_C:X\to C$ fixes $C$ and sends each branch off $C$ to its attachment on $C$, including the parent-side branch if present. It is $1$-Lipschitz by the tree route and extends from the dense union. Every exterior point in the completion belongs to a completed branch: an approximating sequence in infinitely many distinct child branches would have distance to $C$ tending to zero. For $x\in C$ the identity $d(y,x)=d(y,\pi_Cy)+d(\pi_Cy,x)$ holds, first in the union and then by continuity.

Exclude the boundary and the countable attachment set from $C$. At Lebesgue-almost every remaining point $x$, the estimate $d(x,a_{w,j})\ge\sqrt{R_{wj}}$ holds eventually by Borel–Cantelli, since the total Euclidean volume of the balls with these radii is finite. Each fixed finite set of branches, including the parent side, stays at positive distance from $x$. Thus as $y\to x$ outside $C$ its child index $j$ tends to infinity, and $$\frac{d(y,\pi_Cy)}{d(y,x)}
 \le \frac{R_{wj}}{d(x,a_{w,j})}
 \le \sqrt{R_{wj}}\longrightarrow0.$$ Let $\xi_C$ be Euclidean coordinates composed with $\pi_C$. For any Lipschitz $f:X\to\mathbb R$, Rademacher’s theorem gives the derivative of $f|_C$ at almost every interior point $x$. The displayed estimate and the Lipschitz bound on $|f(y)-f(\pi_Cy)|$ turn this Euclidean expansion into $$f(y)-f(x)=D_C f(x)\bigl(\xi_C(y)-\xi_C(x)\bigr)+o(d(y,x))$$ through all ambient approaches. Uniqueness follows by approaching through the coordinate directions inside $C$. The derivatives are measurable Euclidean derivatives. For each parity the corresponding cube charts cover almost everywhere.

Finally, on overlap with any other chart of dimension $m$, differentiating its coordinate map in $\xi_C$ and vice versa gives matrices $A,B$. Composing the expansions and using uniqueness for the coordinates in each chart gives $BA=I_{\dim C}$ and $AB=I_m$ almost everywhere on the overlap. Hence $m=\dim C$, proving the specified dimensions. ◻



Taking $d_0=1,d_1=2$ answers the two clauses, respectively, yes and no. The question and construction impose no doubling or Poincaré assumption.

# AI Usage

An OpenAI research agent derived the dense alternating point-gluing construction, the Borel–Cantelli estimate making attachments negligible to first order, and the dimension argument, and checked related literature.

# AI Reviewers

An independent OpenAI research agent checked gluing, compact completion, both measure properties, the gate estimate, ambient chart uniqueness and the exact source scope.





Gong, Jasun. 2012. “Metric Derivations on Euclidean and Non-Euclidean Spaces.” <https://cvgmt.sns.it/media/doc/paper/2001/gong-derivs2.pdf#page=5>.




