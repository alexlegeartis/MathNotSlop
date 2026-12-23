#### Original question.

The 2010 University of Louisville Open Problems Workshop, Problem 10, p. 14, gives two definitions of central segment order and states the conjecture $\mathfrak p_1\ne\mathfrak p_2$ (Biró and Trotter 2010b). We prove $\mathfrak p_1\not\subseteq\mathfrak p_2$. This also establishes distinctness and the first noncontainment in the stronger journal Conjecture 2.7 (Biró and Trotter 2010a), first published online in 2009. The reverse noncontainment is not addressed.

A central segment starts at $(-l,0)$ and ends at $(r,u)$, with $l,r,u>0$. A segment $s$ exceeds $t$ if it starts strictly to the left and lies strictly above $t$ throughout the overlap of their horizontal projections; in the first kind it must end to the right of $t$, and in the second kind to the left.



**Theorem 1**. *There is a finite central segment order of the first kind with no representation of the second kind.*



#### Probes and three samples.

Assume the contrary. By Biró and Trotter’s endpoint-order lemma (Biró and Trotter 2010a, Lemma 5.2), any first-kind configuration in general position can be represented in the second kind so that its original order of right endpoint abscissae becomes the order of the absolute left abscissae, and its original order of absolute left abscissae becomes the *reverse* order of right abscissae. We use this on the whole finite configuration below.

Fix any finite list of distinct positive pairs $(r,u)$, with base segments ending at $(r,u)$ and starting at $(-1/2,0)$. At each $i=1,2,3$, and for every ordered pair of bases $p,q$ with $$\frac{u_p}{r_p+i}>\frac{u_q}{r_q+i},$$ add two probe segments. They start in disjoint narrow bands on either side of $(-i,0)$ and end to the right of every base. At a probe’s absolute left abscissa $l$ choose its slope strictly between $u_q/(r_q+l)$ and $u_p/(r_p+l)$. The inequalities defining these choices persist on sufficiently narrow bands. A probe $T$ is above a base at that base’s left endpoint. At the right endpoint it is strictly above $q$ but strictly below $p$. Consequently $T>q$ and $T\parallel p$ in the first-kind poset. Perturb into general position while preserving these strict comparisons, the bands, and all strict orders between different original $r$ values.

Apply the endpoint-order lemma. In the second-kind configuration each probe starts to the left of every base and ends before every base. At its own right endpoint the probe is above $q$ by $T>q$, but at or below $p$ by $T\parallel p$. Indeed, at the left end of its overlap with $p$ it is above $p$, so if it were above $p$ at the right end as well it would dominate $p$. The height of $p$ therefore exceeds that of $q$ at a point in each of the two probe bands’ images. A common vertical abscissa $X_i$ between those entire images inherits every such strict inequality because differences of base-line heights are affine. All samples have positive abscissae, $X_2$ lies strictly between $X_1$ and $X_3$, and the negative roots of the base lines are ordered by $-r$ between distinct $r$ groups.

#### An ordinal obstruction.

Let $x_0=-2,\ y_0=-1,\ h=1/32$ and $D=(x_0-2h,x_0+2h)\times(y_0-2h,y_0+2h)$. On this rectangle both coordinates are negative and $1<x/y<3$. For $(x,y)\in D$ put $$u=\frac{2}{y-x},\qquad r=-uy-1=\frac{3y-x}{x-y}.$$ Both are positive. The negative reciprocals of the three pencil slopes are $y,(x+y)/2,x$. For any finite rational subset of $D$, the preceding construction supplies positive line heights. Scale the height at $X_3$ by its positive barycentric coefficient for interpolation at $X_2$, and call it $A(x,y)$; do likewise at $X_1$ and call it $B(x,y)$. Then $A$ is strictly ordered by $x$, $B$ by $y$, and $A+B$ by $x+y$, whenever the relevant keys differ. Finally $A/B$ is monotone in $r$ with one common sense: the unscaled ratio for a line with root $R$ is $(X_3-R)/(X_1-R)$, strictly monotone in $R$ since the samples are distinct and lie to the right of all roots. We show that no such assignments exist on every finite rational subset of $D$.

Suppose otherwise, take assignments $A_m,B_m$ on an increasing finite exhaustion of the rational points of $D$, and pass to a subsequence of fixed ratio monotonicity sense. Form the anchors $a_m(x)=A_m(x,y_0)$, $b_m(y)=B_m(x_0,y)$. If $x<x'$ and $y<y'$ are rational and $x'-x<y'-y$, then eventually $$a_m(x')-a_m(x)\le b_m(y')-b_m(y).
 \tag{1}$$ Indeed, compare the coordinate sums at $(x'+e,y+e)$ and $(x-e,y'-e)$ for sufficiently small rational $e>0$ and use strict coordinate monotonicity to compare their two heights to the anchors. The reverse comparison holds upon interchanging the coordinate roles for the opposite length inequality.

Subtract the respective central anchors and divide by the sum $S_m>0$ of the two anchor increments on $[x_0-h,x_0+h]$ and $[y_0-h,y_0+h]$. Each fixed normalized rational coordinate is eventually bounded in absolute value by $1$, by comparison with the opposite $2h$ interval in (1). Extract pointwise limits $a,b$ on the rational coordinates. Splitting the opposite anchor interval into $N$ equal parts in (1) bounds any limiting rational increment of length $<2h/N$ by $1/N$. Thus both limits extend continuously to the real intervals. Comparing arbitrarily slightly longer opposite intervals shows by continuity that all increments on equal lengths agree, hence both functions are affine with the same slope (use the midpoint identity). The normalization gives $$a(x)=c(x-x_0),\qquad b(y)=c(y-y_0),\qquad c=1/(4h)>0.$$ Squeezing each $A_m(x,y)$ between neighboring rational $x$-anchors proves that it has this same centered and scaled limit at every fixed rational point; likewise for $B_m$.

The absolute height offsets may diverge. Write $U_m=a_m(x_0)/S_m$ and $V_m=b_m(y_0)/S_m$, and take a subsequential limit $$(\alpha,\beta,\eta)=\lim_m (U_m,V_m,1)/(1+U_m+V_m).$$ The three coordinates are nonnegative and sum to one. For fixed rational $P,Q\in D$, divide the determinant $A_m(Q)B_m(P)-A_m(P)B_m(Q)$ by $S_m^2(1+U_m+V_m)$. Its limit is $$\alpha[b(P)-b(Q)]+\beta[a(Q)-a(P)]
   +\eta[a(Q)b(P)-a(P)b(Q)].
 \tag{2}$$ By ratio monotonicity it has opposite weak signs when $r(Q)>r(P)$ and $r(Q)<r(P)$; density and continuity give this for real points as well. The function $r$ can be perturbed either way at each interior point, so (2) vanishes for every pair with equal $r$.

On a ray $x=\kappa y$, the factor multiplying $c(y_Q-y_P)$ in (2) is $-\alpha+\kappa\beta+\eta c(x_0-\kappa y_0)$. Using distinct points on each of two different rays through the rectangle forces $\alpha=\eta c x_0$ and $\beta=\eta c y_0$. Since $x_0,y_0<0$, this is incompatible with nonnegativity and $\alpha+\beta+\eta=1$. This contradiction proves the theorem.

#### Related work.

Biró and Trotter gave an endpoint-order forcing lemma and a reduction to pencil pseudoline stretchability, and excluded continuous shift-insensitive transformations (Biró and Trotter 2010a, secs. 5–8). The new argument uses the endpoint-order lemma directly with two probes per comparison and does not assume that the target representations come from a continuous map. Neither a minimal finite witness nor a result on unrestricted noncentral representations is asserted.

#### AI Usage.

OpenAI Dot developed the probe construction, the compactness and determinant argument, retrieved the original sources, and drafted the note.

#### AI Reviewers.

A separate OpenAI Dot pass checked the original workshop and journal scopes, the endpoint-order lemma and both probe comparisons, the common-slope normalization, and the two-ray contradiction.





Biró, Csaba, and William T. Trotter. 2010a. “Segment Orders.” *Discrete & Computational Geometry* 43 (3): 680–704. <https://doi.org/10.1007/s00454-009-9202-2>.





———. 2010b. “Segment Orders, Problem 10.” University of Louisville Open Problems in Discrete Mathematics Workshop, p. 14. <https://dwest.web.illinois.edu/regs/UL2010.pdf#page=14>.




