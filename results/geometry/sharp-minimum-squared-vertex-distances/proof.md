# The question and theorem

For a convex polygon with vertices $x_1,\dots,x_n$ and perimeter one, put $T_n=\sum_{i<j}|x_i-x_j|^2$. Larcher and Pillichshammer asked for its sharp lower bound and extremal polygon (Larcher and Pillichshammer 2008, 354, remaining Open Problem 1). Januszewski’s construction paper (Januszewski 2012) was followed by his explicit question whether $T_n$ is always greater than $n/8-1/(8n)$ (Januszewski, n.d., 15). Dumitrescu records the earlier linear lower estimate $2n/(3\pi^2)$ and the limiting segment upper estimate $n/8$ (Dumitrescu 2012, 2).



**Theorem 1**. *The infimum of $T_n$ is $(n^2-1)/(8n)$ for every $n\ge3$. The weak equality configuration, up to isometry and permutation, has three points $(-a,0),(a,0),(0,h)$ and $n-3$ copies of $(0,0)$, where $$a=\frac{n-1}{4n},\qquad h=\frac{1}{2\sqrt n}.$$ Thus equality holds for the equilateral triangle when $n=3$; for $n\ge4$ no convex polygon with $n$ distinct vertices attains it.*



# A weak optimizer

Let $p$ be the hull perimeter, $g$ the centroid of the marks, and $E=\sum_i|x_i-g|^2$, so $T_n=nE$. Allow multiplicities and marked points anywhere on the hull boundary, counting a segment’s perimeter as twice its length. At $p=1$ the configurations form a compact set modulo translation: the diameter is at most $1/2$, supporting lines preserve boundary membership in nondegenerate limits, and perimeter is continuous by Cauchy’s formula. We maximize $R=p^2/E$. For segment hulls, the endpoints give $E\ge p^2/8$. For $n=3$ the result is Cauchy’s inequality on the three side lengths, so assume $n\ge4$ and a nondegenerate hull.

Let $k$ be the number of extreme points. If $k<n$, put all $n-k$ nonextreme marks at one nearest point $w$ of the boundary to $g$. This preserves $p$ and cannot increase $E=\min_z\sum_i|x_i-z|^2$. At an optimizer the centroid therefore stays the same. The point $w$ is inside a side, since a disk centered at the interior point $g$ cannot touch two nonparallel sides at their common endpoint. Any original optimizer already had all its nonextreme marks equal to $w$: their distances to $g$ must all equal $|w-g|$ and their average must equal $w$, which forces coincidence.

Put $\kappa=E/p$ and let $t_i$ be the unit tangents of successive edges, oriented counterclockwise. Stationarity at a freely moving extreme point gives $$x_i-g=\kappa(t_{i-1}-t_i),$$ by differentiating $p^2/E$. For two consecutive free vertices, the component of their difference perpendicular to the joining edge shows that the sines of their exterior turns are equal.

If $k=n$, all turns are $\theta$ or $\pi-\theta$ with $0<\theta\le\pi/2$. If $j$ are the larger turns, then $j\pi+(n-2j)\theta=2\pi$ and $R=2n-2(n-2j)\cos\theta$, using $p=\sum_i(x_i-g)\cdot(t_{i-1}-t_i)$. For $j=0,1$ this is at most eight by the monotonicity of $m\sin^2(x/m)$ in $m$ (decreasing when $x/m\le\pi/4$, since $\tan u\le 2u$ there). The values are respectively $4n\sin^2(\pi/n)$ and $4+4(n-2)\sin^2(\pi/(2(n-2)))$. For $j=2$ the turn sum forces $n=4$. For $j\ge3$, $n-2j<0$ and $2\pi\ge n\pi/2$, again forcing $n=4$. Both cases give $R=8$.

# The turn equations at the bottom side

Now $k<n$. Orient the side containing $w$ along the positive horizontal axis, with the polygon above it. Let $\alpha,\beta$ be the turns at its right and left endpoints, $\gamma_1,\dots,\gamma_r$ the intervening upper turns, and $b=n-k+2\ge3$ the number of bottom marks, including these endpoints. Here $r=k-2$. Horizontal variations fix the bottom endpoints’ relative horizontal coordinates at $\kappa(1-\cos\alpha)$ and $\kappa(\cos\beta-1)$, and give $w_x=g_x$. With $S=\sin\alpha+\sin\beta$, the centroid equation gives $g_y=\kappa S/b$. Using the expression for $p$ from the preceding section, $$R=(1-\cos\alpha)^2+(1-\cos\beta)^2
   +\sum_i2(1-\cos\gamma_i)+S^2/b.             \tag{1}$$ The first rising edge is parallel to $(\cos\alpha,\sin\alpha)$. Projecting the difference of its endpoints perpendicularly to this vector, and doing the same on the other side, gives $$\sin\gamma_1=\sin\alpha(1-\cos\alpha)+(S/b)\cos\alpha,
 \qquad
 \sin\gamma_r=\sin\beta(1-\cos\beta)+(S/b)\cos\beta.$$ The two left sides agree by the free-vertex equations (or $r=1$). Set $z=(\alpha+\beta)/2$, $d=(\alpha-\beta)/2$, $c=\cos z$, and $C=\cos d>0$. Subtracting gives either $\alpha=\beta$ or $$c=C\bigl((2-2/b)c^2-(1-2/b)\bigr).          \tag{2}$$ For $0<c<1$ the bracket is strictly less than $c$, and for $c=0$ it is negative. Thus $\alpha=\beta$ if $\alpha+\beta\le\pi$.

# A hull with at least four extreme points

Here $r\ge2$ and the upper turns are $\theta,\pi-\theta$. If $\alpha+\beta\ge\pi$, their total is at most $\pi$. They must all be equal small turns, except possibly a supplementary pair, which gives the same bound. Comparing $r$ with two by the sine monotonicity above bounds the middle sum in (1) by $4(1+c)$. Replacing $b$ by two in (1) consequently gives $$R\le8+(1-C)\bigl(4c-2c^2(1+C)\bigr)\le8 .$$

Otherwise $\alpha=\beta=a<\pi/2$. The bottom contribution is at most $$Q(a)=2(1-\cos a)^2+\tfrac43\sin^2 a
 \le\tfrac{10}{3}\sin^2 a.$$ If $j$ upper turns are large, their contribution is $M=2r-2(r-2j)\cos\theta$, with $j\pi+(r-2j)\theta=2\pi-2a$. The cases are as follows.

- $j=0$. For $r\ge4$, compare $r$ with four: $M=4r\sin^2((\pi-a)/r)\le8-8\sin(a/2)$. Also $Q\le(20/3)\sin(a/2)$. For $r=3$ one has $a\in[\pi/4,\pi/2]$, where $Q+M$ is convex and is less than eight at both endpoints. The case $r=2$ would require $a\ge\pi/2$.

- $j=1$. For $r\ge4$, compare $r-2$ with two: $M\le8-4\sin a$, which suffices since $Q\le(10/3)\sin a$. For $r=3$, $M=8-4\sin^2a$. The case $r=2$ again requires $a=\pi/2$.

- $j=2$. Only $r=2,3$ are possible. At $r=2$ we have $M=4+4\cos a$; using $b=2$ in the bottom contribution gives exactly eight in total. At $r=3$, $M=8-4\sin^2a$.

- $j\ge3$. The total is less than $2\pi$, so $r-2j<0$ and $r<4$. Thus $r=j=3$, with common turn $G=(2\pi-2a)/3$ and $a\le\pi/4$. The first upper vertex lies strictly above the bottom side, so $(1+2/b)\sin a>\sin(a+G)\ge\sqrt2/2$; hence $a>\pi/8$. On this range, $M=6(1-\cos G)$ has derivative at most $-2\sqrt3$, whereas $Q'\le2\sqrt2-2+4/3<2\sqrt3$. At $\pi/8$, $M<7.65$ and $Q<0.22$.

In each case $R\le8$.

# A triangular hull

Here $r=1$, $b=n-1$, $c<0$; put $q=-c$. If $\alpha=\beta$, (1) becomes $$R=6+4/b+4q-(2+4/b)q^2 .$$ Its unique maximum is $8n^2/(n^2-1)$, at $q=b/(b+2)$. The equal bottom turns give the isosceles triangle in the theorem after normalizing $p=1$; $w_x=g_x$ puts the remaining marks at the midpoint.

If $\alpha\ne\beta$, write $L=1-2/b-(2-2/b)q^2$. Equation (2) gives $q=CL$, so $L\ge q>0$. Factoring $L-q$ shows $q\le q_*=(b-2)/(2(b-1))$, and then $L\ge q_*$. Substitution in (1) gives $$R=8-6q^2+2qC=8+2q^2(1/L-3).$$ For $b\ge4$ this is at most eight. For $b=3$ it is at most $8+1/8$, still smaller than the isosceles value.

The displayed equality model indeed has $p=1$ and $E=2a^2+(1-1/n)h^2=(n^2-1)/(8n^2)$. To approximate the model with distinct extreme vertices, approximate the triangle by smooth strictly convex bodies, choose distinct boundary points converging to the marks, and rescale their convex hulls to perimeter one. This proves the sharp infimum and the stated nonattainment.

# AI Usage

OpenAI Dot developed the weak-optimizer reduction, derived the turn equations and equality geometry, and drafted the proof after checking the historical problem and prior bounds.

# AI Reviewers

An independent OpenAI reviewer checked compactness and the boundary replacement, the stationarity and turn equations, all angle cases, and the infimum and equality classification.





Dumitrescu, Adrian. 2012. “Metric Inequalities for Polygons.” <https://arxiv.org/pdf/0912.3929v4#page=2>.





Januszewski, Janusz. 2012. “A Convex Polygon with Small Sum of Squared Distances Between Its Vertices.” *Geombinatorics* 21 (3): 97–100. <https://geombina.uccs.edu/past-issues/volume-xxi>.





———. n.d. “Autoreferat.” <https://wmi.amu.edu.pl/__data/assets/pdf_file/0018/168120/JJ_autoreferat.pdf#page=15>.





Larcher, Gerhard, and Friedrich Pillichshammer. 2008. “The Sum of Distances Between Vertices of a Convex Polygon with Unit Perimeter.” *American Mathematical Monthly* 115 (4): 350–55. <https://doi.org/10.1080/00029890.2008.11920535>.




