# The three questions

In §5 of their [2014 preprint](https://arxiv.org/pdf/1402.6496v1#page=9), Horváth and Lángi (Horváth and Lángi 2016) ask the following (Problems 1–3, pp. 9–10; paraphrased).

1.  Among the inscribed cyclic $d$-polytopes with $d+3$ vertices, is the standard trigonometric model $C_d(d+3)$ the unique maximizer up to congruence? Does the same conclusion hold under Property Z, meaning a local volume maximum under perturbation of any one vertex on the sphere at a time (Definition 1)?

2.  Is an unrestricted maximum-volume inscribed $d$-polytope with $d+3$ vertices, for even $d$, necessarily noncyclic?

3.  If an inscribed cyclic $d$-polytope on $n\ge d+3\ge5$ vertices has Euclidean symmetry group $D_n$, must it be congruent to $C_d(n)$?

Here $D_n$ has order $2n$. We use the intended full-period model for $d=2m$: $$C_{2m}(n)=\operatorname{conv}
 \left\{\frac{1}{\sqrt m}
   \big(\cos(2\pi kj/n),\sin(2\pi kj/n)\big)_{k=1}^{m}:0\le j<n\right\}.$$ The printed angle $j\pi/n$ in Remark 3 of v1 (Remark 5 of v3) does not give the asserted symmetric model: the first sine coordinates have positive sum, whereas a full-dimensional cyclic orbit about its circumsphere center has zero centroid. Lángi’s later preprint (Lángi 2018) explicitly uses full-period angles in the symmetry classification as a first step toward Problem 1. In Problems 1 and 3 we distinguish congruence to the intended model from the erroneous half-period formula. In particular the maximizer in Problem 1 is not congruent to that literal formula; its vertex centroid is the center of the unit circumsphere, a congruence invariant.

# The cyclic volume maximum

Order the columns of the vertex matrix $Y=(v_0,\dots,v_{n-1})$ according to the cyclic combinatorial type. Even-dimensional neighborly rigidity (Shemer’s theorem; see (Padrol 2013, Theorem 2.2)) gives the alternating oriented matroid in this order: all increasing maximal minors of the homogeneous matrix $(\mathbf 1^{\mathsf T};Y)$ have the same nonzero sign. The full-period trigonometric model has this type as well. Indeed a nonzero affine functional on the trigonometric moment curve has at most $2m$ zeros in a period, by multiplication by $z^m$ with $z=e^{it}$. Thus the ordered determinants are never zero and have constant sign on the connected domain of ordered parameters.

Let $A$ be the skew-adjacency matrix of the directed $n$-cycle: $A_{j,j+1}=1$, $A_{j+1,j}=-1$ with indices modulo $n$, and other entries zero. Then $$d!\,\operatorname{vol}(P)=|\operatorname{Pf}(YAY^{\mathsf T})|.                                      \tag{1}$$ To see the signs, expand the $m$th exterior power, divided by $m!$, of $\sum_j v_j\wedge v_{j+1}$. The surviving terms are precisely matchings of $m$ cycle edges. The evenness criterion identifies their vertex sets with the facets. Each such matching is unique because each included run has even length and some vertex is omitted. First shift the origin to an interior point of $P$. The sign of a sorted facet determinant is the common homogeneous sign times $(-1)^{\#\{i\in F:i>j\}}$ for any outsider $j$: that outsider and the interior point are on the same side of the supporting hyperplane, and moving the appended outsider to sorted order gives this parity. For a matching with no wrap edge the parity is even, and its exterior term is sorted up to swaps of whole pairs. With a wrap edge the parity is odd, and the exterior term has the compensating minus sign from moving vertex $n-1$ over $d-1$ entries. Thus the exterior terms all have the same sign. The cones from the interior point over the facets partition $P$ up to their boundaries. Since $A\mathbf1=0$, shifting back preserves $YAY^{\mathsf T}$ and proves (1).

We use the compression inequality for a real $d\times n$ matrix $W$ and a real skew matrix $B$ with singular values $s_1\ge s_2\ge\cdots$: $$|\operatorname{Pf}(WBW^{\mathsf T})|
 \le \det(WW^{\mathsf T})^{1/2}
      \left(\prod_{\ell=1}^{d}s_\ell(B)\right)^{1/2}.                     \tag{2}$$ A rank-deficient $W$ gives zero. Otherwise set $Q=(WW^{\mathsf T})^{-1/2}W$ to orthonormalize its rows. The determinant of $QBQ^{\mathsf T}$ is the matrix coefficient of the induced $d$th exterior power of $B$ on the unit wedge of the row basis (transpose does not affect the bound). That operator has norm $\prod_{\ell=1}^d s_\ell(B)$ by singular value decomposition. Use $\operatorname{Pf}^2=\det$. If $s_d>s_{d+1}$ and $s_d>0$, equality forces the wedge of the row space to lie in the one-dimensional leading singular space of the exterior power, so the row space is the leading $d$-dimensional singular space of $B$. Conversely that space is $B$-invariant and gives equality.

Now set $n=d+3=2m+3$. The Fourier eigenvalues of $A$ are $2\mathrm i\sin(2\pi k/n)$, and the unique least nonzero conjugate pair in absolute value has indices $\pm(m+1)$. The leading $d$ singular directions are therefore the pairs $\pm1,\dots,\pm m$. The product of one singular value per nonzero pair is $\sqrt n$, by $\prod_{k=1}^{n-1}|1-e^{2\pi\mathrm i k/n}|=n$ and permutation of conjugate pairs by multiplication by two. Finally $\operatorname{tr}(YY^{\mathsf T})=n$ so $\det(YY^{\mathsf T})^{1/2}\le(n/d)^{d/2}$. The resulting sharp value is $$V_{\mathrm{cyc}}(d)=\frac{1}{d!}
 \left(\frac nd\right)^{d/2}\frac{\sqrt n}{2\sin(\pi/n)}.                 \tag{3}$$ The standard trigonometric model has those Fourier rows and $YY^{\mathsf T}=(n/d)I$, hence attains equality. At equality the labeled Gram is necessarily $(n/d)$ times the orthogonal projector onto those same modes. Thus the maximizer is unique up to congruence.

# Vertexwise local maximality

We first need a fact about a positively weighted odd cycle. Let $B_{j,j+1}=b_j>0$, $B_{j+1,j}=-b_j$ cyclically. Suppose a real invariant two-plane $E$ for a nonzero eigenpair has all its ordered $2\times2$ minors positive up to a common sign after multiplying coordinate $j$ by $(-1)^j$. Then $E$ is the pair of least nonzero frequency magnitude.

Indeed represent an oriented basis of $E$ by a complex eigenvector $z$, $Bz=\mathrm itz$, with orientation chosen for the stated minors. Put $u_j=(-1)^jz_j$; $u_n=-u_0$. Positivity makes the lifted arguments of $u_0,\ldots,u_n$ strictly increasing through exactly $\pi$: fix the intermediate arguments in the open half-turn after $u_0$ and use the pairwise determinants. The real part of the eigenrecurrence times $\bar z_j$ shows that $b_j\operatorname{Re}(\bar z_jz_{j+1})$ is constant. It is nonzero for every eigenvector: with $y_j=\mathrm i^{-j}z_j$ the recurrence and boundary condition are $$b_j y_{j+1}+b_{j-1}y_{j-1}=ty_j,\qquad
 y_{j+n}=\mathrm i^{-n}y_j .$$ If the constant vanished, two consecutive $y$’s would lie in one real line in $\mathbb C$, forcing the entire solution into that line under the real recurrence, contrary to the nonreal multiplier $\mathrm i^{-n}=\pm\mathrm i$. Also every eigenvalue is simple: otherwise every initial pair $(y_0,y_1)\in\mathbb C^2$ would extend to an eigenvector, and the real period-transfer matrix would be $\mathrm i^{-n}I$. The matrix $\mathrm iB$ is Hermitian, so geometric simplicity suffices.

The adjacent $u$-dot products have the same nonzero sign, also at the seam. They start positive, since otherwise all $n$ positive gaps would exceed $\pi/2$ and could not sum to $\pi$. Deform the positive weights to $1$. Simplicity gives continuous eigenlines without crossings and the signs just proved cannot change. Thus the principal angle gaps vary continuously inside $(-\pi/2,\pi/2)$ and sum to $\pi$ throughout (the sum is always $\pi$ modulo $2\pi$). At uniform weights the eigenvector is a Fourier mode with consecutive $u$-ratio $-e^{2\pi\mathrm ik/n}$, hence its angle gap is $\pi/n$. This is $k=(n+1)/2$, one of the least nonzero pair. With no eigenvalue crossings the original plane was also the least pair.

Return to a cyclic $P$ with Property Z and let $M=YAY^{\mathsf T}$. By (1) this is nonsingular. The volume formula continues to hold in a neighborhood on the product of spheres: the nonzero ordered minors keep their signs and the combinatorial type. From $\mathrm d \log|\operatorname{Pf}M|=\tfrac12\operatorname{tr}(M^{-1}\mathrm d M)$, the gradient of $\log|\operatorname{Pf}M|$ in $Y$ is $M^{-1}YA$. The vertexwise stationary equations are $$M^{-1}YA=YD,\qquad D=\operatorname{diag}(\lambda_0,\ldots,\lambda_{n-1}).$$ Each $\lambda_j>0$: the fixed-sign Pfaffian is linear in an individual vertex by its matching expansion, and a negative radial coefficient would give a strict minimum at that vertex. A zero coefficient is impossible since column $j$ of $YA$ is a difference of distinct neighbors. Multiplying the equations by $Y^{\mathsf T}$ and by $\mathbf1$ gives $YDY^{\mathsf T}=I$, $YD\mathbf1=0$; in particular $\operatorname{tr}D=d$.

Set $X=YD^{1/2}$ and $B=D^{-1/2}AD^{-1/2}$. Then $XX^{\mathsf T}=I$, $XB=MX$, and the kernel of $B$ is spanned by $D^{1/2}\mathbf1$, orthogonal to the rows of $X$. Since $n=d+3$, the residual orthogonal space $E$ is an invariant two-plane for a nonzero eigenpair. The augmented matrix with rows $(\sqrt{\lambda_j})_j$ and $X$ is the homogeneous matrix with positive column scalings. Its ordered maximal minors all have the same sign. Complementary minors for its orthogonal two-plane multiply by $(-1)^{i+j}$, up to a common sign, when columns $i<j$ are omitted; hence $E$ satisfies the weighted-cycle condition. The rows of $X$ therefore span the leading $d$ singular space of $B$.

For any other unit-column matrix $Z$, $\operatorname{tr}(ZDZ^{\mathsf T})=\operatorname{tr}D=d$. Apply (2) to $W=ZD^{1/2}$ and this $B$ and use the arithmetic–geometric mean inequality. The bound is attained by $X$, whose rows are orthonormal and span the leading singular space. Thus $|\operatorname{Pf}(ZAZ^{\mathsf T})|\le|\operatorname{Pf}(YAY^{\mathsf T})|$, so by the cyclic volume identity $P$ is a global cyclic maximizer, identified by (3). Conversely the cyclic maximizer has Property Z by openness of its realization type. This answers both parts of Problem 1.

# Unrestricted maximizers

Let even $d\ge4$, and partition $d$ into three positive integers $k_1,k_2,k_3$ differing by at most one. Take the convex hull of unit regular simplices of these dimensions centered in orthogonal subspaces. It is noncyclic: the polar is a product and no proper face can contain all vertices of one factor, whereas a smallest factor has $\lfloor d/3\rfloor+1\le d/2$ vertices and a cyclic $d$-polytope is $d/2$-neighborly. Its $d!$-scaled volume is $$N=\prod_{i=1}^{3}\sqrt{k_i+1}\,(1+1/k_i)^{k_i/2}.$$ The cones over its facets have block determinants, one from each factor, so $N$ is the product of the scaled simplex volumes; the simplex formula follows from its edge Gram determinant.

Write $x=d/3$, $U=(x+1)^{3/2}(1+1/x)^{d/2}$. By (3), $$\frac{d! V_{\mathrm{cyc}}(d)}{U}=
 \frac{3\sqrt3}{2n\sin(\pi/n)}<\frac{1029}{1136}
 \qquad(n\ge7),$$ using $\sin t\ge t-t^3/6$, $3<\pi<\sqrt{10}$ and $\sqrt3<7/4$. Set $r_i=k_i-x$ and $C=x+1\ge7/3$. Balance gives $\sum r_i=0$, $\sum r_i^2\le2/3$, and $\prod r_i\ge-2/27$. Consequently $$\prod_i(k_i+1)/C^3\ge 1-\frac{1}{3C^2}-\frac{2}{27C^3}
 \ge \frac{320}{343}>\left(\frac{24}{25}\right)^2 .$$ For $f(t)=t\log(1+1/t)$, $f''(t)=-1/[t(t+1)^2]\ge-1/4$ on $[1,\infty)$. Taylor’s inequality and cancellation of the linear terms show $\sum_i f(k_i)-3f(x)\ge-1/12$. The exponential of half this difference is at least $23/24$, so $N/U>23/25>1029/1136$. This proves Problem 2 for every even $d\ge4$. For $d=2$ the literal statement has the elementary exception that every convex polygon is combinatorially cyclic. By the previously proved noncyclic classification in (Horváth and Lángi 2016, Theorem 3), the displayed three-simplex construction is the unrestricted maximizer, up to congruence.

# Dihedral symmetry and radius parameters

For even $d=2m$ and any $n\ge d+3$, all the realizations of Problem 3 are exactly $$P(r)=\operatorname{conv}
 \left\{\big(r_k\cos(2\pi kj/n),r_k\sin(2\pi kj/n)\big)_{k=1}^{m}
 :0\le j<n\right\},\quad r_k>0,\quad\sum_k r_k^2=1.                      \tag{4}$$ Indeed, the combinatorial automorphism group of an even-dimensional cyclic polytope is $D_n$ in the alternating labeling, and in odd dimension its order is four in the stated range (Kaibel and Waßmer 2003, Theorem 8.3). An isometry of a full-dimensional inscribed polytope fixes the unique center of its vertex sphere and acts faithfully on the face lattice. Thus in the even-dimensional situation all the combinatorial automorphisms are realized, including the cyclic shift. Its orthogonal action has no fixed subspace: all vertices of its single orbit would project to the same point in that subspace, contradicting full affine span. The vertex row space is consequently a $d$-dimensional real shift-invariant subspace orthogonal to the constant row.

For completeness, the ordered-minor condition forces this row space to be the first $m$ Fourier pairs. Any row-space sequence with nonzero entries has at most $d$ linear sign changes. Otherwise select $d+2$ increasing indices with alternating signs, and use the alternating cofactor dependence among their homogeneous columns. Applying the functional giving the chosen row would give strictly same-sign terms summing to zero. The real shift-invariant row space must consist of conjugate Fourier pairs: the constant is absent, and a lone alternating mode when $n$ is even is excluded by even dimension. A pair $\pm k$, $k<n/2$, supplies a generic phase cosine with $2k$ cyclic sign changes (the zeros are more widely spaced than the samples), hence at least $2k-1$ linear changes. This excludes $k>m$. This argument is the sign-change specialization of Karp’s positive Grassmannian fixed-point theorem (Karp 2019).

The circulant vertex Gram matrix has equal positive eigenvalues $\sigma_k,\sigma_{n-k}$ on each retained pair and zeros elsewhere. Putting $r_k^2=2\sigma_k/n$ yields (4) from the Gram, with the stated normalization since vertex norms equal $1$. Conversely all these choices are invertible block scalings of the standard model and hence cyclic; rotation and reversal act isometrically. Distinct ordered radii are noncongruent: a congruence induces a dihedral relabeling, which preserves the Gram, and the Fourier eigenvalues then determine the radii. Odd dimensions have no such realizations, and in dimension two there is only the regular case. Thus Problem 3 has a negative answer, already for $d=4,n=7$ with $r_1^2=3/4$, $r_2^2=1/4$.

# Related Work and corrections

The volume ratio of (4) to $C_{2m}(n)$ is $m^m\prod_k r_k^2$, by block scaling. It is $3/4$ in the example and strictly below $1$ off equal radii. The same scaling takes the unit ball to a smaller containing ellipsoid. At equal radii, centering and the isotropic frame operator give the unit ball as the Löwner ellipsoid by the standard contact condition (Horváth and Lángi 2016, Theorem 4). This locates the error in the checked preprint versions of (Horváth and Lángi 2016, Theorem 5): a unique fixed point forces the ellipsoid’s center, not spherical shape. The example obeys every stated cyclic chord-length equality. The parallel unweighted statement in the checked preprint version of (Lángi 2018, Theorem 3) also fails for these examples. Its spectral proof may keep the actual block radii, but it may not set them equal without changing similarity class. Another numerical correction is that (3) gives $\operatorname{vol}(C_6(9))=0.0205579997\ldots$, rather than the $0.01697\ldots$ reported in §5 of the manuscript. The comparison with the three-triangle construction still holds.

Lotter and Preiß (Lotter and Preiß 2025) give an earlier signed-volume formula via iterated integrals. Medgyes (Medgyes 2026) obtained a nonsharp upper bound of $2/5$ for the cyclic $d=4$ case and settled Problem 2 there; the sharp cyclic value, vertexwise local classification and all-even comparison above are separate results.

A subsequent preprint by Ye (2026, [first version](https://doi.org/10.5281/zenodo.25592120) posted 24 December and [version 1.1](https://doi.org/10.5281/zenodo.25640940) posted 25 December) gives the same sharp cyclic volume and global even-dimensional comparison using the cycle-Pfaffian compression. It treats arbitrary cyclic realizations without a symmetry assumption. The present note was added to the project repository on 22 December 2026. Ye explicitly leaves the one-vertex stationarity question open and does not address the separate dihedral-radius classification.

# AI Usage

OpenAI Dot developed the Pfaffian compression and weighted-cycle argument, the exact comparison with the three-simplex construction, and the Fourier classification and explicit counterexample. The proof is analytic.

# AI Reviewers

Two independent OpenAI reviewers checked the original questions, the oriented volume and weighted-cycle arguments, the comparison inequalities, and the dihedral classification and preprint corrections.





Horváth, Ákos G., and Zsolt Lángi. 2016. “Maximum Volume Polytopes Inscribed in the Unit Sphere.” *Monatshefte für Mathematik* 181: 341–54. <https://doi.org/10.1007/s00605-016-0949-2>.





Kaibel, Volker, and Arnold Waßmer. 2003. “Automorphism Groups of Cyclic Polytopes.”





Karp, Steven N. 2019. “Moment Curves and Cyclic Symmetry for Positive Grassmannians.” *Bulletin of the London Mathematical Society* 51: 900–916. <https://doi.org/10.1112/blms.12280>.





Lángi, Zsolt. 2018. “A Characterization of Affinely Regular Polygons.” *Aequationes Mathematicae* 92: 1037–49. <https://doi.org/10.1007/s00010-018-0541-z>.





Lotter, Felix, and Rosa Preiß. 2025. “Cyclic Polytopes Through the Lens of Iterated Integrals.” *Le Matematiche* 80 (1): 365–85. <https://doi.org/10.4418/2025.80.1.15>.





Medgyes, Csaba. 2026. “Inscribed $4$-Polytopes of Maximal Volume with Seven and Eight Vertices.”





Padrol, Arnau. 2013. “Many Neighborly Polytopes and Oriented Matroids.” *Discrete & Computational Geometry* 50: 865–902. <https://doi.org/10.1007/s00454-013-9544-7>.





Ye, Zi-Ning. 2026. “The Maximum Volume of an Inscribed Polytope with Three More Vertices than the Dimension.” Zenodo preprint, first version, 24 December 2026. <https://doi.org/10.5281/zenodo.25592120>.

Ye, Zi-Ning. 2026. “Maximum-Volume Inscribed Polytopes with $d+3$ Vertices in Even Dimension $d$.” Zenodo preprint, version 1.1, 25 December 2026. <https://doi.org/10.5281/zenodo.25640940>.
