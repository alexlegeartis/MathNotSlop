# Original question

Start Euclidean Brownian motion at a point of a matroid base polytope. Whenever it reaches the boundary of its current face, continue in the affine span of the smaller face, until a vertex is reached. The output is the basis corresponding to that vertex. Each inclusion marginal is the corresponding starting coordinate, by the bounded martingale property. Pemantle asked:

> “Is the Brownian sampler strong Rayleigh?” *[Pemantle, Problem 3, Alderbrook lectures (2015)](https://www2.math.upenn.edu/~pemantle/alderbrook150824.pdf#page=115) (Pemantle 2015)*

The question is repeated in the 2016 Minerva lecture (Pemantle 2016, slide 36). A law on subsets is strongly Rayleigh if its multiaffine generating polynomial has no zero when every variable has positive imaginary part. Its weaker Rayleigh property requires nonpositive pairwise correlations after every positive external field, that is, every reweighting by a product of positive factors for the elements included in the random set (Borcea, Brändén, and Liggett 2009, Definition 2.5 and Theorem 4.1).

# The symmetric Fano start

The Fano matroid has the seven nonzero vectors of $\mathbb F_2^3$ as elements, and its bases are the noncollinear triples. The base barycenter has every coordinate $3/7$ and lies in the relative interior, since it is a strictly positive average of all vertices. The group $\mathrm{GL}(3,2)$ acts by orthogonal coordinate permutations and fixes this start. Each Brownian stage and the transition to the next face commute with such permutations. As the group is transitive on bases, the sampler’s law is uniform.

On a fixed Fano line use the variable $x$, and off it use $y$. The counts of bases meeting the line in $0,1,2,3$ elements are $4,12,12,0$: the other six nonbases meet the line in one element. Thus the specialized unnormalized polynomial is $4y(y^2+3xy+3x^2)$. Take $y=1+i/4$ and $x=y(-1/2+i/(2\sqrt3))$. Both have positive imaginary part and give a zero. This supplies a counterexample but uses a base family which itself does not have the weak half-plane property (Brändén and González D’León 2010, Theorem 1.3).

# A counterexample on the uniform matroid



**Theorem 1**. *Let the Brownian sampler start on the hypersimplex $\{p\in[0,1]^4:\sum_i p_i=2\}$ at $(1-u,1-v,u,v)$, where $$u=\left(\tfrac12+\tfrac{\sqrt2}{8}\right)\epsilon,\qquad
  v=\left(\tfrac12-\tfrac{\sqrt2}{8}\right)\epsilon,\qquad
  0<\epsilon\le2^{-160}.$$ Its output on $U_{2,4}$ is not Rayleigh; after some positive external field the inclusion indicators of elements $1$ and $4$ are positively correlated.*



#### A rare opposite basis.

Write positions near the vertex $\{1,2\}$ as $p=(1-u,1-v,a,b)$, where $u+v=a+b$. The coordinates $$r=u+v=a+b,\qquad x=(u-v)/\sqrt2,\qquad y=(a-b)/\sqrt2$$ are orthonormal coordinates in the affine span. For $r<1/2$, the local region is the cone $|x|,|y|<r/\sqrt2$ truncated at $r=1/2$. Let $P_{ij}$ be the output probability of basis $\{i,j\}$. The function $q=P_{34}$ is at most the probability of reaching $r=1/2$ before a side of the cone, since hitting any side fixes a coordinate incompatibly with $\{3,4\}$. The function $$h=r^{9/4}-\tfrac34 r^{1/4}(x^2+y^2)$$ lies between $r^{9/4}/4$ and $r^{9/4}$ in the cone, and satisfies $$\Delta h=r^{1/4}\left(-\tfrac3{16}
                 +\tfrac9{64}\frac{x^2+y^2}{r^2}\right)\le0 .$$ Stopping the resulting supermartingale bounds the far-exit probability by $4(2r)^{9/4}\le20r^{9/4}$. One can first also stop at $r=\delta>0$, then let $\delta$ decrease to zero.

#### The four neighboring bases do not receive product weights.

Let $F=P_{23}$ and $g=ua/r$. On the four local facets $u=0,v=0,a=0,b=0$ the values of $F$ are respectively $0,a,0,u$. Indeed, the fixed coordinate either makes the target impossible or reduces its probability to a remaining inclusion or exclusion marginal. The function $g$ has the same facet values. In orthonormal coordinates, $$g=\frac r4+\frac{\sqrt2(x+y)}4+\frac{xy}{2r},
 \qquad \Delta g=\frac{xy}{r^3}.$$ Swapping $u,v$ or $a,b$ is a symmetry of the sampler. Using the marginal identities $P_{23}+P_{13}=a-q$ and $P_{23}+P_{24}=u-q$, the function $V=F-g+q/2$ is odd in $x$ and in $y$ separately. Thus it vanishes on the symmetry planes and the local facets.

The stated start is $r=\epsilon,\ x=y=\epsilon/4$. Stop the first Brownian stage at exit time $\tau$ from the region $x,y>0,\ r<1/2$ inside the cone. The exit representations of $F,q$ follow by restarting the sampler, and Itô’s formula gives $$V(p)=\mathbb E V(B_\tau)
       +\frac12\mathbb E\int_0^\tau \frac{x(B_t)y(B_t)}{r(B_t)^3}\,dt .$$ To justify the equality one can first also stop at $r=\delta$: the source is nonnegative, and $|V|\le3r$ near the tip by the marginal bounds $F\le u,\ q\le a$. Thus the extra boundary term vanishes on letting $\delta\downarrow0$. The only nonzero boundary contribution comes from $r=1/2$; its magnitude is at most $40\epsilon^{9/4}$ since $|V|\le2$. Up to exiting the ball of radius $\epsilon/16$ about the start, the integrand is at least $144/(4913\epsilon)$, and the mean exit time is $\epsilon^2/768$. This ball lies inside the stopped region. Consequently, using $q\le20\epsilon^{9/4}$, $$F-g\ \ge\ \epsilon/60000-50\epsilon^{9/4}.
  \tag{1}$$

#### A positive-field obstruction.

Put $A=P_{12}P_{34}$, $B=P_{13}P_{24}$, $C=P_{14}P_{23}$, and $f(z)=\sum_{i<j}P_{ij}z_i z_j$. Pairwise negative correlation under positive fields requires $\Delta_{ij}=\partial_i f\,\partial_j f-f\,\partial_{ij}f\ge0$ on the positive orthant. The mixed coefficient of $\Delta_{14}$ as a quadratic in $z_2,z_3$ is $A+B-C$, and the product of its two pure coefficients is $AB$. Nonnegativity on the positive orthant forces $C\le(\sqrt A+\sqrt B)^2$; the pair $(1,3)$ likewise forces $B\le(\sqrt A+\sqrt C)^2$. Hence Rayleigh would imply $|\sqrt C-\sqrt B|\le\sqrt A$.

The cross table $\left(\begin{smallmatrix}P_{23}&P_{24}\\ P_{13}&P_{14}\end{smallmatrix}\right)$ has sum $r-2q$, first-row sum $u-q$ and first-column sum $a-q$. Its determinant is $C-B$. Using the difference of square roots and the table marginals, Rayleigh would therefore give $$\left|F-\frac{(u-q)(a-q)}{r-2q}\right|
   =\frac{|C-B|}{r-2q}\le\sqrt q .$$ For $q\le r/4$ the product term differs from $ua/r$ by at most $9q$. Thus $|F-g|\le5\epsilon^{9/8}+180\epsilon^{9/4}$. Together with (1) this would force $1/60000\le5\cdot2^{-20}+230\cdot2^{-200}$, which is false. Moreover, the positive lower bound in (1) exceeds the $9q$ product error, so $C>B$. Thus it is specifically the pair $(1,4)$ whose positive-field inequality fails. This proves the theorem without asserting a failure of unweighted negative association.

# Related Work

Pemantle’s lectures (Pemantle 2015, 2016) credit Peres and Singh with negative association for the Brownian vertex sampler on matroid base polytopes. Huang, Pemantle and Poudvigne-Auboiron (Huang, Pemantle, and Poudvigne-Auboiron, n.d., 3) distinguish this sampler from other negatively dependent laws and list its strong Rayleigh status as unsettled. The Fano witness is consistent with the known half-plane support obstruction (Brändén and González D’León 2010). In contrast, the uniform basis law on $U_{2,4}$ is strongly Rayleigh by elementary symmetric polynomial stability (Borcea, Brändén, and Liggett 2009). The failure here is caused by the Brownian sampler’s weights, which are constrained by a cone exit probability and a nonharmonic product of the neighboring transfer marginals. This does not concern the separate Gaussian-threshold question answered by Alishahi, Barzegar and Zamani (Alishahi, Barzegar, and Zamani 2022, Corollary 3.10).

# AI Usage

OpenAI Dot developed the hypersimplex cone argument, the positive-field calculation and the symmetric Fano witness.

# AI Reviewers

An independent OpenAI research agent checked the Brownian stopping argument, the explicit starting scale, the Rayleigh discriminant and the original and related source statements. This is AI review, not Lean verification.





Alishahi, Kasra, Milad Barzegar, and Mohammadsadegh Zamani. 2022. “On Tail Triviality of Negatively Dependent Stochastic Processes.” arXiv:2203.03935v2. <https://arxiv.org/abs/2203.03935v2>.





Borcea, Julius, Petter Brändén, and Thomas M. Liggett. 2009. “Negative Dependence and the Geometry of Polynomials.” *Journal of the American Mathematical Society* 22: 521–67. <https://arxiv.org/abs/0707.2340>.





Brändén, Petter, and Rafael S. González D’León. 2010. “On the Half-Plane Property and the Tutte Group of a Matroid.” *Journal of Combinatorial Theory, Series B* 100: 485–92. <https://doi.org/10.1016/j.jctb.2010.04.001>.





Huang, Xiangying, Robin Pemantle, and Rémy Poudvigne-Auboiron. n.d. “Two Counterexamples in Strong Rayleigh Theory.” Author-hosted preprint. <https://www2.math.upenn.edu/~pemantle/papers/Preprints/two-counterexamples.pdf>.





Pemantle, Robin. 2015. “Negatively Dependent Boolean Variables: Concepts and Problems.” UW–MSR Summer Institute, Alderbrook, 24 August, slides. <https://www2.math.upenn.edu/~pemantle/alderbrook150824.pdf>.





———. 2016. “Applications: Random Trees, Determinantal Measures and Sampling.” Minerva Lectures at Columbia University, Lecture 4, slides. <https://www.math.columbia.edu/department/probability/seminar/pemantle-minerva-4.pdf>.




