# Original question

In the section *$\mathbb N$-rational power series* of his February 2023 Brandeis seminar (Gessel 2023, slide 25), Gessel asks:

> Is it possible to prove that $$A(x,y,z)=\frac{1}{1-2(x+y+z)+3(xy+xz+yz)}$$ is not $\mathbb N$-rational?

Here $\mathbb N$-rational series are formed from $0,1$ and the variables by addition, multiplication, and $g\mapsto (1-g)^{-1}$ for series $g$ with zero constant term. Equivalently, they are finite walk generating series with nonnegative integer weights.



**Lemma 1** (Simple-factor obstruction). *Suppose a multivariate series $H$ has a finite walk model with nonnegative real weights. Let $Q$ be an irreducible factor over $\mathbb R$ of its reduced denominator. If $\mathbf w$ has strictly positive coordinates and $H(t\mathbf w)$ converges for $0\le t<R$, then $Q(t\mathbf w)$ cannot have a zero of multiplicity greater than one at $R$.*





*Proof.* The transfer-matrix construction, recalled in (Gessel 2003), writes a finite walk series as $$H(\mathbf x)=u^{\mathsf T}(I-M(\mathbf x))^{-1}v,$$ where $u,v$ and the coefficients of $M$ are nonnegative, and every transition monomial has positive total degree. Replace a transition monomial of degree $k$ by a path of $k$ single-letter transitions with private internal vertices; put its coefficient on one of the transitions. Thus $M$ can be taken linear in the variables. Delete all vertices on no walk from a positive initial weight to a positive final weight.

In a topological ordering of the strongly connected components, $M$ has block triangular form with diagonal blocks $M_j$. The reduced denominator divides $\det(I-M)$. Unique factorization therefore puts $Q$ in $\det(I-M_j)$ for at least one $j$.

Write $D=M_j(\mathbf w)$. For $0<t<R$, the entries of $\sum_{k\ge0}(tD)^k$ all converge. Indeed, for each entry, fix a positive-weight entrance path to its start and an exit path from its end. Appending these fixed paths embeds its walks into the walks counted by $H(t\mathbf w)$ and multiplies their weights by one strictly positive constant. The spectral radius of $tD$ is thus less than one, and that of $RD$ is at most one by continuity. If $Q(R\mathbf w)=0$, then $1$ is an eigenvalue of $RD$ and must be its Perron eigenvalue. The block is irreducible (a zero singleton cannot contribute a zero of the determinant), so this eigenvalue is algebraically simple. It follows that $\det(I-tD)$ has only a simple zero at $R$. But $Q(t\mathbf w)$ divides $\det(I-tD)$, which proves the claim. ◻





**Theorem 1**. *For every $d\ge3$ the normalized Szegő series $$F_d(\mathbf x)=Q_d(\mathbf x)^{-1},\qquad
 Q_d(\mathbf x)=\frac1d\sum_{i=1}^{d}
                   \prod_{j\ne i}(1-dx_j),$$ has no finite walk model with nonnegative real weights. In particular, $F_3=A$ is not $\mathbb N$-rational.*





*Proof.* The multiaffine polynomial $Q_d$ has constant coefficient $1$, singleton coefficients $-(d-1)$, and squarefree pair coefficients $d(d-2)$. In any nontrivial factorization the factors would use disjoint sets of variables, since degree in each individual variable adds in a product. Normalize their constants to one, and choose variables from two nonconstant factors. The coefficient of their product would have to be $(d-1)^2$, which differs from $d(d-2)$ by one. Thus $Q_d$ is irreducible. But $Q_d(t,\dots,t)=(1-dt)^{d-1}$, whose reciprocal has radius $1/d$. The lemma excludes the zero of order $d-1$ there. ◻



For $d=2$, $F_d=(1-x_1-x_2)^{-1}$ has a one-state model. Gessel also displayed the companion series $$B=\frac{1}{1-x-y-z+4xyz},\qquad
 C=\frac{1}{1-x-y-xz-yz+4xyz}.$$ Neither is $\mathbb N$-rational. Indeed, his identities (Gessel 2003) $$A=\frac{B(x/(1-x),y/(1-y),z/(1-z))}
         {(1-x)(1-y)(1-z)},\qquad
 B=\frac{C(x,y,z/(1-z))}{1-z}$$ would transfer an $\mathbb N$-rational expression from $C$ to $B$ and from $B$ to $A$. Substituting $\mathbb N$-rational series with zero constant term preserves the class, as follows directly by applying the substitution to each step of the expression.

# Related work and scope

The coefficient positivity is classical. Straub (Straub 2008, sec. 3) gives an elementary proof for $A$, discusses the higher-dimensional Szegő family, and connects $A$ to $B$. Gessel’s 2003 slides (Gessel 2003) already displayed all three series and credited the coefficient formula for $C$ to Ismail and Tamhankar (Ismail and Tamhankar 1979). The contribution here is the finite nonnegative model obstruction, not coefficient positivity. It does not rule out combinatorial interpretations that are not finite walk models.

# AI Usage

OpenAI Dot found the irreducible-denominator obstruction by combining the block decomposition of a finite nonnegative transfer matrix with a positive radial specialization and Perron simplicity. It derived the normalized all-dimension extension and checked the historical coefficient-positivity and transfer-matrix sources.

# AI Reviewers

A separate OpenAI research agent checked the exact question, the trimmed walk realization and strongly connected block argument, the multiaffine factorization test, and the companion substitutions.





Gessel, Ira M. 2003. “Rational Functions with Nonnegative Integer Coefficients.” <https://people.brandeis.edu/~gessel/homepage/slides/nonneg.pdf>.





———. 2023. “Problems in Enumerative Combinatorics.” <https://people.brandeis.edu/~gessel/homepage/slides/Enum%20comb%20probs%20slides.pdf#page=25>.





Ismail, Mourad E. H., and M. V. Tamhankar. 1979. “A Combinatorial Approach to Some Positivity Problems.” *SIAM Journal on Mathematical Analysis* 10 (3): 478–85. <https://doi.org/10.1137/0510045>.





Straub, Armin. 2008. “Positivity of Szegő’s Rational Function.” *Advances in Applied Mathematics* 41 (2): 255–64. <https://doi.org/10.1016/j.aam.2007.10.001>.




