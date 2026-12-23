# The original problem

Maksa and Volkmann (Maksa and Volkmann 2000) established a characterization of group homomorphisms into inner-product spaces and asked whether it extends to strictly convex normed spaces. Tabor (Tabor 2003) repeated the question in 2003. We use the original group formulation, not the corresponding inequality on arbitrary semigroups.



**Theorem 1**. *Let $G$ be any group and $E$ a strictly convex real or complex normed vector space, not necessarily complete. Suppose $f:G\to E$ satisfies $$\|f(xy)\|\ge\|f(x)+f(y)\|\qquad (x,y\in G).$$ Then $f(xy)=f(x)+f(y)$ for every $x,y$.*





*Proof.* Apply the inequality at the identity twice to get $f(e)=0$, and at $x,x^{-1}$ to get $f(x^{-1})=-f(x)$. Apply it to $(xy,y^{-1})$ and $(x^{-1},xy)$ to obtain $$\|f(xy)-f(y)\|\le\|f(x)\|,\qquad
 \|f(xy)-f(x)\|\le\|f(y)\|.$$ Consequently $\ell(x)=\|f(x)\|$ is a symmetric subadditive pseudolength. We have $\ell(x^2)\ge2\ell(x)$ by the hypothesis, and the reverse inequality by subadditivity. Strict convexity and equality of norms in the triangle inequality then give $f(x^2)=2f(x)$. Induct on powers of two and consider the path $f(e),f(x),\ldots,f(x^{2^k})$. Each increment has norm at most $\ell(x)$ and the endpoint lies at distance $2^k\ell(x)$. If $\ell(x)>0$, equality and strict convexity force every increment to equal $f(x)$; the zero case is immediate. Thus $f(x^n)=nf(x)$ for every integer $n$.

The main theorem of D. H. J. Polymath (D. H. J. Polymath 2018, Theorem 1.2) states that every homogeneous pseudolength on a group is realized by a homomorphism $\psi:G\to B$ into a real Banach space, with $\|\psi(x)\|=\ell(x)$. We have verified its hypotheses. The difference inequality gives $\|f(x)-f(y)\|\le\ell(xy^{-1})$, so $f$ factors well-definedly through the additive subgroup $\psi(G)$, norm preserving and $1$-Lipschitz, with integer homogeneity and oddness.

Fix arbitrary $x,y\in G$ and let $V$ be the finite-dimensional real span of $\psi(x),\psi(y)\in B$. Restrict the factored map to the integer span of these two vectors, then extend by rational homogeneity to their rational span (multiply by a common denominator to check well-definedness). It remains norm preserving and $1$-Lipschitz. By continuity it extends to $F:V\to\overline E$, the Banach completion, norm preserving, odd and real homogeneous. We do not assume that the completion is strictly convex.

At a nonzero $v\in V$ where its norm is differentiable, choose a real norm-one functional $\varphi_v$ on $\overline E$ with $\varphi_v(F(v))=\|v\|$. For complex $E$ use its underlying real normed space. If $D_v$ is the derivative of the norm at $v$, then for each $z\in V$, $$n\|v\|\mp\varphi_v(F(z))
 =\varphi_v(nF(v)\mp F(z))
 \le\|nv\mp z\|
 =n\|v\|\mp D_v(z)+o(1).$$ Here the first inequality uses the Lipschitz bound and oddness of $F$, as well as the norm of the functional. Both signs and $n\to\infty$ give $\varphi_v(F(z))=D_v(z)$.

For $a,b\in V$ with $d=a-b\ne0$, choose differentiability points $v_j\to d$; such points are dense by finite-dimensional convex differentiability. Since $D_{v_j}$ has dual norm one and $D_{v_j}(v_j)=\|v_j\|$, $$\|F(a)-F(b)\|\ge D_{v_j}(d)
 \ge\|v_j\|-\|v_j-d\|\longrightarrow\|d\|.$$ The reverse inequality is Lipschitz continuity. Hence $F$ is an isometry. The rational midpoint of $\psi(x),\psi(y)$ has image in the original space $E$, as do the endpoints. Strict convexity of $E$ gives uniqueness of the midpoint at equal half-distances, and rational homogeneity now implies $f(xy)=f(x)+f(y)$. ◻



# Scope and prior work

The nonabelian reduction is the established homogeneous length theorem (D. H. J. Polymath 2018); the finite-dimensional norming-functional argument supplies the remaining additivity step. Norm differentiability and Hahn–Banach are classical. Neither a new group length theorem nor a semigroup extension is claimed. Targeted searches of later works of the original authors, the exact DOI, related functional equations and Left to Solve found no exact later resolution, but priority is not absolute.

# AI Usage

An OpenAI research agent identified the historical question and developed the reduction to homogeneous pseudolength and the norming-functional rigidity argument. OpenAI Dot prepared the note.

# AI Reviewers

A separate coordinating OpenAI Dot agent checked the original group hypotheses, factorization, rational extension, norm differentiability and strict midpoint argument. Mathematical pass. No human or Lean verification claimed.





D. H. J. Polymath. 2018. “Homogeneous Length Functions on Groups.” *Algebra & Number Theory* 12 (7). <https://arxiv.org/abs/1801.03908>.





Maksa, Gyula, and Peter Volkmann. 2000. “Characterization of Group Homomorphisms Having Values in an Inner Product Space.” *Publicationes Mathematicae Debrecen* 56 (1-2): 197–200. <https://doi.org/10.5486/PMD/2000/2236>.





Tabor, Jacek. 2003. “Stability of the Fischer–Muszély Functional Equation.” *Publicationes Mathematicae Debrecen* 62: 205–11. <https://doi.org/10.5486/PMD/2003/2725>.




