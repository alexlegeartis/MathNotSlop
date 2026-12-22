# Original question

Propp (Propp 1999, sec. 5, Problem 27, p. 282) asks for $\det(KK^*)$ for an Aztec rectangle or for a fool’s diamond, where $K$ is the Kasteleyn–Percus matrix. Propp credits Matt Blum with formulas for ordinary rectangles of widths 1, 2 and 3. His tabulated fool’s-diamond values were recorded as OEIS A071102, where Manyama later conjectured products for both parities of the order (Manyama 2021). We will distinguish the determinant from its positive square root, which is the sequence actually listed.

In both graphs we put the smaller bipartition class in the rows of $K$. Use unit-modulus entries with alternating edge ratio $-1$ around each bounded square face. The determinant is independent of this choice: the quotient of two such choices has alternating ratio $1$ around every face, hence around every cycle by canceling the interior edges. Set row and column factors of unit modulus along a spanning tree to realize this quotient on its edges; each remaining edge is determined by its fundamental cycle. The resulting Gram matrices differ by unitary conjugation.

# 1. Fool’s diamonds

Let $D_n$ have vertices $(x,y)\in\mathbb Z^2$ with $|x|+|y|\le n-1$, joined at unit distance. Assign $1$ to horizontal edges and $\mathrm i$ to vertical edges. The alternating ratio on a square is $-1$. In the coordinates $u=x+y,\ v=x-y$, the region is $[-(n-1),n-1]^2$ with $u,v$ of the same parity. The smaller class has $n-1$ values in each coordinate, equally spaced by two; the larger has $n$ in each coordinate.

Let $A_s$ denote the path adjacency matrix of size $s$. Every smaller-class vertex has four neighbors. Two row vertices at displacement $(\pm2,0)$ or $(0,\pm2)$ in $(u,v)$ have two common neighbors, with conjugate products of edge entries $\mathrm i,-\mathrm i$. At displacement $(\pm2,\pm2)$ they have one common neighbor on parallel physical edges and contribute $1$. All other off-diagonal entries vanish. Consequently $$KK^*=4I+A_{n-1}\otimes A_{n-1},\qquad
 \det(KK^*)=
 4^{(n-1)^2}\prod_{j,k=1}^{n-1}
 \left(1+\cos\frac{\pi j}{n}\cos\frac{\pi k}{n}\right).$$ Here the path eigenvalues follow from the sine basis; $n=1$ gives the empty determinant, equal to one.

Pair $j$ with $n-j$ in each coordinate. Every block of four nonzero cosine pairs contributes $(1-\cos^2(\pi j/n)\cos^2(\pi k/n))^2$; a zero cosine gives a factor one. Thus the positive square roots at $n=2r+1$ and $n=2r$ respectively are $$4^{2r^2}\prod_{j,k=1}^r
 \left(1-\cos^2\frac{\pi j}{2r+1}\cos^2\frac{\pi k}{2r+1}\right),
\quad
 2\,4^{2r(r-1)}\prod_{j,k=1}^{r-1}
 \left(1-\cos^2\frac{\pi j}{2r}\cos^2\frac{\pi k}{2r}\right).$$ These are the two Manyama products. The distinction from a determinant matters already at $n=2$: the graph is a four-leaf star and $KK^*=[4]$, whereas the listed term is $2$.

# 2. Ordinary Aztec rectangles

Assume $1\le m\le n$, interchanging the dimensions if needed. Use the squares $x+y$ odd of $0\le x\le2m,\ 0\le y\le2n$, joined across corners $|\Delta x|=|\Delta y|=1$, as in the usual Aztec rectangle convention (Ciucu 2026). Take rows $(2i-1,2j)$ with $1\le i\le m,\ 0\le j\le n$. The remaining class has $(m+1)n$ vertices. Assign $1$ to edges with $\Delta x=\Delta y$, and $\mathrm i$ to the others. Write $C_m$ for the matrix with upper nearest-neighbor diagonal $1$ and lower nearest-neighbor diagonal $-1$. In the $y$-layers, the Gram matrix has diagonal blocks $$2I-\mathrm iC_m,\quad 4I,\ \ldots,\ 4I,\quad
 2I+\mathrm iC_m$$ and off-diagonal blocks $A_m$ between consecutive layers. The diagonal counts are vertex degrees. With horizontal displacement two in the checkerboard coordinates, the two possible shared neighbors cancel in an interior layer; at a boundary only one exists and contributes $-\mathrm i$ or $\mathrm i$ in the upper diagonal. With vertical displacement two and zero horizontal displacement both shared neighbors exist and cancel. A displacement of two in each coordinate gives a single contribution $1$. This verifies the block formula.

For $1\le j\le m$, put $$\lambda_j=2\cos\frac{\pi j}{m+1},\qquad
 v_j=\sqrt{\frac{2}{m+1}}\sin\frac{\pi j}{m+1}.$$ The eigenvalues and the first entries of the normalized sine eigenvectors of $A_m$ are $\lambda_j$ and $v_j$, respectively. Let $h=n-1$ and put $$d_h(z)=\sum_{b=0}^{\lfloor h/2\rfloor}
   (-1)^b\binom{h-b}{b}\,4^{h-2b}z^{2b}.$$ Set $$\alpha_j=2-\lambda_j^2d_{h-1}(\lambda_j)/d_h(\lambda_j),
 \qquad
 \beta_j=-(-\lambda_j)^n/d_h(\lambda_j)$$ for $h\ge1$; for $h=0$ set $\alpha_j=2,\ \beta_j=\lambda_j$. Write $p_j=\alpha_j+\beta_j$, $q_j=\alpha_j-\beta_j$, and let $E,O$ be the even and odd index sets in $\{1,\ldots,m\}$. For opposite-parity subsets $U,V$ of equal cardinality define $$\begin{aligned}
 B(U,V)&=16^{|U|}\prod_{u\in U}v_u^2\prod_{b\in V}v_b^2\,
 \frac{\prod_{u<u'\in U}(\lambda_u-\lambda_{u'})^2
       \prod_{b<b'\in V}(\lambda_b-\lambda_{b'})^2}
      {\prod_{u\in U,b\in V}(\lambda_u-\lambda_b)^2},\\
 S(E,O)&=\sum_{\substack{U\subseteq E,\ V\subseteq O\\|U|=|V|}}
 \frac{(-1)^{|U|} B(U,V)}{\prod_{u\in U}p_u\prod_{b\in V}q_b}.
\end{aligned}$$ Empty products equal $1$. Define $S(O,E)$ by exchanging the sets while keeping $p$ on the first subset and $q$ on the second. The determinant is $$\det(KK^*)=\left(\prod_{j=1}^m d_h(\lambda_j)p_jq_j\right)
 S(E,O)S(O,E).$$

To prove this evaluation, diagonalize $A_m$ in the sine basis and eliminate the $h$ interior layers. In mode $j$ their determinant is $d_h(\lambda_j)$, from the tridiagonal recurrence $d_k=4d_{k-1}-z^2d_{k-2}$, $d_0=1,d_1=4$. The inverse entries at an endpoint and between endpoints are $d_{h-1}/d_h$ and $(-z)^{h-1}/d_h$, by cofactors, so the end Schur blocks have diagonals $\alpha_j$ and off-end entries $\beta_j$. The extra skew terms at the ends remain $\mp\mathrm i\widehat C_m$, where the hat denotes the sine-basis change. The normalized sum and difference of the two ends gives diagonal blocks $\operatorname{diag}(p),\operatorname{diag}(q)$ and the sole cross block $-\mathrm i\widehat C_m$. The numbers $p_j,q_j$ are positive: they are the end Schur eigenvalues in the real scalar mode chain with endpoint diagonal $2$, interior diagonal $4$ and $|\lambda_j|<2$, which is positive definite by strict diagonal dominance.

Apply the second Schur complement, expand the principal minors of $I-M$, and apply Cauchy–Binet to the resulting weighted Gram minors. A term for equal-size row and column subsets $U,V$ has sign $(-1)^{|U|}$ and magnitude $$\frac{|\det(\widehat C_m)_{U,V}|^2}{\prod_{u\in U}p_u\prod_{b\in V}q_b}.$$ If $T$ is the upper-diagonal unilateral shift, $A_m=T+T^\top,\ C_m=T-T^\top$, and $[A_m,C_m]=2(e_me_m^\top-e_1e_1^\top)$. The last entry of sine eigenvector $j$ is $(-1)^{j+1}v_j$. Therefore for $j\ne k$, $$(\widehat C_m)_{jk}=
 \frac{2\big((-1)^{j+k}-1\big)v_jv_k}{\lambda_j-\lambda_k},
 \qquad (\widehat C_m)_{jj}=0.$$ Only opposite-parity pairs couple. A minor vanishes unless both opposite-parity counts match; otherwise its squared determinant is the product of the two squared opposite-parity minors. The Cauchy determinant identity evaluates each as $B$ for its subsets. The sum thus factors into $S(E,O)S(O,E)$, giving the formula.

# Related Work

Propp credits Blum for ordinary rectangles of widths up to three. Manyama conjectured the parity products for A071102. The formulas above hold for all widths and both diamond parities; recent Aztec window results (Ciucu 2026) concern different matching counts.

# AI Usage

An OpenAI research agent found the two Gram-matrix descriptions, the path factorization and square-root correction for fool’s diamonds, and the end-layer Schur and Cauchy calculation for ordinary rectangles.

# AI Reviewers

An independent OpenAI reviewer checked the diamond normalization, both parity products, and the ordinary-rectangle Schur and Cauchy formulas, including independent exact small-board Gram checks. These checks are not used as proof steps. No formal proof checker was used.





Ciucu, Mihai. 2026. “Round Aztec Windows, a Dual of the Aztec Diamond Theorem and a Curious Symmetry of the Correlation of Diagonal Slits.” *Advances in Applied Mathematics*. <https://www.sciencedirect.com/science/article/abs/pii/S0196885826000217>.





Manyama, Seiichi. 2021. “Conjectured Formulas for Sequence A071102.” <https://oeis.org/A071102>.





Propp, James. 1999. “Enumeration of Matchings: Problems and Progress.” In *New Perspectives in Geometric Combinatorics*, 38:255–92. MSRI Publications. <https://faculty.uml.edu/jpropp/matchings.pdf#page=28>.




