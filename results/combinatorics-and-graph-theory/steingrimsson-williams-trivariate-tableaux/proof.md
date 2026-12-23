# The question and formula

A permutation tableau of expanse $n$ and $k$ rows is a Ferrers shape in a $k\times(n-k)$ rectangle, filled with zeros and ones. Each column contains a one, and no zero has both a one above it in its column and a one to its left in its row. Empty bottom rows are permitted. Weight each zero by $p$, each one by $q$, and each cell outside the shape by $r$. Write $D_{k,n}(p,q,r)$ for the sum of weights. Steingrímsson and Williams (Steingrímsson and Williams 2005, sec. 7(1)) asked for an explicit expression for this polynomial; the question remains in the journal version (Steingrímsson and Williams 2007, sec. 7(1)).



**Theorem 1**. *For $k\ge1$ put $z=q/p$, $b_h=z+\cdots+z^h$ (with $b_0=0$), and $$a_i=p^i r^{k-i},\qquad \mu_{i,h}=a_i b_h
 \quad(1\le h\le i\le k).$$ Set $g_h(u)=u((1-z)u-1)^{h-1}$, and let $M$ multiply by $u$. Define $R_i=R_i(w)$ by $$R_i g_h=\sum_{\ell=1}^{h}
 \frac{(w a_i)^{h-\ell}\prod_{j=\ell}^{h-1} b_j}
      {\prod_{j=\ell}^{h}(1-w\mu_{i,j})}\,g_\ell.$$ Then the full ordinary generating function is $$H_k(w):=\sum_{m\ge0} D_{k,k+m}(p,q,r)w^m
       =\bigl(R_k M R_{k-1}\cdots M R_1 g_1\bigr)(1).$$ The reduced denominator over $\mathbb Q(p,q,r)$ is exactly $$\prod_{i=1}^{k}\prod_{h=1}^{i}(1-w\mu_{i,h}),$$ and the numerator has degree at most $k(k-1)/2$. In particular the coefficients are a finite sum of powers: $$D_{k,k+m}=\sum_{i=1}^k\sum_{h=1}^i c_{i,h}\mu_{i,h}^{\,m},
 \qquad
 c_{i,h}=\left.(1-w\mu_{i,h})H_k(w)\right|_{w=1/\mu_{i,h}}.$$ All $c_{i,h}$ are nonzero as rational functions. At exceptional specializations the coefficients are interpreted by polynomial continuation. At $k=0$ only the empty tableau contributes.*



# Column operator and bidiagonal form

Read the Ferrers boundary from northeast to southwest. A row step introduces a row below the existing rows; a column step fills the next column to the left. At height $i$, call a row active if no processed column has a zero under a one there. Such a zero forces all farther-left entries in that row to be zero. The new row starts active.

Among $h$ active rows choose the topmost one of the new column. Let $\ell$ be the number of active rows beneath it, and choose $d$ of those $\ell$ as new zeros under a one. All remaining active rows beneath it are ones and all other entries are zeros. Hence $h$ becomes $h-d$, and the column contribution is $$r^{k-i}\sum_{\ell=d}^{h-1}\binom{\ell}{d}\,
                  p^{i-1-\ell+d}q^{1+\ell-d}.$$ The order of the active rows suffices for this choice, so their positions need not be retained. The rule generates every valid filling exactly once. This is the original right-to-left path perspective (Steingrímsson and Williams 2007, after Proposition 28); the same normalized one-column coefficients already occur in the derivative matrix of Corteel–Williams (Corteel and Williams 2007, sec. 2 and Theorem 3.1), as $z$ times their matrix $E_1$ at $\alpha=\beta=1$ and parameter $z$.

Separate the factor $a_i$ and use the auxiliary monomial $u^h$ to record activity. The remaining column operator is $$T(u^h)=z\sum_{\ell=0}^{h-1}u^{h-\ell}(zu+1)^\ell
       =zu\,\frac{u^h-(zu+1)^h}{(1-z)u-1}.$$ Thus $T f(u)=zu(f(u)-f(zu+1))/((1-z)u-1)$. The linear expression $y=(1-z)u-1$ becomes $zy$ under $u\mapsto zu+1$, and substituting $g_h=u y^{h-1}$ gives $$T g_h=b_h g_h+b_{h-1}g_{h-1},\qquad
 M g_h=(g_h+g_{h+1})/(1-z),$$ where the lowering term is omitted at $h=1$. At height $i$ any number of columns inserts $(I-wa_iT)^{-1}=R_i$; the formula for $R_i$ is the bidiagonal inverse. Starting just after the first row at $g_1=u$, insert each subsequent row with $M$ and finish by setting $u=1$ to sum over final activity. This proves the formula. Clearing the $i$ possible factors at stage $i$ leaves entries of degree at most $i-1$ in $w$, proving the numerator bound and properness. The original polynomial column rule also covers the exceptional parameter values without division.

# No pole cancels

Over the rational function field the $\mu_{i,h}$ are distinct. To show that each candidate pole survives, set $p=1$ and $0<z=q<1$. Fix $(i,h)$ and let $T_i$ be the restriction at height $i$. Normalize the right $b_h$-eigenvector $v$ to have $g_h$ coefficient $1$ and support $\{g_1,\ldots,g_h\}$. Normalize the left eigenfunctional $L$ by $L(g_h)=1$. Then $L(g_j)=0$ for $j<h$ and $$L(g_j)=\prod_{a=h}^{j-1}\frac{b_a}{b_h-b_{a+1}}
       \sim (-1)^{j-h} z^{-h(j-h)}\qquad(z\downarrow0,\ j>h).$$ The stage-$i$ pole projector is $vL$.

Now let $r\to\infty$ at $w=(r^{k-i}b_h)^{-1}$. At this value the factor $(1-w\mu_{i,h})R_i$ is interpreted as its limit at the pole, namely $vL$; all later $R_j$ tend to the identity. For each earlier $j<i$, dividing $R_j$ by $-b_h r^{j-i}$ gives a limit $T_j^{-1}$. Therefore the removed-pole value, after division by the product of these earlier nonzero scalars, tends to $$(M^{k-i}v)(1)\, L(Q_i),\qquad
 Q_1=g_1,\quad Q_{j+1}=M T_j^{-1}Q_j.$$ The first factor is positive. In the $u$-monomial basis the matrix of $T$ is triangular with nonnegative entries and strictly increasing diagonal $b_j$. A degree-$h$ right eigenvector with positive leading coefficient has nonnegative lower coefficients by back substitution. The leading coefficient of $v$ is $(1-z)^{h-1}>0$.

In the $g$-basis the matrices $T_j/z$ tend to invertible bidiagonal matrices and $M$ is bounded as $z\downarrow0$. Thus all coefficients of $Q_i$ are $O(z^{-(i-1)})$. The coefficient of $g_i$ is exactly $$(1-z)^{-(i-1)}\prod_{j<i}b_j^{-1}\sim z^{-(i-1)}.$$ It feeds the largest power in $L(Q_i)$: for $h<i$ its contribution dominates all surviving lower indices by at least one factor $z^{-h}$, and for $h=i$ all lower indices vanish. So $L(Q_i)\ne0$ for sufficiently small positive $z$. Fix such a $z$ and take $r$ sufficiently large; the removed-pole value is nonzero. This proves that its rational-function residue is not identically zero. Applying this to every $(i,h)$ establishes the claimed least denominator and the finite power formula by partial fractions.

The explicit all-$k$ generating function and denominator concern the simultaneous weight for zeros, ones and cells outside the shape. They do not replace the earlier fixed-shape Matrix Ansatz or the known univariate specializations, which already include classical $q$-Eulerian results (Steingrímsson and Williams 2007, sec. 6).

# AI Usage

OpenAI Dot located the original problem, derived the bidiagonal formula and least-denominator proof, compared the earlier column operators, and checked the formulas against exact enumerations and the published small-row examples.

# AI Reviewers

A separate OpenAI Dot review independently checked the primary problem, column rule, basis change and residue noncancellation, including the two successive parameter limits. No proof assistant verification is claimed.





Corteel, Sylvie, and Lauren K. Williams. 2007. “Tableaux Combinatorics for the Asymmetric Exclusion Process.” *Advances in Applied Mathematics* 39 (3): 293–310. <https://doi.org/10.1016/j.aam.2006.08.002>.





Steingrímsson, Einar, and Lauren K. Williams. 2005. “Permutation Tableaux and Permutation Patterns.” <https://arxiv.org/pdf/math/0507149v1#page=20>.





———. 2007. “Permutation Tableaux and Permutation Patterns.” *Journal of Combinatorial Theory, Series A* 114 (2): 211–34. <https://doi.org/10.1016/j.jcta.2006.04.001>.




