# The question

Forti (Forti 2009, 144, Problem 1) considers finite real linear-form equations in an arbitrary function $f:\mathbb R\to\mathbb R$, with nonzero sums of the outer coefficients. For two equations with the same exact solutions, he asks: “When the stability of one implies the stability of the other?”

# Uniform comparison

There are positive finite $C_{12},C_{21}$, depending only on the two equations, such that for every $f$ $$\Delta_1(f)\le C_{12}\Delta_2(f),\qquad
 \Delta_2(f)\le C_{21}\Delta_1(f),
 \qquad
 \Delta_i(f)=\sup_{\mathbf x}|E_i f(\mathbf x)|.$$ This holds even with both nonzero-sum restrictions dropped and if only inclusion of solution sets is assumed in the corresponding one-sided direction. The defects are allowed $+\infty$.

Let $V=\mathbb R^{(\mathbb R)}$ be the free real vector space with basis $e_x$ for $x\in\mathbb R$. For each equation $i$ and its real tuple $\mathbf x$, let $r_i(\mathbf x)=\sum_\ell a_{i,\ell}e_{L_{i,\ell}(\mathbf x)}$ be its finite row, where $L_{i,\ell}$ are the prescribed real linear forms. Every function $f:\mathbb R\to\mathbb R$ is exactly one linear functional on $V$ by evaluation on the basis. Thus the solution set is the annihilator of $R_i=\operatorname{span}_{\mathbb R}\{r_i(\mathbf x)\}$ in the full algebraic dual. Equal solution sets give $R_1=R_2$: otherwise choose a linear functional separating a vector from the other span by extending a basis of that span. In particular every single row of the second equation is a finite linear combination of rows of the first, but a further step is needed to bound the same coefficients for all rows.

Let $F$ be the subfield generated over $\mathbb Q$ by all inner-form coefficients of both equations. It is countable. If the second equation uses $m$ variables, choose $t_1,\ldots,t_m\in\mathbb R$ linearly independent over $F$, possible since no finite-dimensional space over a countable field is uncountable. Fix once and for all a finite representation $r_2(\mathbf t)=\sum_{j=1}^N c_j r_1(\mathbf y_j)$. For an arbitrary target tuple $\mathbf x\in\mathbb R^m$, take the finite-dimensional $F$-span $U$ of all the $t_i$ and coordinates of the finitely many $\mathbf y_j$. Extend $t_i\mapsto x_i$ to an $F$-linear map $\phi:U\to\mathbb R$, by extending the independent list to a basis of $U$. Every basis label in the row identity belongs to $U$. Apply the real-linear map $e_u\mapsto e_{\phi(u)}$ defined on their free vector space. Because $\phi$ commutes with the inner linear forms, the resulting identity is $$r_2(\mathbf x)=\sum_{j=1}^N c_j r_1(\phi\mathbf y_j).$$ Evaluation by $f$ and the triangle inequality give $\Delta_2(f)\le(\sum_j|c_j|)\Delta_1(f)$, with constant enlarged to be positive if needed. Exchange the equations for the reverse bound. Conversely either uniform estimate implies the corresponding inclusion of exact kernels by taking zero defect. Thus equality of solution spaces is exactly equivalent to mutual boundedness of the uniform defect seminorms for this class.

If one equation is uniformly Hyers–Ulam stable with a modulus $\omega(\delta)\to0$, the other is stable with a modulus $\omega(C\delta)$ by the appropriate residual comparison and the equal exact solution space. No other hypothesis is needed. The same row proof gives simultaneous residual bounds for normed real vector-valued unknowns, given scalar solution equivalence; the exact vector-valued kernels also agree. No claim that scalar stability alone implies vector stability, or that optimal constants are equal.

The same proof allows affine inner forms: adjoin their constants to $F$, choose $1,t_1,\ldots,t_m$ linearly independent over $F$, and impose $\phi(1)=1$. This extension is not needed for the original question. We do not address unbounded input-dependent error controls or equivalence restricted to a proper class of functions.

# Related Work

Alimohammady and Sadeghi (Alimohammady and Sadeghi 2012) discuss Forti’s question. Their common-stability theorem assumes simultaneous approximate satisfaction and contraction and compatibility conditions; here one defect bounds the other using only inclusion of the exact solution spaces.

# AI Usage

OpenAI Dot developed the algebraic annihilator and finite row transport argument, checked the question and follow-up literature, and drafted the note.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original hypotheses, annihilator direction, uniform row transport, and the distinction from the 2012 common-stability theorem.





Alimohammady, Mohsen, and G. Sadeghi. 2012. “Stability and Common Stability for the Systems of Linear Equations and Its Applications.” *Mathematical Sciences* 6: 43. <https://doi.org/10.1186/2251-7456-6-43>.





Forti, Gian Luigi. 2009. “Problem 1, in Report of Meeting, 13th International Conference on Functional Equations and Inequalities.” Annales Universitatis Paedagogicae Cracoviensis Studia Mathematica VIII, p. 144. <https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/9191/AF070--Studia-Mathematica-VIII.pdf?isAllowed=y&sequence=1#page=146>.




