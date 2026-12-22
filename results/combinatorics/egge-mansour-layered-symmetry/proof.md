# Original conjecture

Write $[\ell_1,\ldots,\ell_m]$ for the direct sum of decreasing permutations of positive lengths $\ell_1,\ldots,\ell_m$. Egge conjectured that the number of involutions of any length avoiding both $3412$ and $[\ell_1,\ldots,\ell_m]$ is unchanged by permuting the layer lengths (Egge 2004, Conj. 6.10 in the 2003 preprint, Conj. 6.9 in the journal).

> For all $m\ge1$ and all $l_1,\ldots,l_m\ge1$, the generating function $F_{[l_1,\ldots,l_m]}(x)$ is symmetric in $l_1,\ldots,l_m$. *[Egge, Conjecture 6.10 (2003)](https://arxiv.org/pdf/math/0307050v1#page=21) (Egge 2004)*

Egge and Mansour conjectured the same symmetry for the generating function refining by the number of $2$-cycles (Egge and Mansour 2006, Conj. 3.14). We prove the bivariate statement. Egge’s 2026 talk still lists the univariate involution and ordinary $312$-avoidance statements as conjectures (Egge 2026, both conjectures (E), PDF pp. 18 and 31).

# Recurrence

Let $F_{i:j}$ enumerate involutions avoiding $3412$ and the layered pattern $[\ell_i,\ldots,\ell_j]$, with $s$ marking fixed points and $z$ marking $2$-cycles. Set $A=1-s$ and $a_i=F_{i:i}$. For a single block of length $\ell$ its series $a(\ell)$ satisfies $$a(0)=0,\qquad a(1)=1,\qquad
a(\ell)=\frac{1}{1-s-za(\ell-2)}\quad(\ell\ge2).$$ In fact the first position is either fixed or belongs to the outer $2$-cycle of the first component in the standard decomposition of a $3412$-avoiding involution. In the latter case the interior must avoid the decreasing block of length $\ell-2$, and the suffix must avoid the full block. For $\ell=1$ only the empty involution qualifies.

For $m\ge2$, put $e=\mathbf 1_{\ell_1=1}$ and $H=a(\ell_1-2)$ if $\ell_1\ge3$, or $H=0$ otherwise. The recurrence of Egge and Mansour (Egge and Mansour 2006, Theorem 3.3, Eq. (6)) is $$\begin{aligned}
F_{1:m}&=1+s\{(1-e)F_{1:m}+eF_{2:m}\}+zH F_{1:m}\\
&\quad+z\sum_{j=2}^m (F_{1:j}-T_{j-1})F_{j:m},\\
T_1&=H,\quad T_{j-1}=F_{1:j-1}\ (j\ge3).
\end{aligned}$$ The trimming in their recurrence affects only the one-block prefix: an occurrence of two or more layers inside the wrapped component cannot use either outer endpoint. Since $a_1^{-1}=1-s(1-e)-zH$, define $$w_i=a_i^{-1}-A+za_i.$$ Rearrangement, using $w_1=se+z(a_1-H)$, gives $$\tag{1}
a_1^{-1} F_{1:m}=1+w_1F_{2:m}
 +z\sum_{j=2}^m(F_{1:j}-F_{1:j-1})F_{j:m}.$$ The coefficient of $F_{1:m}$ after moving its term from the right is $a_1^{-1}-za_m$, which has constant term one. Thus (1) determines the series from shorter patterns.

# Interpolation formula

Let $f(w)=f(s,z,w)$ be the analytic solution near $(s,z,w)=(0,0,0)$ of $$\tag{2}
wf=1-Af+zf^2,\qquad f(0,0,0)=1.$$ The implicit function theorem applies because the derivative of $zf^2-(A+w)f+1$ with respect to $f$ is $-1$ at the base point. In particular $f(w_i)=a_i$. For a function $g$, let $I_{p:q}(g)$ be the value at zero of its polynomial interpolant at $w_p,\ldots,w_q$, using Hermite interpolation at repeated nodes. Then $$\tag{3}
 F_{1:m}=I_{1:m}(f).$$ In particular the generating function depends only on the multiset of layer lengths.

To verify (3), first take arbitrary distinct nodes near zero. Let $D_1=f(w_1)$ and $D_j=I_{1:j}(f)-I_{1:j-1}(f)$ for $j\ge2$. Newton interpolation and the product rule for divided differences give $$\begin{aligned}
\sum_{j=1}^m D_j I_{j:m}(f)
&=\sum_{k=1}^m\left(\prod_{\ell<k}(-w_\ell)\right)
  \sum_{j=1}^k f[w_1,\ldots,w_j]f[w_j,\ldots,w_k]\\
&=I_{1:m}(f^2).
\end{aligned}$$ Indeed $D_j$ is the $j$th Newton term evaluated at zero, and multiplying it by the $k$th term of the suffix interpolation yields the displayed product over $\ell<k$. The interpolant of $(w-w_1)f$ factors as $(w-w_1)$ times the suffix interpolant of $f$. Consequently $$I_{1:m}(wf)=w_1\bigl(I_{1:m}(f)-I_{2:m}(f)\bigr).$$ These identities hold at coincident nodes by continuity: analytic divided differences extend jointly across coincidences by the contour formula with integrand $g(\zeta)/\prod_i(\zeta-w_i)$. Apply $I_{1:m}$ to (2) and insert the two identities. At $f(w_i)=a_i$, the relation $A+w_1=a_1^{-1}+za_1$ cancels the $j=1$ term and gives (1) for $I(f)$. The one-block case is immediate, so uniqueness in the recurrence proves (3). Taking $s=x$ and $z=x^2y$ gives the stated bivariate result.

# Consequences

The specialization $y=1$ proves Egge’s conjecture. Taking $y=-1$ gives the signed generating function; its sum and difference with the unsigned series enumerate the even and odd involutions separately, proving Egge and Mansour’s signed conjectures (Egge and Mansour 2004, Conjs. 4.17–4.18). Egge’s transfer (Egge 2007, Theorem 3.3, Eq. (14)) expresses the colored avoidance series as a fixed substitution and prefactor applied to the univariate involution series for the doubled layers $[2\ell_1,\ldots,2\ell_m]$. This proves the colored conjectures (Egge 2007, Conjs. 3.7 and 3.9), including ordinary permutations avoiding $312$ when the only color is zero. These are enumerative identities, not claims of a direct bijection.

# Related Work

The source papers establish small-layer formulas. Interpolation yields symmetry for arbitrarily many, possibly repeated, layers.

# AI Usage

An OpenAI research agent derived the Newton interpolation identity and resolved coincident nodes by analytic confluence.

# AI Reviewers

An independent OpenAI reviewer checked the recurrence, interpolation, confluence, original statements and 2026 slides.





Egge, Eric S. 2004. “Restricted 3412-Avoiding Involutions, Continued Fractions, and Chebyshev Polynomials.” *Advances in Applied Mathematics* 33: 451–75. <https://doi.org/10.1016/j.aam.2003.09.006>.





———. 2007. “Restricted Colored Permutations and Chebyshev Polynomials.” *Discrete Mathematics* 307: 1792–1800. <https://doi.org/10.1016/j.disc.2006.09.027>.





———. 2026. “Two Old Wilf Equivalences Related to the Chebyshev Polynomials.” [AMS talk, 4 January 2026](https://www.ericegge.net/slides/AMS_Perm_Patterns_Jan_2026_slides.pdf).





Egge, Eric S., and Toufik Mansour. 2004. “Involutions Restricted by 3412, Continued Fractions, and Chebyshev Polynomials.” [arXiv:math/0401217](https://arxiv.org/abs/math/0401217).





———. 2006. “Bivariate Generating Functions for Involutions Restricted by 3412.” *Advances in Applied Mathematics* 36: 118–37. <https://doi.org/10.1016/j.aam.2005.01.005>.




