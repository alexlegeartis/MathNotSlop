# Original question

For irreducible stochastic matrices $A,B$, a positive nonscalar diagonal matrix $W$, and $0\le t\le1$, put $M_t=(1-t)A+tB$. Altenberg (Altenberg 2004, Open Question 3.1, p. 22 of the author manuscript) asks:

> For what conditions on $A,B$, and $W$ is the spectral radius $\rho(M(\mu)W)$ strictly decreasing in $\mu$?*Altenberg (Altenberg 2004, Open Question 3.1).*

Precisely, the question requires $$\frac{d}{dt}\rho(M_tW)<0\qquad\text{for every }0\le t\le1.$$ We use row-stochastic matrices; transposing column-stochastic input preserves the spectrum after commuting the positive diagonal by similarity. Derivatives at endpoints are the corresponding one-sided derivatives. The requested condition is stronger than strict decrease of the values without a strict derivative.

# The finite test

Let $p(t,z)=\det(zI-M_tW)$. At every $t\in[0,1]$ the Perron root $r(t)$ is simple and is the largest real root. This remains true for irreducible periodic matrices.



**Theorem 1**. *Factor $p$ into monic irreducible factors over the input coefficient field, and let $q(t,z)$ be the factor vanishing at $(0,r(0))$. If $q$ is independent of $t$, the strict derivative condition fails. Otherwise form $$R(t)=\operatorname{Res}_z(q,q_t).$$ The condition holds if and only if both of the following tests pass:*

1.  *$q_t(0,r(0))>0$.*

2.  *For every real zero $u\in[0,1]$ of $R$, the greatest real root $r(u)$ of $p(u,\cdot)$ satisfies $q_t(u,r(u))\ne0$.*

*The second test has finitely many candidates.*



The factors can be taken monic in $z$ with polynomial coefficients in $t$, since their leading coefficients multiply to one. The Perron root belongs to exactly one simple factor at each $t$; it cannot switch factors without becoming a multiple root of $p$. Consequently $q(t,r(t))=0$ on the whole interval. Moreover $q_z(t,r(t))>0$, since the real roots other than $r(t)$ are smaller and nonreal conjugate pairs contribute positive factors. The implicit formula is $$r'(t)=-q_t(t,r(t))/q_z(t,r(t)).$$ It applies analytically up to the endpoints by simplicity. A $t$-independent $q$ gives a constant branch. Otherwise $q_t$ is nonzero and of strictly smaller $z$-degree, so it is coprime to $q$ over the rational function field in $t$. Hence $R$ is nonzero, and the two tests are exactly positivity of the numerator at zero and the absence of a subsequent zero on the branch. A resultant zero caused by a different eigenvalue must not be counted as a failure. For rational or real-algebraic entries, polynomial factorization, univariate real-root isolation and exact sign tests give a terminating calculation.

# A tree formula for all fitness diagonals

Fix $t$, write $M=M_t$, $D=B-A$, and take $z>0$. Set $x=Mz$ and $W_z=\operatorname{diag}(z_i/x_i)$. Then $MW_zx=x$, so its Perron root is one. Conversely every fitness diagonal, up to scale, has this form by taking $z=W x$ from a positive right Perron vector $x$ of $MW$. The diagonal $W_z$ is scalar exactly when $z$ is constant.

For vertex $i$, let $$\kappa_i(z)=\sum_{T\text{ directed toward }i}
                 \prod_{(u,v)\in T}M_{uv}z_v,\qquad
 \mathcal P_{M,D}(z)=\sum_i \kappa_i(z)(Dz)_i ,$$ where the sum uses spanning in-trees. Equivalently $\kappa_i$ is a principal cofactor of $\operatorname{diag}(Mz)-M\operatorname{diag}(z)$. The stochastic Doob transform at $W_z$ has transition probabilities $M_{ij}z_j/x_i$. The Markov chain tree theorem gives stationary weights proportional to $x_i\kappa_i(z)$ because every nonroot contributes exactly one denominator $x_u$. Dividing these weights by $x_i$ gives a left Perron vector of $MW_z$. The ordinary simple-eigenvalue derivative formula in direction $DW_z$ is therefore $$\frac{\mathcal P_{M,D}(z)}{\sum_i x_i\kappa_i(z)}.$$ Multiplying $W_z$ by a positive scale multiplies the derivative by that scale. Thus negativity for every positive nonscalar fitness at this $t$ is equivalent to strict negativity of this explicit homogeneous polynomial on the positive nonconstant vectors.

This universal property requires $A$ and $B$ to have a common stationary distribution: $\mathcal P_{M,D}(\boldsymbol1)=0$, so its gradient there vanishes. Since $D\boldsymbol1=0$, the gradient row is $\kappa(\boldsymbol1)^\top D$, and $\kappa(\boldsymbol1)$ is proportional to the stationary vector $\pi$ of $M$. Thus $\pi^\top D=0$, implying stationarity for both $A$ and $B$. If both are reversible for the same $\pi$, the transformed stationary weights are proportional to $\pi_i z_i x_i$ by detailed balance. The derivative sign then is the sign of $z^\top\operatorname{diag}(\pi)D z$. Adding a constant to $z$ does not change this quadratic form. In this case the universal strict condition is exactly negative definiteness of $\operatorname{diag}(\pi)D$ on the quotient by constants, with no commutation assumption.

# Why endpoint signs do not suffice

Start with two diagonal blocks. In the first use $$(1-s)I+s\begin{pmatrix}0&1\\1&0\end{pmatrix},
 \qquad s=(2+t)/10,\qquad W^{(2)}=\operatorname{diag}(4,1).$$ Its Perron root is strictly decreasing: the characteristic polynomial is $z^2-5(1-s)z+4(1-2s)$, with $s$-derivative $5z-8>0$ at the root, since the root is at least $4(1-s)$. Evaluation gives the root in $(3,7/2)$ at zero and below $3$ at one.

In the second block use a directed three-cycle $U$, its inverse, the interpolation $(1-t)U+tU^{-1}$, and $W^{(3)}=\operatorname{diag}(27,1,1)$. With $h=t(1-t)$ its characteristic polynomial is $$z^3-27-h(55z-81).$$ The Perron root is $3$ at both endpoints, is at least $3$ throughout, increases up to $1/2$ and then decreases strictly. At $t=1/4$ the polynomial is negative at $7/2$, so the root exceeds $7/2$. The dominant block is therefore the first at zero and the second at $1/4$ and one, giving signs negative, positive, negative for the three derivatives. At these three parameters the dominant positive root is simple by strict block dominance.

Let $A_0,B_0$ be the resulting block endpoint matrices. Replace both by their mixtures with the all-$1/5$ matrix, using the same small positive mixing weight. The new matrices are positive and stochastic. Continuity of the simple roots and their derivatives in the perturbation preserves the three strict signs for every sufficiently small weight. Thus even positive matrices need the interior test.

# Related Work

Karlin’s reduction theorem covers the identity-to-Markov special case, as recalled in (Altenberg 2004). Altenberg later discussed structured settings for dispersal and spectral-radius products (Altenberg 2012, 2013). The criterion here covers arbitrary inputs of the original question by a finite algebraic check. It is not a closed-form structural classification beyond the stated common-reversible case. The directed-tree identity and simple-eigenvalue perturbation formula are established tools.

# AI Usage

OpenAI Dot developed the Perron-factor elimination test, the directed-tree specialization for uniform fitness, and the analytic block construction separating endpoint and interior signs.

# AI Reviewers

An independent OpenAI Dot pass checked the exact original question, Perron-factor continuity and derivative sign, directed-tree weights and structural consequences, and the positive-block perturbation.





Altenberg, Lee. 2004. “Open Problems in the Spectral Analysis of Evolutionary Dynamics.” In *Frontiers of Evolutionary Computation*, edited by Anil Menon, 73–102. Kluwer Academic Publishers. <https://doi.org/10.1007/1-4020-7782-3_4>.





———. 2012. “The Evolution of Dispersal in Random Environments and the Principle of Partial Control.” <https://www.dynamics.org/Altenberg/FILES/Altenberg_Dispersal.2012.pdf>.





———. 2013. “Spectral Radius Product $r(A)r(AD)$ Versus $r(A^2D)$.” *SIAM Journal on Matrix Analysis and Applications* 34 (3): 978–98. <https://www.dynamics.org/Altenberg/PAPERS/2013_A2D/>.




