# The original conjectures

For $s>0$, define $E_s(x_1,\ldots,x_k)=(\sum_i x_i^s)^{1/s}$ on
nonnegative inputs. In the notation $E_p E_q E_r$ of Cohen, Kemperman
and Zbăganu (Cohen, Kemperman, and Zbăganu 2004, 15022), the
monotonicity conjecture asks for the comparison $$\begin{split}
 E_p\bigl((E_q(E_r(a_i,a_j),E_r(b_i,b_j)))_{ij}\bigr)\
 \le E_p\bigl((E_q(E_r(a_i,b_j),E_r(b_i,a_j)))_{ij}\bigr)
 \end{split}$$ for all $0<p\le q\le r$ and all nonnegative vectors $a,b$
of equal length. The authors established the case $p=q$. Their third
open problem asks whether validity of the sum inequality $SE_qE_r$
implies validity of the associated quadratic-form inequality $QE_qE_r$,
with the same direction and arbitrary real coefficients. We answer both
explicit conjectures; we do not classify the entire extended-real
exponent region $\Omega$ posed separately in the original paper.

<div class="theorem">

**Theorem 1**. *For all $0<p\le q\le r$, the stated nested-power
inequality holds. More strongly, the difference of its uncrossed and
crossed inner entries raised to the power $p$ is a negative semidefinite
matrix.*

</div>

<div class="proof">

*Proof.* Write $s=q/r$, $t=p/q$, $x_i=a_i^r$, $y_i=b_i^r$. Here
$0<s,t\le1$. The two inner entries raised to power $p$ have the form
$$F(x_i+x_j,y_i+y_j),\qquad
 F(x_i+y_j,y_i+x_j),\qquad
 F(X,Y)=(X^s+Y^s)^t.$$ For $0<t<1$ the elementary Bernstein integral for
a fractional power gives $$F(X,Y)=c_t\int_0^\infty
 (1-e^{-uX^s}e^{-uY^s})\,u^{-1-t}\,du,
 \quad c_t=\frac{t}{\Gamma(1-t)}>0.$$ For each $u>0$,
$z\mapsto e^{-uz^s}$ is the Laplace transform of a probability law
$\nu_u$ on $[0,\infty)$ by the Bernstein-function theorem (Schilling,
Song, and Vondraček 2012); for $s=1$ this is a point mass. The product
is thus a mixture over $(v,w)\sim\nu_u\otimes\nu_u$ of $e^{-vX-wY}$. Let
$\xi_i$ be arbitrary real weights and put
$$A=\sum_i\xi_i e^{-v x_i-wy_i},\qquad
 B=\sum_i\xi_i e^{-v y_i-wx_i}.$$ The quadratic sum of the uncrossed
exponential minus the crossed exponential equals $A^2-AB$. Averaging
over the exchangeable pair $(v,w)$ gives the nonnegative value
$\tfrac12\mathbb E(A-B)^2$. The constant terms in the Bernstein integral
cancel. The minus sign before the exponentials therefore gives a
nonpositive weighted sum of the uncrossed $F$ minus the crossed $F$.
Each entry of the original integral is finite, so the finite sum over
$i,j$ is justified. The case $t=1$ follows by continuity as $t\uparrow1$
(and $s=1$ also gives entrywise equality). Taking every $\xi_i=1$ and
the increasing $p$-th root proves the conjecture. ◻

</div>

<div class="theorem">

**Theorem 2**. *For any two symmetric binary operations $E,F$ for which
the resulting entries are real and defined, universal validity of the
sum inequality $$\sum_{i,j} E(F(a_i,a_j),F(b_i,b_j))
 \le\sum_{i,j} E(F(a_i,b_j),F(b_i,a_j))$$ implies the quadratic
inequality with each summand multiplied by $\xi_i\xi_j$ for arbitrary
real $\xi_i$. The analogous implication holds for the opposite
inequality.*

</div>

<div class="proof">

*Proof.* Put $z_i=(a_i,b_i)$ and let $\tau(a,b)=(b,a)$. With
$K(z_i,z_j)=E(F(a_i,a_j),F(b_i,b_j))$, define
$D(z_i,z_j)=K(z_i,z_j)-K(z_i,\tau z_j)$. Symmetry of both operations
gives $$D(z_i,z_j)=D(z_j,z_i),\qquad D(\tau z_i,z_j)=-D(z_i,z_j).$$ For
integer coefficients $\xi_i$, replace each pair $z_i$ by $|\xi_i|$
copies of $z_i$ when $\xi_i>0$ and by $|\xi_i|$ copies of $\tau z_i$
when $\xi_i<0$; omit zero coefficients. The unweighted sum inequality on
the resulting, possibly longer, vectors gives exactly
$\sum_{ij}\xi_i\xi_j D(z_i,z_j)\le0$. Rational coefficients follow by a
common denominator and real coefficients by continuity of the finite
quadratic form as a function of its coefficients. The same argument
proves the implication with reversed sign. For the power operations it
is precisely the original third conjecture whenever the inner
expressions are defined. ◻

</div>

# Related work

The longer companion article (Cohen, Kemperman, and Zbăganu 2005, sec. 4
and Section 7.3) analyzes several regions of the exponent problem and
restates the conjectures. The fractional-power and Laplace transform
representations are classical; their use here gives a single
positive-square proof for the entire monotonicity range and for
arbitrary real weights after raising the entries to $p$. The signed
replication argument does not require positivity or continuity of the
operations themselves. The full classification of $\Omega$ beyond these
statements remains outside the scope of this note. Targeted searches in
the later literature and existing catalogues did not identify an earlier
resolution of these exact conjectures.

# AI Usage

OpenAI Dot located the two original conjectures, developed the Bernstein
mixture and signed replication proofs, and screened the relevant
literature.

# AI Reviewers

An independent OpenAI Dot mathematical review checked both the power
transformation and mixture signs, the boundary cases, and the
replication argument for arbitrary real weights. No formal verification
is claimed.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-ckz" class="csl-entry">

Cohen, Joel E., Johannes H. B. Kemperman, and Gheorghe Zbăganu. 2004.
“Elementary Inequalities That Involve Two Nonnegative Vectors or
Functions.” *Proceedings of the National Academy of Sciences* 101:
15018–22. <https://doi.org/10.1073/pnas.0405413101>.

</div>

<div id="ref-ckzlong" class="csl-entry">

———. 2005. “A Family of Inequalities Originating from Coding of
Messages.” *Linear Algebra and Its Applications* 395: 1–82.
<https://doi.org/10.1016/j.laa.2004.05.019>.

</div>

<div id="ref-schilling" class="csl-entry">

Schilling, René L., Renming Song, and Zoran Vondraček. 2012. *Bernstein
Functions: Theory and Applications*. 2nd ed. De Gruyter.

</div>

</div>
