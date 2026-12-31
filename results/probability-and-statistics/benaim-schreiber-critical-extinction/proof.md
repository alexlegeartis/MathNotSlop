# Critical extinction of structured populations: a primitivity condition (2009)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 25 December 2026; revised 31 December 2026

## Abstract
We prove that the critical extinction conjecture of Benaïm and Schreiber (2009) holds for their bounded primitive structured-population models in stationary ergodic environments, even without monotonicity of the dynamics. A positive left covector for the linear cocycle and strict density dependence on compact pullback limit sets imply convergence in probability to zero. Under only the assumptions of the proposition immediately preceding the conjecture, however, we construct a bounded, twice continuously differentiable, monotone counterexample.

## The conjecture and its two readings
Michel Benaïm and Sebastian J. Schreiber ([Benaïm–Schreiber (2009)](https://doi.org/10.1016/j.tpb.2009.03.007)) consider discrete-time population dynamics in a stationary ergodic environment $(E_n)_{n\ge0}$ with values in a Polish space $S$:
$$
 X_{n+1}=A(E_n,X_n)X_n,\qquad
 f_e(x)=A(e,x)x,\qquad x\in\mathbb R^d_+.
$$
Here $d\ge1$, the matrices $A(e,x)$ are nonnegative, and the linearized growth rate at zero is
$$
 \gamma=\lim_{n\to\infty}\frac1n
 \log\|A(E_{n-1},0)\cdots A(E_0,0)\|.\tag{1}
$$
The choice of norm in finite dimension does not change $\gamma$. The source's Proposition 1 proves almost-sure extinction for $\gamma<0$ under Assumptions A1, A4 and A5. The following remark asks about equality.
> In the case of $\gamma=0$, we conjecture that $X_n$ converges to $0$ in probability.
> Benaïm and Schreiber, [Remark 1, p. 22](https://schreiber.faculty.ucdavis.edu/wp-content/uploads/sites/568/2019/10/tpb09.pdf#page=4) (2009) ([Benaïm–Schreiber (2009)](https://doi.org/10.1016/j.tpb.2009.03.007)).
The authors suggest Athreya and Dai ([Athreya–Dai (2000)](https://doi.org/10.1023/A:1007828804691); Theorem 5), who established the scalar critical logistic-map case. The remark does not repeat the assumptions. We resolve both the reading under the immediately preceding proposition and the more restrictive setting of the paper's bounded primitive models.

For clarity, the assumptions of ([Benaïm–Schreiber (2009)](https://doi.org/10.1016/j.tpb.2009.03.007); Section 2) are the following.


**A1.** The environment is stationary and ergodic.

**A2.** There is a continuous proper $V:\mathbb R^d_+\to\mathbb R$ and nonnegative Borel functions $\alpha,\beta$ with
$$
 V(f_e(x))\le\alpha(e)V(x)+\beta(e),\qquad
 \mathbb E\log\alpha<0,\quad \mathbb E\log^+\beta<\infty.
$$
Proper means $V(x)\to\infty$ as $\|x\|\to\infty$, and $\log^+0=0$.

**A3.** Some fixed integer $N\ge1$ has the following property: on a probability-one event, every product of $n\ge N$ consecutive matrices along a trajectory started at an arbitrary nonnegative population is entrywise strictly positive. In particular this holds on the zero orbit.

**A4.** The map $(e,x)\mapsto A(e,x)$ is Borel, each $f_e$ is twice continuously differentiable on the orthant, and
$$
 \mathbb E\sup_{\|x\|\le1}\log^+\bigl(\|f_{E_0}(x)\|
  +\|Df_{E_0}(x)\|+\|D^2f_{E_0}(x)\|\bigr)<\infty,
$$
where the supremum is over nonnegative $x$.

**A5.** Every coordinate partial derivative $\partial_{x_l}A_{ij}(e,x)$ exists and is nonpositive. For every row $i$ there exist $j,l$ such that $\partial_{x_l}A_{ij}(e,x)<0$ for all $e,x$.

**A6.** All entries of $Df_e(x)$ are nonnegative; thus $f_e$ is order-preserving.

**Theorem 1.** There is a deterministic two-dimensional model satisfying A1, A2, A4, A5 and A6 with $\gamma=0$ for which $X_n$ does not converge to zero in probability. On the other hand, under A1–A5, $\gamma=0$ implies $X_n\to0$ in probability for every deterministic initial population $x\ge0$. On a stationary two-sided extension the pullback iterates converge almost surely to zero for each such $x$. A6 is not required for this positive conclusion.

*Proof.*
We first separate the reducible example from the general positive assertion.

### Without primitivity.
The first coordinate has a neutral plateau, while the strict decrease required in its row occurs in the entry multiplying the second coordinate. Let the environment be constant and set
$$
 g(u)=\begin{cases}u,&0\le u\le1,\\
 1+\arctan(u-1),&u\ge1,
 \end{cases}\qquad
 a(u)=\begin{cases}g(u)/u,&u>0,\\1,&u=0.\end{cases}
$$
The function $g$ is nondecreasing, concave, bounded and $C^2$: on $u>1$ its first derivative is $1/(1+(u-1)^2)$ and its second derivative is $-2(u-1)/(1+(u-1)^2)^2$, matching the derivatives of $u$ at the join. Concavity and $g(0)=0$ give $ug'(u)\le g(u)$, so $a'(u)\le0$; $a$ is constant near zero. Take
$$
 A(x_1,x_2)=
 \begin{pmatrix}a(x_1)&(1+x_2)^{-1}\\0&[2(1+x_2)]^{-1}\end{pmatrix}.
$$
The resulting population map is
$$
 f(x_1,x_2)=\left(g(x_1)+\frac{x_2}{1+x_2},\frac{x_2}{2(1+x_2)}\right).
$$
The constant environment satisfies A1. The displayed matrix is continuous and the population map is $C^2$; the derivatives on the compact unit orthant are bounded, so A4 holds. Its total output is bounded above by $1+\pi/2+1+1/2<5$, hence A2 holds with $V(x)=x_1+x_2$, $\alpha=1/2$, and $\beta=5$. Both entries of the right-hand column are strictly decreasing in $x_2$, providing the required strict entry in every row of A5; all other derivatives have the requisite nonpositive signs. The two components of $f$ have nonnegative partial derivatives, giving A6. All matrix products are upper triangular and fail A3.

The linearization and its $n$th power are
$$
 A(0)=\begin{pmatrix}1&1\\0&1/2\end{pmatrix},\qquad
 A(0)^n=\begin{pmatrix}1&2(1-2^{-n})\\0&2^{-n}\end{pmatrix}.
$$
Their entry-sum norm stays between two positive constants, so $\gamma=0$. Starting at $(1,1)$, the first coordinate always remains at least one, since $g(u)\ge1$ for $u\ge1$ and the other summand is nonnegative. Thus even a bounded monotone model under the adjacent assumptions need not converge to zero in probability.

### Compact pullback limits under primitivity.
Assume now A1–A5. Work on the stationary two-sided extension with law $\mathbb P$ and shift $T$. Such an invertible, measure-preserving ergodic extension of the one-sided stationary process exists by the natural-extension construction described in ([Benaïm–Schreiber (2009)](https://doi.org/10.1016/j.tpb.2009.03.007); Appendix B, p. 29): the canonical law on $S^{\mathbb Z}$ has the specified stationary finite-dimensional distributions and its projection onto nonnegative coordinates is the original law. Write $f_\omega=f_{E_0(\omega)}$ and $B(\omega)=A(E_0(\omega),0)$, and put
$$
 P_n(\omega)=B(T^{n-1}\omega)\cdots B(\omega).
$$
By removing a countable union of null sets we may use the trajectory conditions and all their time translates on one invariant full-probability set. Fix a deterministic $x\ge0$ and let
$$
 Y_n(\omega)=f_{T^{-1}\omega}\circ\cdots\circ f_{T^{-n}\omega}(x).
$$
Proposition 4 of ([Benaïm–Schreiber (2009)](https://doi.org/10.1016/j.tpb.2009.03.007); Appendix B, p. 30) gives almost-sure boundedness of these pullback iterates from A2. Indeed, after shifting $V$ to be nonnegative and adjusting $\beta$ by a constant, iteration gives
$$
 V(Y_n)\le V(x)\prod_{i=1}^{n}\alpha(T^{-i}\omega)
 +\sum_{j=1}^{n}\beta(T^{-j}\omega)
             \prod_{i=1}^{j-1}\alpha(T^{-i}\omega).
$$
The products decay exponentially by the ergodic theorem, with truncation below if the log expectation is $-\infty$. Integrability of $\log^+\beta$ and stationarity, by Borel–Cantelli, give $\log^+\beta(T^{-j}\omega)/j\to0$ almost surely. Hence the series is finite and properness of $V$ gives the asserted bound.

The limit set
$$
 K(\omega)=\bigcap_{m\ge1}\overline{\{Y_n(\omega):n\ge m\}}
$$
is nonempty and compact. Continuity and $Y_{n+1}(T\omega)=f_\omega(Y_n(\omega))$ imply
$$
 K(T\omega)=f_\omega(K(\omega)).\tag{2}
$$
For the reverse inclusion here, a sequence converging to a point of $K(T\omega)$ has a subsequence of preimages along the bounded sequence $Y_n(\omega)$ which converges to a point in $K(\omega)$. Every nonzero element of $K(\omega)$ is strictly positive in every coordinate: iterate (2) backwards $N$ steps and apply A3 to the resulting nonzero preimage. A nonzero population cannot be mapped to zero in finitely many steps, since a longer primitive product would then still map that population to zero. Consequently $K=\{0\}$ is an invariant event.

### A positive covector for the linear cocycle.
We use the linear specialization of the stochastic Perron–Frobenius theorem of Evstigneev and Pirogov ([Evstigneev–Pirogov (2010)](https://doi.org/10.1007/s11117-008-0003-2); Theorem 1(a), equation (3)). For a probability-preserving automorphism $T_0$ and a measurable cocycle of nonnegative matrices $D(\omega)$ without zero rows or columns, that theorem gives a measurable strictly positive vector $w$ with coordinate sum one and a measurable positive multiplier $a$ satisfying
$$
 D(\omega)w(\omega)=a(\omega)w(T_0\omega)
$$
provided an initial product of positive length is strictly positive almost surely. These are precisely the complete-monotonicity and eventual strict-monotonicity conditions in the linear case of their theorem (see the [author preprint](https://sfb701.math.uni-bielefeld.de/preprints/sfb06011.pdf#page=2), pp. 2–4). No integrability of the multiplier is needed for this existence statement.

Here use $T_0=T^{-1}$ and $D(\omega)=B(T^{-1}\omega)^T$. Every $N$-block of $B$ is strictly positive by A3 on the zero orbit. Each single matrix has no zero row or column: a block ending at it excludes a zero row, and a block beginning at it excludes a zero column. The product of $N$ matrices of $D$ along $T^{-1}$ is the transpose of the corresponding forward product of $B$ starting at $T^{-N}\omega$. It is therefore strictly positive as well. If necessary, on the exceptional invariant null set replace the linear cocycle by an everywhere positive constant matrix. The theorem applies, and replacing $\omega$ by $T\omega$ gives, almost surely,
$$
 B(\omega)^T w(T\omega)=r(\omega)w(\omega),\qquad r(\omega)>0.\tag{3}
$$
This is the positive covector appropriate to our forward population dynamics. Iterating and multiplying by the all-ones vector gives
$$
 \prod_{j=0}^{n-1}r(T^j\omega)
 =w(T^n\omega)^TP_n(\omega)\boldsymbol1
 \le\|P_n(\omega)\|_\infty,\tag{4}
$$
where the norm on the right is the maximum row sum. Its growth rate is $\gamma$ by equivalence of matrix norms. In particular we need no separate log moment on $r$ or on the coordinates of $w$.

### Strict loss excludes nonzero limit sets.
Define
$$
 M(\omega)=\max_{y\in K(\omega)}w(\omega)\cdot y.
$$
This is finite, nonnegative and measurable: it equals $\limsup_n w(\omega)\cdot Y_n(\omega)$ by boundedness and compactness. Strict positivity of $w$ and nonnegativity of the vectors give $M=0$ if and only if $K=\{0\}$. If $M(\omega)>0$, invariance of that event implies $M(T\omega)>0$. Choose a maximizing $z\in K(T\omega)$ and any preimage $y\in K(\omega)$, $f_\omega(y)=z$. Both are nonzero and $y$ is strictly positive, by A3 and (2). Under A5 every entry satisfies $A(E_0(\omega),y)\le B(\omega)$, and in each row one entry is strictly smaller: increase its designated coordinate from zero to the corresponding positive coordinate of $y$, and use nonincrease in the others. Since every $y_j>0$, this yields the entrywise strict inequality
$$
 f_\omega(y)<B(\omega)y.
$$
The covector identity (3) then gives
$$
 0<M(T\omega)<r(\omega)w(\omega)\cdot y
 \le r(\omega)M(\omega).\tag{5}
$$
This comparison uses only the existence of a maximizing preimage, not a measurable choice of it.

Define a bounded measurable loss by
$$
 \delta(\omega)=\begin{cases}
 \min\left(1,\log\dfrac{r(\omega)M(\omega)}{M(T\omega)}\right),
      &M(\omega)>0,\\
 0,&M(\omega)=0.
 \end{cases}
$$
On the full-probability invariant event this loss lies in $[0,1]$ and is strictly positive wherever $M>0$. By (5), together with the zero case, $M(T\omega)\le r(\omega)M(\omega)e^{-\delta(\omega)}$. Iteration and (4) yield
$$
 M(T^n\omega)\le M(\omega)\|P_n(\omega)\|_\infty
 \exp\left(-\sum_{j=0}^{n-1}\delta(T^j\omega)\right).\tag{6}
$$
If $\mathbb P(M>0)>0$, then $\mathbb E\delta>0$. The pointwise ergodic theorem of Birkhoff ([Birkhoff (1931)](https://doi.org/10.1073/pnas.17.2.656)) gives convergence of the averages of $\delta$ to this positive mean almost surely. Since $\gamma=0$, the right side of (6) tends to zero almost surely. But $M(T^n\omega)$ has the same distribution as $M(\omega)$ for every $n$. Therefore $M=0$ almost surely, contradicting $\mathbb P(M>0)>0$.

Thus $K=\{0\}$ almost surely. A bounded sequence with this unique limit point converges to zero, so the pullback iterates converge almost surely. Stationarity gives equality in law of $Y_n$ and the forward iterate $X_n$ from the same deterministic $x$. Hence $X_n\to0$ in probability on the original one-sided environment law. This proves both assertions.
□

The difference between the two readings is the possibility of a nonzero boundary limit set. Without primitivity the coordinates subject to strict competition may not all contribute to the persistent component. Under A3 every nonzero limit point lies in the positive cone, so the strict comparison (5) is unavoidable. The proof does not require the population map to preserve coordinate order. Nor does it assert almost-sure convergence of the forward iterates, which can fail even in scalar random logistic maps as shown by Athreya and Schuh ([Athreya–Schuh (2003)](https://doi.org/10.1023/B:JOTP.0000011994.90898.81)).

## Related work
The scalar case of Athreya and Dai ([Athreya–Dai (2000)](https://doi.org/10.1023/A:1007828804691)), explicitly suggested in the source, concerns independent identically distributed logistic maps. The source's Proposition 4 supplies pullback boundedness; its positive-growth theory in Appendix C also uses random Perron directions. Our use of the established covector theorem ([Evstigneev–Pirogov (2010)](https://doi.org/10.1007/s11117-008-0003-2)) is followed by the strict comparison on compact pullback limits at zero growth. Nguyen and Strickler ([Nguyen–Strickler (2020)](https://doi.org/10.1137/20M131134X); Proposition 2.7 and Corollary 2.8 of the preprint) developed related critical extinction arguments using strict inequalities for invariant measures of continuous-time Markov processes, yielding extinction in temporal average; their Theorem 3.8 also gives convergence in probability for a particular finite-state switching model. Here the conclusion holds at individual discrete times for an arbitrary stationary ergodic environment and without A6. Benaïm and Schreiber's later difference-equation theory ([Benaïm–Schreiber (2019)](https://doi.org/10.1007/s00285-019-01361-4)) treats persistence and extinction under signed invasion-rate criteria, not the zero-rate conjecture above. No claim of exhaustive historical priority is made.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a002d41c15510bb214d061df2b4e0b1a2e9e064e/results/probability-and-statistics/benaim-schreiber-critical-extinction/lean) verifies the full deterministic counterexample without additional theorem premises, including the derivative conditions, exact growth rate, failure of primitivity and failure of extinction. It verifies the complete positive argument for the actual stationary population process, arbitrary finite dimension and deterministic initial vector, using four explicit established inputs: the original Appendix B Proposition 4 and two-sided stationary extension ([Benaïm–Schreiber (2009)](https://doi.org/10.1016/j.tpb.2009.03.007)), the linear specialization of Evstigneev and Pirogov's Theorem 1(a) ([Evstigneev–Pirogov (2010)](https://doi.org/10.1007/s11117-008-0003-2)), and Birkhoff's pointwise ergodic theorem ([Birkhoff (1931)](https://doi.org/10.1073/pnas.17.2.656)). The proof of positivity of the reversed transposed matrix products, the covariance identity, the compact-limit and strict-loss steps, and the transfer back to the one-sided law are formalized. These four input theorems themselves are not reproved in Lean. An earlier independent Lean development of the pointwise ergodic theorem is available in [pointwise-birkhoff](https://github.com/lua-vr/pointwise-birkhoff/blob/fc06094ca0506d8d74eba8b45b34882ce5930bf4/BirkhoffErgodicThm.lean#L371); its theorem gives the invariant conditional-expectation limit, which is the integral in the ergodic case. That code is not imported in our formalization.

## AI Usage
OpenAI Dot developed the counterexample and dual-covector proof, and prepared the exposition and formalization.

## AI Reviewers
Separate AI reviewers checked the source question, both mathematical arguments, the scope and applicability of the four established inputs, and independently replayed all 22 Lean modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/benaim-schreiber-critical-extinction/note.pdf) constructed a covector by nested projective direction sets. We now use a precisely applicable stochastic Perron–Frobenius theorem and a bounded loss that includes the zero case, with explicit derivative and norm checks for the counterexample and full formal verification using the stated inputs. The mathematical conclusions are unchanged.

## References

- K. B. Athreya and Jack Dai. *Random Logistic Maps. I*. Journal of Theoretical Probability, 13(2):595–608, 2000. [DOI](https://doi.org/10.1023/A:1007828804691).
- K. B. Athreya and H.-J. Schuh. *Random Logistic Maps II. The Critical Case*. Journal of Theoretical Probability, 16(4):813–830, 2003. [DOI](https://doi.org/10.1023/B:JOTP.0000011994.90898.81).
- Michel Benaïm and Sebastian J. Schreiber. *Persistence of structured populations in random environments*. Theoretical Population Biology, 76(1):19–34, 2009. [DOI](https://doi.org/10.1016/j.tpb.2009.03.007).
- Michel Benaïm and Sebastian J. Schreiber. *Persistence and extinction for stochastic ecological models with internal and external variables*. Journal of Mathematical Biology, 79(1):393–431, 2019. [DOI](https://doi.org/10.1007/s00285-019-01361-4).
- George D. Birkhoff. *Proof of the Ergodic Theorem*. Proceedings of the National Academy of Sciences, 17(12):656–660, 1931. [DOI](https://doi.org/10.1073/pnas.17.2.656).
- Igor V. Evstigneev and Sergey A. Pirogov. *Stochastic nonlinear Perron–Frobenius theorem*. Positivity, 14(1):43–57, 2010. [DOI](https://doi.org/10.1007/s11117-008-0003-2).
- Dang H. Nguyen and Edouard Strickler. *A Method to Deal With the Critical Case in Stochastic Population Dynamics*. SIAM Journal on Applied Mathematics, 80(3):1567–1589, 2020. [DOI](https://doi.org/10.1137/20M131134X) · [arXiv:2001.00895v1](https://arxiv.org/abs/2001.00895v1).
