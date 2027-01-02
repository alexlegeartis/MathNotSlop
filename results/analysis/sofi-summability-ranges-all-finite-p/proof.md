Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 331

# Summable sequences in vector-measure ranges without an $L^1$ dual (2007)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 16 December 2026; revised 2 January 2027.

## Abstract
We prove that one separable reflexive real Banach space simultaneously satisfies both vector-measure range conditions for every finite $p\ge1$, although its dual does not embed isomorphically in $L^1$ and it is not even isomorphic to a Hilbert subspace. This answers Problems 3 and 4 of Sofi (2007): a common diagonal Hilbert lift works for each absolutely $p$-summable sequence. Takeyama's earlier fixed-exponent result answers the narrower 2012 question.

A vector measure means a norm-countably-additive measure, on a sigma-algebra, with values in a real Banach space; its range means its actual values on measurable sets. For a Banach space $E$, let $R(E)$ comprise the sequences lying in the range of an $E$-valued measure. Let $R_{\rm vbv}(E)$ comprise the sequences $(x_i)$ for which a linear isometry $J:E\to Z$ into a Banach space and a $Z$-valued vector measure $\nu$ of finite total variation satisfy $Jx_i=\nu(A_i)$ for measurable sets $A_i$. There is no requirement that $Z=E$. Write $\ell_p\{E\}$ for the sequences with $\sum_i\|x_i\|^p<\infty$.

Piñeiro and Rodríguez-Piazza [7] characterize containment of all norm-null sequences in $R(E)$ by the isomorphic embedding of $E^*$ into $L^1$; see also Sofi [8, Theorem 3.2]. In §7 of his [2007 paper](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf#page=34), Sofi [8] asks (Problem 3, p. 290) if $\ell_p\{E\}\subset R(E)$ for every finite $p\ge1$ can hold while $E^*$ does not embed isomorphically in $L^1$. Problem 4 (p. 291) asks whether $\ell_p\{E\}\subset R_{\rm vbv}(E)$ for every such $p$ forces $E$ to be Hilbertian.

**Theorem.** There is a separable reflexive real Banach space $X$ for which

$$
\ell_p\{X\}\subset R(X)\cap R_{\rm vbv}(X)
 \qquad(1\le p<\infty),
$$

yet $X^*$ does not embed isomorphically into any real $L^1$, and $X$ does not embed isomorphically even into a real Hilbert space.

The two questions have affirmative and negative answers, respectively, witnessed by this same space. The idea is to approach Hilbert exponents along the blocks while making the dimension grow fast enough to destroy uniform Hilbert and dual cotype estimates. Each strongly summable sequence nevertheless admits a common bounded lift through a Hilbert space.

**Proof.**
### The space

For $n=0,1,\ldots$, put

$$
s_n=n+3,\quad b_n=\frac{2s_n}{s_n+2},\quad
 r_n=\frac{2s_n}{s_n-2},\qquad d_n=2^{s_n^2}.
$$

Thus $1<b_n<2<r_n$, $1/b_n+1/r_n=1$,

$$
\frac1{b_n}=\frac12+\frac1{s_n},
 \qquad \frac1{r_n}=\frac12-\frac1{s_n},
 \qquad d_n^{1/s_n}=2^{s_n}.
$$

Let

$$
X=\Big(\bigoplus_n\ell_{b_n}^{d_n}\Big)_2,\qquad
 H=\Big(\bigoplus_n\ell_2^{d_n}\Big)_2.
$$

Both are Banach spaces; $H$ is Hilbert. Finite-block truncations converge in their norms, and each finite-block subspace is separable, giving separability. The standard duality theorem for $1<p<\infty$ direct sums gives reflexivity of $X$ because all its blocks are finite-dimensional [1, §7.3, Exercise A, p. 101]. We will use coordinate functionals on $X$ directly, rather than identify the whole dual.

### Obstructions to embeddings

For each block $n$, let $f_j\in X^*$ be its $j$-th coordinate evaluation. Each has norm exactly one: it has norm at most one by the block and outer norms, and attains one on the coordinate unit vector. For any choice of signs $\sigma_j=\pm1$, Hölder's inequality and the outer norm give

$$
\left\|\sum_{j=1}^{d_n}\sigma_j f_j\right\|
 \le d_n^{1/r_n}.
$$

In particular,

$$
2^n\left\|\sum_j\sigma_j f_j\right\|^2
 \le 2^{2s_n}d_n^{2/r_n}=d_n
 =\sum_j\|f_j\|^2.
$$

Every real $L^1(\mu)$, for a positive measure $\mu$, has cotype two [3, Ch. 5, §IV.3, Theorem IV.9]. Its consequence here is that there exists $C>0$ such that, for every finite family $g_j$, some signs satisfy $\sum_j\|g_j\|^2\le C\|\sum_j\sigma_jg_j\|^2$. Indeed, the cotype inequality bounds the sum of squared norms by a constant times the mean of the squared norms of all signed sums. At least one squared norm is at least that mean. This property passes to a space admitting a continuous linear map $T$ into $L^1$ with $\|x\|\le K\|Tx\|$, $K>0$: apply the inequality to $Tg_j$ and use the bounds for $T$ and its inverse on its image. For example, $K^2 C(\|T\|+1)^2$ is a valid new constant. The displayed estimates for $f_j$ contradict any fixed such constant by choosing $n$ with $2^n>C$. Thus the dual obstruction holds for every measure space, not only a fixed Lebesgue space.

For the primal obstruction, take the $d_n$ coordinate unit vectors $e_j\in X$ of block $n$. All choices of signs have

$$
\left\|\sum_j\sigma_j e_j\right\|^2
 =d_n^{2/b_n}=2^{2s_n}d_n\ge 2^n d_n.
$$

For a finite family of vectors $y_j$ in a real inner-product space, signs can be chosen with $\|\sum_j\sigma_j y_j\|^2\le\sum_j\|y_j\|^2$. This follows by induction: of $v+y$ and $-v+y$, one has squared norm at most $\|v\|^2+\|y\|^2$, by parallelogram. If $T:X\to E$ were a bounded linear embedding into an inner-product space with $\|x\|\le K\|Tx\|$, apply this sign choice to $y_j=Te_j$. The two estimates imply $2^n d_n\le K^2\|T\|^2d_n$. Since $d_n>0$, this is impossible for all $n$.

### A bounded common Hilbert lift

Fix any real $p\ge1$ and $x=(x_i)\in\ell_p\{X\}$. In this part the multiplier may depend on $p$ and the entire sequence, but the spaces $X,H$ are independent of them. Set

$$
B=1+\sum_i\|x_i\|^p,\qquad a_i=\|x_i\|/B.
$$

Here $B\ge1$, so $B^p\ge B$; consequently $0\le a_i\le1$ and $\sum_i a_i^p\le1$. In particular $\sum_i a_i^{s_n}\le1$ if $s_n\ge p$.

Write $x_{i,n}$ for a block, $M=\|x_{i,n}\|_{b_n}$. If $M=0$ take $v^{(i)}_n=u^{(i)}_n=0$. Otherwise define, in that block, for $t_j=|x_{i,n,j}|/M$,

$$
v^{(i)}_{n,j}=t_j^{b_n/s_n},
 \qquad u^{(i)}_{n,j}=
   M\,\operatorname{sgn}_+(x_{i,n,j})t_j^{b_n/2},
$$

where $\operatorname{sgn}_+(t)=1$ for $t\ge0$, and $-1$ otherwise. The norm formula gives $\sum_j t_j^{b_n}=1$. From $b_n/s_n+b_n/2=1$ and the definition (including all zero coordinates), we obtain

$$
\begin{gathered}
 v^{(i)}_{n,j}\ge0,\qquad x_{i,n,j}=v^{(i)}_{n,j}u^{(i)}_{n,j},\\
 \sum_j (v^{(i)}_{n,j})^{s_n}\le1,\qquad
 \sum_j |u^{(i)}_{n,j}|^2\le M^2.
\end{gathered}
$$

For $s_n\ge p$ choose

$$
w_{n,j}=\Big(\sum_i a_i^{s_n}(v^{(i)}_{n,j})^{s_n}\Big)^{1/s_n}.
$$

The series converge, since each $v^{(i)}_{n,j}\le1$. The summands are nonnegative and each coordinate sum dominates its $i$-th summand. Interchanging the finite sum over $j$ with the convergent series over $i$ gives

$$
a_i v^{(i)}_{n,j}\le w_{n,j},\qquad
 \sum_j w_{n,j}^{s_n}
 \le\sum_i a_i^{s_n}\le1.
$$

For $s_n<p$ set $w_{n,j}=2^{-s_n}$; the same sum of powers equals one by the definition of $d_n$.

The resulting coordinate multiplication

$$
D:H\to X,\qquad (Dy)_{n,j}=w_{n,j}y_{n,j}
$$

is bounded with norm at most one. Indeed, blockwise Hölder for $1/b_n=1/s_n+1/2$ gives $\|w_n y_n\|_{b_n}\le\|y_n\|_2$. Summing squares proves existence of the actual image in $X$, the norm bound, and continuity; linearity is coordinatewise.

For each $i,n$, take $z_{i,n,j}=x_{i,n,j}/w_{n,j}$ with $0/0=0$. If $x_i=0$ this gives $z_i=0$. Otherwise $a_i>0$; when $s_n\ge p$, a zero $w_{n,j}$ forces $v^{(i)}_{n,j}=0$ and hence $x_{i,n,j}=0$. On positive-weight coordinates,

$$
|z_{i,n,j}|=\frac{v^{(i)}_{n,j}|u^{(i)}_{n,j}|}{w_{n,j}}
 \le a_i^{-1}|u^{(i)}_{n,j}|.
$$

For such high blocks the bound therefore holds also at zero weights, so $\|z_{i,n}\|_2\le a_i^{-1}\|x_{i,n}\|_{b_n}$. For a low block, $\|z_{i,n}\|_2=2^{s_n}\|x_{i,n}\|_2\le2^{s_n}\|x_{i,n}\|_{b_n}$. The last inequality follows by normalizing the nonzero block to $b_n$-norm one: each absolute coordinate is at most one and its square is at most its $b_n$-power.

Put $C_p=2^{\lceil p\rceil}$, where the ceiling is a natural number. Then $C_p\ge1$ and $2^{s_n}\le C_p$ whenever $s_n<p$. Because $a_i\le1$, both estimates give $\|z_{i,n}\|_2\le(C_p/a_i)\|x_{i,n}\|_{b_n}$ for nonzero $x_i$. Summation proves $z_i\in H$ and $\|z_i\|_H\le C_p B$. The zero sequence causes no exception since $B>0$ even then. The multiplication identity on every coordinate now yields $Dz_i=x_i$. This gives one bounded lift through a single contraction $D$.

### Both actual range conclusions

Let $M=C_pB>0$. The closed unit ball of a separable real Hilbert space is a vector-measure range (Banach’s theorem, [2, p. 275], [8, p. 264]). Sofi [8, Theorem 3.12, p. 273] records the general characterization by Anantharaman and Diestel (1991), and pp. 274–275 give the Gaussian realization due to Rodríguez-Piazza, the mechanism of the original version of this note. To pass from $\ell^2$ to a separable Hilbert space, identify it with a closed subspace of $\ell^2$ and project orthogonally. If $m$ is the corresponding $H$-valued vector measure, the measure $A\mapsto MD(m(A))$ is norm-countably additive by continuity. Since $z_i/M$ belongs to the unit ball of $H$, there is a measurable $A_i$ with $m(A_i)=z_i/M$. The image measure has value $x_i$ there. This is $R(X)$, not just membership in the closure of a range.

Next define $U:\ell^1\to H$ by $U\alpha=\sum_i\alpha_i z_i$. Absolute norm convergence and $\|U\alpha\|\le M\|\alpha\|_1$ follow from the common bound; $Ue_i=z_i$. Grothendieck's absolutely summing theorem for maps from $L^1$ to Hilbert spaces, applied to counting measure on the natural numbers, makes $U$ absolutely 1-summing [4, Theorem 4.1]; see also [8, p. 262]. We use the standard sequence formulation: a weakly absolutely summable sequence $(q_k)$, meaning $\sum_k|\phi(q_k)|<\infty$ for every continuous linear functional $\phi$, has $\sum_k\|Uq_k\|<\infty$. This is equivalent to the finite-family summing inequality by the usual Banach-space sequence-norm and open mapping argument [10, Definition 1.3(b), p. 1039]. Since $\|DUq_k\|\le\|D\|\|Uq_k\|$, $DU$ is also 1-summing and its columns are exactly $x_i$.

The sufficient direction of Piñeiro’s range characterization [5], as stated in [8, Proposition 2.1(iii), pp. 260–261] and [9, Theorem 2.3(c), p. 997], says that a bounded sequence of a Banach space whose associated operator from $\ell^1$ is absolutely summing is contained in the range of a bounded-variation measure in an isometrically containing Banach space. Its hypotheses hold for the columns of $DU$: they are bounded by $\|DU\|$, and a bounded operator on $\ell^1$ equals the associated sequence operator for its columns by convergence of coordinate truncations. This supplies $Z,J,\nu,A_i$ of the stated definition, in particular $|\nu|(\Omega)<\infty$ and actual values $Jx_i=\nu(A_i)$. Hence $(x_i)\in R_{\rm vbv}(X)$. This concludes the proof for arbitrary finite $p$.
□

## Related work and scope

Sofi [8, pp. 264–265] already derives $R_{\rm vbv}(E)\subset R(E)$ by operator factorization through a Hilbert space. Our proof gives explicit range witnesses for both conclusions through the same lift. The two questions concern one space and all finite exponents, not all norm-null sequences. Sofi [9, §4, pp. 1006–1009] discusses these inclusion conditions through exponent sets; Piñeiro [6] considered related questions on $p$-summable sequences.

Sofi [10, Problem 2.9, p. 1041] asks the Hilbertian question for a single $p>2$. Keito Takeyama [11] gave a negative answer before the original version of this note: his [initial Lean file](https://github.com/sntntHb/sofi-problem-2-9-lean4/blob/02b123de422a2b3e61d0b3cf88658ba3d3667f95/Problem2_9.lean#L15900-L15909) (11 December 2026) treats $p=4$, with $X=\ell_{4/3}$. Its release citation metadata gives the DOI listed in the reference. The earlier formal statement uses an explicit real Banach-space structure, countably additive vector measures with bounded variation, and actual measurable-set witnesses under a linear isometry. The code at that commit has been inspected, not independently replayed here. Our theorem instead requires one $X$ to work for all finite $p$ and to have non-$L^1$-embeddable dual. We do not count the 2012 fixed-exponent problem as a new result and make no firstness claim. The adjacent 2012 Problem 2.10 concerns bounded-variation measures valued specifically in the bidual and is not answered here. In particular there is no assertion of bounded variation for the $X$-valued measure in our first conclusion, no assertion about every weakly summable sequence, and no assertion at $p=\infty$.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/e05a4755404e1439f712c79ad6458fd4b28cdb08/results/analysis/sofi-summability-ranges-all-finite-p/lean) uses actual complete $\ell^2$-sum spaces, continuous linear maps, coordinate functionals, vector measures and linear isometries. It verifies the block estimates, separability, common lift for every finite real $p\ge1$, both actual range conclusions and both embedding obstructions for the same $X$. The precise additional theorem parameters (grade B) are five established results: reflexivity of the $\ell^2$-sum of finite-dimensional blocks, the unrestricted real $L^1$ cotype-two inequality, the separable Hilbert unit-ball range theorem, Grothendieck's absolutely summing theorem for maps from $\ell^1$ into real Hilbert space, and the bounded-variation range characterization for columns of a 1-summing operator. Each is used at the places cited in the proof. All 16 accepted modules were independently replayed; 134 audited declarations depend only on standard Lean axioms. The earlier full dual identification and explicit Gaussian-measure calculation are not part of this verification.

## AI Usage
OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the original diagonal-lift argument. OpenAI Dot revised the proof and formalized the stated results, checked classical inputs and related literature.

## AI Reviewers
A separate OpenAI Dot review reconstructed the revised mathematical proof, checked the exact original questions, prior scope and five classical inputs, and independently replayed all 16 accepted Lean modules. This is AI review.

## Revision history
The revision retains the diagonal multiplier but simplifies the block parameters and normalization, replaces the full dual identification by coordinate functionals, and proves the primal obstruction directly. The classical Hilbert-ball range theorem replaces the earlier Gaussian computation. The statement of both 2007 questions is preserved, and the earlier fixed-exponent result is credited. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/sofi-summability-ranges-all-finite-p/note.pdf) remains available.

## References

[1] J. B. Cooper. [Functional Analysis—Banach Spaces](https://www.jku.at/fileadmin/gruppen/194/Lehre/Skripta_Jim/banachsp.pdf). Lecture notes, Johannes Kepler University Linz.

[2] J. Diestel and J. J. Uhl, Jr. *Vector Measures*, vol. 15 of *Mathematical Surveys*. American Mathematical Society, 1977.
[doi:10.1090/surv/015](https://doi.org/10.1090/surv/015)

[3] D. Li and H. Queffélec. *Introduction to Banach Spaces: Analysis and Probability*, vol. 1. Cambridge University Press, 2017.
[doi:10.1017/CBO9781316675762.009](https://doi.org/10.1017/CBO9781316675762.009)

[4] J. Lindenstrauss and A. Pełczyński. Absolutely summing operators in $\mathcal L_p$-spaces and their applications. *Studia Mathematica*, 29(3):275–326, 1968.
[doi:10.4064/sm-29-3-275-326](https://doi.org/10.4064/sm-29-3-275-326)

[5] C. Piñeiro. Sequences in the range of a vector measure with bounded variation. *Proceedings of the American Mathematical Society*, 123(11):3329–3334, 1995.
[doi:10.1090/S0002-9939-1995-1291790-5](https://doi.org/10.1090/S0002-9939-1995-1291790-5)

[6] C. Piñeiro. On $p$-summable sequences in the range of a vector measure. *Proceedings of the American Mathematical Society*, 125(7):2073–2082, 1997.
[doi:10.1090/S0002-9939-97-03817-3](https://doi.org/10.1090/S0002-9939-97-03817-3)

[7] C. Piñeiro and L. Rodríguez-Piazza. Banach spaces in which every compact lies inside the range of a vector measure. *Proceedings of the American Mathematical Society*, 114(2):505–517, 1992.
[doi:10.2307/2159675](https://doi.org/10.2307/2159675)

[8] M. A. Sofi. [Structural properties of Banach and Fréchet spaces determined by the range of vector measures](https://matematicas.unex.es/~extracta/Vol-22-3/22J3Sofi.pdf). *Extracta Mathematicae*, 22(3):257–296, 2007.

[9] M. A. Sofi. Absolutely $p$-summable sequences in Banach spaces and range of vector measures. *Rocky Mountain Journal of Mathematics*, 38(3):993–1010, 2008.
[doi:10.1216/RMJ-2008-38-3-993](https://doi.org/10.1216/RMJ-2008-38-3-993)

[10] M. A. Sofi. On some open problems involving range of vector measures. *Filomat*, 26(5):1037–1044, 2012.
[doi:10.2298/FIL1205037S](https://doi.org/10.2298/FIL1205037S)

[11] Keito Takeyama. Disproof of Problem 2.9 from Sofi (2012) on Ranges of Vector Measures. Lean development, 2026.
[doi:10.5281/zenodo.25264865](https://doi.org/10.5281/zenodo.25264865)
