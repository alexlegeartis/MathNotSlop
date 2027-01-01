# A faithful irreducible representation not Naimark-related to a $*$-representation (1977)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 27 December 2026; revised 1 January 2027.

**Abstract.** We give a negative answer to a question of Barnes (1977): a continuous irreducible Banach representation need not be Naimark-related to a $*$-representation even when both representations are faithful. We represent the analytic Wiener algebra using a quasinilpotent operator of Read. Bernstein polynomials with a fixed cutoff show that such an operator cannot be intertwined with a bounded self-adjoint operator by a closed injective densely defined operator with dense range unless both operators vanish.

For a Banach $*$-algebra $A$, Barnes [3, p. 7] calls a representation irreducible if its only closed invariant subspaces are zero and the whole representation space; algebraic irreducibility is a different condition. A representation $\pi$ on $X$ is Naimark-related to $\rho$ on $H$ if a closed injective densely defined linear operator $V:X\supset\mathcal D(V)\to H$ has dense range, a $\pi(A)$-invariant domain and satisfies [3, p. 5]
$$
V\pi(a)x=\rho(a)Vx\qquad (a\in A,\ x\in\mathcal D(V)).
$$
Here representations take values in bounded linear operators; a $*$-representation acts on a complex Hilbert space and preserves the involution.

> If the kernel of a continuous irreducible Banach representation $\pi$ of a Banach $*$-algebra $A$ is the kernel of a $*$-representation of $A$, must $\pi$ be Naimark-related to a $*$-representation?
>
> [Barnes, §7, Question 4, p. 24](https://msp.org/pjm/1977/72-1/pjm-v72-n1-p02-s.pdf#page=21) [3] (paraphrased).

We show that this fails even for two faithful representations of a commutative algebra.

**Theorem.** There is a commutative separable unital complex Banach $*$-algebra with a faithful continuous unital irreducible representation on a separable Banach space and a faithful continuous unital Hilbert-space $*$-representation, but the first representation is not Naimark-related to any Hilbert-space $*$-representation.

*Proof.* The idea is to represent a self-adjoint algebra generator by a nonzero quasinilpotent operator with no nontrivial closed invariant subspace. The matching Hilbert-space representation will be faithful as well, but in any $*$-representation the same generator must act self-adjointly. We first construct the two representations and then show that these two types of operator cannot be intertwined by a closed injective operator with dense domain and dense range.

### The two representations

Let $X=\ell^1(\mathbb N_0,\mathbb C)$. By Read's theorem [9] there is a bounded nonzero quasinilpotent operator $T$ on $X$ without any nonzero proper closed invariant subspace; see Troitsky [11, arXiv v1 p. 1] and Tcaciuc [10, arXiv v2 p. 10]. Multiplication by the positive scalar $1/(1+\|T\|)$ preserves both properties, so we may assume $\|T\|<1$. Its kernel is closed and invariant, and it is not the whole space because $T\ne0$; thus $T$ is injective.

We use the analytic Wiener algebra
$$
A=\left\{f(z)=\sum_{j\ge0}a_jz^j:\ \sum_{j\ge0}|a_j|<\infty\right\},
 \qquad \|f\|_A=\sum_{j\ge0}|a_j|.
$$
This is the classical commutative unital Banach algebra $W^+$ [7, p. 220], with pointwise product, equivalently convolution of the Taylor coefficients. Complex conjugation of coefficients defines an involution $f^*(z)=\overline{f(\overline z)}$. The coefficient norm makes this involution isometric. The algebra is isometric as a normed vector space to complex $\ell^1$, which is separable: sequences with finite support are dense by convergence of the defining absolutely summable series, and rational real and imaginary parts approximate any finite set of coordinates. The generator $u(z)=z$ satisfies $u^*=u$ and $\|u\|_A=1$.

Set
$$
\pi(f)=\sum_{j\ge0}a_jT^j .
$$
Absolute convergence follows from $\|T\|\le1$; the bound $\|\pi(f)\|\le\|f\|_A$ and the Cauchy-product formula give a continuous unital algebra representation. Every closed subspace invariant under $\pi(A)$ is invariant under $\pi(u)=T$, so $\pi$ is irreducible.

We check faithfulness explicitly. For $f\ne0$, let $k$ be the first index with $a_k\ne0$, and write $f(z)=z^k(a_k+zh(z))$, where $h\in A$. If $\pi(f)=0$, then, with $U=-a_k^{-1}\pi(h)$,
$$
T^k=T^kTU .
$$
Since $U$ commutes with $T$, iteration gives $T^k=T^k(TU)^r$ for every positive integer $r$. The Gelfand spectral-radius formula [5, Theorem 3.1.30], $r(T)=\lim_{n\to\infty}\|T^n\|^{1/n}=0$, implies that for every $s>0$, $\|T^r\|\le s^r$ for all sufficiently large $r$. Taking $s=(1+\|U\|)^{-1}$, we have $s\|U\|<1$ and hence
$$
\|(TU)^r\|\le\|T^r\|\|U\|^r\le(s\|U\|)^r<1
$$
for sufficiently large positive $r$. The equality $T^k=T^k(TU)^r$ now forces $T^k=0$. This contradicts injectivity of $T$ on the nonzero space $X$, also when $k=0$. Thus $\pi$ is faithful.

For the Hilbert-space representation, let $H_0=\ell^2(\mathbb N_0,\mathbb C)$ and let $D$ be the diagonal operator with entries $z_i=1/(i+1)$, $i\ge0$. It is self-adjoint and has norm at most one. Define
$$
\rho_0(f)=\sum_{j\ge0}a_jD^j.
$$
The same absolute convergence and Cauchy-product argument gives a continuous unital algebra representation. Since $D=D^*$, the adjoint of the series is obtained by conjugating the coefficients, so $\rho_0(f^*)=\rho_0(f)^*$.

If $\rho_0(f)=0$, application to the $i$-th coordinate vector gives $f(z_i)=0$ for every $i$. We show directly that all coefficients vanish. Suppose $a_0,\ldots,a_{k-1}=0$, with no condition when $k=0$. Division by the nonzero scalar $z_i^k$ gives
$$
|a_k|=\left|\sum_{j>k}a_j z_i^{j-k}\right|
 \le z_i\sum_{j>k}|a_j|.
$$
Letting $i\to\infty$ gives $a_k=0$. Induction proves $f=0$. Thus $\rho_0$ is also faithful, and the kernels of the two representations agree.

It remains to exclude Naimark-relatedness; for this we prove the following statement for arbitrary complex Banach and Hilbert spaces.

### The closed-intertwining obstruction

**Lemma.** Let $T\in\mathcal B(X)$ be quasinilpotent and $S\in\mathcal B(H)$ self-adjoint on a complex Hilbert space. Suppose $V:X\supset\mathcal D(V)\to H$ is a closed injective linear operator with dense domain and dense range, its domain is $T$-invariant, and $VTx=SVx$ on that domain. Then $T=S=0$.

If $S=0$, the intertwining identity and injectivity give $Tx=0$ on the dense domain; boundedness gives $T=0$. If $S\ne0$, divide both operators by $\|S\|$, preserving the hypotheses and quasinilpotence, so that $\|S\|=1$. We seek polynomials that tend to zero in operator norm at $T$ but not at $S$. The high-degree terms should decay at a quasinilpotent operator, whereas the norm of the self-adjoint operator is attained on its spectrum.

For $0\le y\le1$, put $\psi(y)=(y-1/2)_+$. At even positive indices $n=2m$, set
$$
p_{2m}(t)=\sum_{j=0}^{2m}\binom{2m}{j}\psi(j/(2m))t^{2j}(1-t^2)^{2m-j}.
$$
These are the Bernstein approximations to $\psi$, composed with $t\mapsto t^2$. By the Bernstein approximation theorem, $p_{2m}$ converges uniformly on $[-1,1]$ to $\psi(t^2)$. The bounded self-adjoint continuous functional calculus [8, Theorem 2.1.13] therefore gives
$$
p_{2m}(S)\longrightarrow\psi(S^2)
$$
in operator norm. This limit is nonzero: the spectrum of $S$ is real and compact, and because $\|S\|=1$, it contains a point $t$ with $|t|=1$. At that point $\psi(t^2)=1/2$, and the calculus is isometric.

At $T$, write $B=\|I-T^2\|$. The cutoff $\psi(j/(2m))$ vanishes for $j\le m$, and otherwise it lies between zero and one. Put $s=1/(2(1+B))$. By the spectral-radius formula, for all sufficiently large $m$ and every $j>m$ we have $\|T^{2j}\|\le s^{2j}\le s^{2m}$. Consequently, without expanding the factors $I-T^2$,
$$
\begin{aligned}
 \|p_{2m}(T)\|
 &\le s^{2m}\sum_{j=0}^{2m}\binom{2m}{j} B^{2m-j}\\
 &=((1+B)s)^{2m}=2^{-2m}\longrightarrow0 .
 \end{aligned}
$$
This is why the cutoff at $1/2$ and the even indices are useful: every nonvanishing term contains $T^{2j}$ with $2j>2m$.

The invariant domain and the intertwining identity give, for each $x\in\mathcal D(V)$,
$$
p_{2m}(T)x\in\mathcal D(V),\qquad
 Vp_{2m}(T)x=p_{2m}(S)Vx .
$$
The first components tend to zero and the second to $\psi(S^2)Vx$. Closedness of the graph of $V$ forces $(0,\psi(S^2)Vx)$ to lie in that graph, hence $\psi(S^2)Vx=0$. Density of the range and boundedness of $\psi(S^2)$ imply $\psi(S^2)=0$, contradicting the nonzero limit. This establishes the lemma.

Returning to our representations, suppose some Hilbert-space $*$-representation $\rho$ were Naimark-related to $\pi$. Its value on the self-adjoint generator, $S=\rho(u)$, is self-adjoint and the Naimark operator intertwines $T=\pi(u)$ with $S$. The lemma forces $T=0$, a contradiction. This argument does not require the target representation to be unital; indeed the intertwining identity at the unit and density of the range would force $\rho(1)=I$ anyway. This proves the theorem. $\square$

## Related work and scope

The counterexample does not fall under the symmetry hypothesis of Barnes's Theorem 1 [3, p. 9], which concerns algebraically irreducible representations of symmetric Banach $*$-algebras. For completeness, the spectrum of $u$ in $A$ is precisely the closed unit disk. Every point of that disk is the image of $u$ under a character (evaluation at that point), and the reverse inclusion follows from $\|u\|_A=1$. In particular $u$ is self-adjoint with nonreal spectrum, and more directly evaluation at $i$ gives $-1\in\sigma_A(u^*u)$, violating symmetry in its usual nonnegative-spectrum formulation.

Earlier work also uses invariant-subspace-free operators to construct irreducible representations. Kuznetsova and Molitor-Braun [6, §9] use Read's quasinilpotent operator to represent symmetric weighted convolution algebras by integrating $e^{xT}$; they credit Atzmon's earlier work on abelian group representations [1]. Atzmon [2, p. 1407] records the construction of an irreducible representation of $\mathbb Z$ on $\ell^1$ using Read's earlier invariant-subspace counterexample. The 2012 construction establishes topological irreducibility, not the matched faithful $*$-representation and closed-intertwining obstruction proved here.

The answer concerns Barnes's Question 4, not the separate Naimark-relatedness question for $C^*$-algebras or the Hilbert-space invariant-subspace problem. Read's existence theorem is an input. Its publisher abstract confirms the quasinilpotent invariant-subspace-free construction, and Troitsky and Tcaciuc explicitly identify the $\ell^1$ setting; Read's full article was not accessible. Barnes's 1980 correction [4, p. 397] concerns Theorem 3 and a cyclic $C^*$-algebra result, not Question 4.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/85d918ef42191c5a6f5fdd6d6c5919c48619ba21/results/analysis/barnes-irreducible-faithful-banach-naimark-relatedness-counterexample/lean) verifies the theorem on the actual complex Banach and Hilbert spaces $\ell^1$ and $\ell^2$, including the two faithful representations, star preservation, irreducibility, equal kernels, and exclusion of every possibly unbounded closed injective dense-range intertwiner with dense invariant domain. The closed-intertwining lemma holds for arbitrary complex Banach and Hilbert spaces; the disk spectrum, nonsymmetry and forced target unitality are also checked.

Four established results remain explicit inputs: the classical analytic Wiener algebra with its coefficient realization [7, p. 220]; Read's existence theorem [9]; the Gelfand spectral-radius formula [5, Theorem 3.1.30]; and the isometric continuous functional calculus for self-adjoint operators [8, Theorem 2.1.13]. The involution, separability, representation maps, decay and closed-graph argument are proved from these. The generic [Gelfand formula](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L133) and [self-adjoint calculus](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean#L183) already have Mathlib formalizations, treated as theorem inputs rather than imported in the checked development. Mathlib's [Bernstein approximation theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Bernstein.lean#L182) is imported and used. Fourteen modules were independently replayed; twelve axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the reduction to Read's operator, the closed-intertwining obstruction, revised constructions and formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying fourteen modules. This is not human peer review.

## Revision history

This revision replaces the interval multiplication representation with a diagonal representation and uses one fixed cutoff in the Bernstein argument. The faithfulness argument is simplified and formal verification and prior credits are added. The theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/barnes-irreducible-faithful-banach-naimark-relatedness-counterexample/note.pdf).

## References

1. Aharon Atzmon. Irreducible representations of abelian groups. In Pierre Eymard and Jean-Paul Pier (eds.), *Harmonic Analysis*, Lecture Notes in Mathematics 1359, pp. 83–92. Springer, 1988. [doi:10.1007/BFb0086589](https://doi.org/10.1007/BFb0086589)

2. Aharon Atzmon. Reducible representations of abelian groups. *Annales de l’Institut Fourier* 51(5):1407–1418, 2001. [doi:10.5802/aif.1859](https://doi.org/10.5802/aif.1859)

3. Bruce A. Barnes. When is a representation of a Banach $*$-algebra Naimark-related to a $*$-representation? *Pacific Journal of Mathematics* 72(1):5–25, 1977. [doi:10.2140/pjm.1977.72.5](https://doi.org/10.2140/pjm.1977.72.5)

4. Bruce A. Barnes. Representations Naimark-related to $*$-representations; a correction. *Pacific Journal of Mathematics* 86(2):397–402, 1980. [doi:10.2140/pjm.1980.86.397](https://doi.org/10.2140/pjm.1980.86.397)

5. John M. Erdman. [Lecture Notes on Operator Algebras](https://web.pdx.edu/~erdman/OpAlg/operator_algebras_pdf.pdf), 2011.

6. Yulia Kuznetsova and Carine Molitor-Braun. Harmonic analysis of weighted $L^p$-algebras. *Expositiones Mathematicae* 30(2):124–153, 2012. [doi:10.1016/j.exmath.2012.01.002](https://doi.org/10.1016/j.exmath.2012.01.002) · [arXiv:1103.3610v1](https://arxiv.org/abs/1103.3610v1)

7. Raymond Mortini and Michael von Renteln. Ideals in the Wiener algebra $W^+$. *Journal of the Australian Mathematical Society, Series A* 46(2):220–228, 1989. [doi:10.1017/S1446788700030688](https://doi.org/10.1017/S1446788700030688)

8. Gerard J. Murphy. *$C^*$-Algebras and Operator Theory*. Academic Press, 1990. [doi:10.1016/C2009-0-22289-6](https://doi.org/10.1016/C2009-0-22289-6)

9. C. J. Read. Quasinilpotent operators and the invariant subspace problem. *Journal of the London Mathematical Society* 56(3):595–606, 1997. [doi:10.1112/S0024610797005486](https://doi.org/10.1112/S0024610797005486)

10. Adi Tcaciuc. On quasinilpotent operators and the invariant subspace problem. *Journal of Mathematical Analysis and Applications* 477(1):187–195, 2019. [doi:10.1016/j.jmaa.2019.04.026](https://doi.org/10.1016/j.jmaa.2019.04.026) · [arXiv:1805.03277v2](https://arxiv.org/abs/1805.03277v2)

11. Vladimir G. Troitsky. On the modulus of C. J. Read’s operator. *Positivity* 2(3):257–264, 1998. [doi:10.1023/A:1009790722046](https://doi.org/10.1023/A:1009790722046) · [arXiv:math/9805124v1](https://arxiv.org/abs/math/9805124v1)
