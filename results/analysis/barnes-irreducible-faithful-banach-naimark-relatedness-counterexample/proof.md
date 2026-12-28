# A faithful irreducible representation not Naimark-related to a \*-representation (1977)

[Original source](https://msp.org/pjm/1977/72-1/pjm-v72-n1-p02-s.pdf#page=21). Barnes’s Question 4, §7, printed p.24, 1977. The source imposes no symmetry or Hilbert-space assumption on the given Banach representation, and irreducibility means absence of nonzero proper closed invariant subspaces. This is separate from Question 1 about symmetric Banach \*-algebras and essential representations. No claim about algebraic irreducibility, C\*-algebras, Hilbert-space invariant subspaces, or Questions 2–3.

Barnes defines irreducibility by the absence of nontrivial \emph{closed} invariant subspaces; algebraic irreducibility is a different condition. Naimark-relatedness of a representation $\pi$ on $X$ to a representation $\rho$ on $H$ means that there is a closed injective densely defined linear operator $V:X\supset\mathcal D(V)\to H$ with dense range, $\pi(A)$-invariant domain, and
$$
 V\pi(a)x=\rho(a)Vx\qquad (a\in A,\ x\in\mathcal D(V)).
$$
These definitions are given on pp.~5 and~7 of (see barnes).

### Theorem
There is a commutative separable unital complex Banach $*$-algebra $A$ admitting a faithful continuous unital irreducible representation $\pi$ on a separable Banach space and a faithful unital Hilbert-space $*$-representation, but $\pi$ is not Naimark-related to any Hilbert-space $*$-representation.

### The algebra and its representations
We invoke Read's theorem (see read) that a bounded quasinilpotent operator with no nontrivial closed invariant subspace exists on complex $\ell^1$; see also (see tcaciuc, p.~10 of the preprint). Fix such an operator $T$ on $X=\ell^1$ and rescale it by a positive constant so that $\|T\|<1$. It remains quasinilpotent and irreducible. It cannot be nilpotent, since a nonzero nilpotent has a nonzero proper invariant kernel, while the zero operator has all subspaces invariant.

Let $A$ be the analytic Wiener algebra
$$
 A=\left\{ f(z)=\sum_{j=0}^\infty a_jz^j:
               \|f\|_A=\sum_{j=0}^\infty |a_j|<\infty\right\},
 \qquad f^*(z)=\overline{f(\overline z)} .
$$
This is a separable unital commutative Banach $*$-algebra by the absolutely summable convolution product and the isometric coefficient-conjugation involution. Its generator $u(z)=z$ satisfies $u^*=u$ and $\|u\|_A=1$.

Define
$$
 \pi(f)=\sum_{j=0}^\infty a_j T^j.
$$
The series is absolutely convergent in operator norm, and $\pi$ is a contractive unital algebra representation. Every closed $\pi(A)$-invariant subspace is invariant for $\pi(u)=T$, so $\pi$ is irreducible.

To see faithfulness, if $f\ne0$, write $f(z)=z^k g(z)$ at its first nonzero Taylor coefficient. Then $g\in A$, $g(0)\ne0$, and $g(T)=g(0)I+T h(T)$ with $h(z)=(g(z)-g(0))/z\in A$. Since $h(T)$ commutes with $T$,
$$
 r(T h(T))\le r(T)\|h(T)\|=0 .
$$
Thus $g(T)$ is invertible. If $\pi(f)=T^k g(T)=0$, then $T^k=0$, a contradiction. This proves $\ker\pi=\{0\}$.

On $L^2([-1,1])$, let $\rho_0(f)$ be multiplication by the restriction of $f$ to the real interval. It is a bounded unital $*$-representation: $f^*(t)=\overline{f(t)}$ there and $\|\rho_0(f)\|\le\|f\|_A$. It is faithful because a continuous analytic Wiener function vanishing almost everywhere on the real interval vanishes there everywhere and then vanishes identically by analytic uniqueness. In particular $\ker\rho_0=\ker\pi=\{0\}$.

### Closed-intertwining obstruction
We prove the following lemma. Let $T\in\mathcal B(X)$ be quasinilpotent, $S\in\mathcal B(H)$ self-adjoint on a Hilbert space, and $V:X\supset\mathcal D(V)\to H$ a closed injective linear operator with dense domain and dense range. If $T\mathcal D(V)\subset\mathcal D(V)$ and $VT x=SVx$ on this domain, then $T=S=0$.

Rescale $T,S$ by a common positive constant so that $\|S\|\le1$. For fixed $\alpha\in(0,1)$ put $\psi(y)=(y-\alpha)_+$ on $[0,1]$ and set
$$
 p_n(t)=\sum_{j=0}^n \psi(j/n)\binom nj\,t^{2j}(1-t^2)^{n-j}.
$$
Uniformly on $[-1,1]$, $p_n(t)\to\psi(t^2)$. Indeed $p_n(t)$ is the expectation of $\psi(J/n)$ for a binomial variable $J$ with parameters $n,t^2$. The Lipschitz bound gives
$$
 |p_n(t)-\psi(t^2)|\le \mathbb E|J/n-t^2|
 \le \frac{1}{2\sqrt n}.
$$
Every nonzero summand has $j>\alpha n$, so its lowest monomial degree is greater than $2\alpha n$. The sum of the absolute monomial coefficients, including the expansion of all summands, is at most
$$
 \sum_{j=0}^n \binom nj 2^{n-j}=3^n.
$$
Choose $0<s<1$ so that $3s^{2\alpha}<1$. Quasinilpotence gives $\|T^m\|\le s^m$ for all sufficiently large $m$. Applying this to each monomial for sufficiently large $n$ yields
$$
 \|p_n(T)\|\le 3^n s^{2\alpha n}\longrightarrow0.
$$
On the other hand, self-adjoint functional calculus gives $p_n(S)\to\psi(S^2)$ in operator norm. For every $x\in\mathcal D(V)$, the invariant domain and intertwining identity imply
$$
 p_n(T)x\in\mathcal D(V),\qquad
 Vp_n(T)x=p_n(S)Vx.
$$
The left input tends to zero and the right output tends to $\psi(S^2)Vx$. Closedness of $V$ forces $\psi(S^2)Vx=0$. Dense range of $V$ gives $\psi(S^2)=0$. This holds for every $\alpha\in(0,1)$, and $(y-\alpha)_+\to y$ uniformly on $[0,1]$ as $\alpha\downarrow0$. Hence $S^2=0$, so $S=0$. Injectivity of $V$ now gives $Tx=0$ on its dense invariant domain, and boundedness implies $T=0$. This proves the lemma.

### End of the proof
Suppose $\pi$ were Naimark-related to a Hilbert-space $*$-representation $\rho$ via $V$. Even if $\rho$ is not initially assumed unital, $\rho(1)Vx=V\pi(1)x=Vx$ on $\mathcal D(V)$, so density of range implies $\rho(1)=I$. Then $S=\rho(u)$ is self-adjoint, and unital spectral inclusion gives $\sigma(S)\subset\sigma_A(u)\subset\overline{\mathbb D}$. In particular $\|S\|\le1$. The intertwining assumptions for $u$ are precisely those in the lemma. It follows that $T=0$, contradicting the choice of Read's operator. Hence no such $V$ exists.

### Related work and scope
The proof uses Read's 1997 invariant-subspace counterexample as a classical theorem, not as a new construction. Its publisher abstract states the quasinilpotent invariant-subspace-free result, and Tcaciuc's preprint (see tcaciuc, p.~10) explicitly records the $\ell^1$ setting. Read's full article was not accessible during the source check. Barnes's Theorem~1 in (see barnes) treats symmetric algebras and algebraically irreducible representations. Neither restriction occurs in Question~4. Indeed the present algebra is not symmetric, since the self-adjoint generator $u$ has spectrum $\overline{\mathbb D}$ (point evaluations yield the inclusion of the disk, and $\|u\|_A=1$ gives the other inclusion). Barnes's 1980 correction (see correction) concerns a different theorem and a cyclic $C^*$-algebra result. Neither is used. The result answers Question~4 only; it is not an assertion about the separate Naimark problem on $C^*$-algebras or about the Hilbert-space invariant-subspace problem.

## AI Usage

An OpenAI research agent derived the reduction (faithful analytic Wiener-algebra representation of Read's operator), the high-order Bernstein polynomial obstruction to closed intertwiners, and the complete proof, and inspected the question and related literature. Read's classical existence theorem is an external mathematical input.

## AI Reviewers

An independent OpenAI mathematical reviewer checked the original question, faithfulness and irreducibility, the high-order polynomial estimates, the closed-graph obstruction and related sources. No formal verification is claimed.
