# A faithful cyclic representation not Naimark-related to a \*-representation (1977)

[Original question (1977)](https://msp.org/pjm/1977/72-1/pjm-v72-n1-p02-s.pdf#page=20). Barnes’s Question 1, §7, printed p.23, 1977. Counterexample satisfies even faithfulness, algebraic cyclicity and separable Hilbert space. It concerns a symmetric Banach \*-algebra, not a C\*-algebra; no irreducibility claim, no claim on the separate Questions 2–4, and no assertion concerning the corrected 1980 theorem.

A separable unital symmetric Banach \*-algebra has a faithful continuous unital algebraically cyclic representation on a separable Hilbert space, with Gelfand–Naimark-closed kernel, that is not Naimark-related to any Hilbert \*-representation. An exact cyclic-vector state criterion identifies why the global kernel condition is insufficient.

For a Banach $*$-algebra $A$, put $\gamma(a)=\sup_\rho\|\rho(a)\|$, where the supremum is over Hilbert-space $*$-representations. A representation $\pi$ is essential if no nonzero vector is annihilated by all $\pi(A)$. Naimark-relatedness to a $*$-representation $\rho$ means that there is a closed injective densely defined linear operator $V$ from the representation space into the Hilbert space of $\rho$, with dense range and $\pi(A)$-invariant domain, such that $V\pi(a)x=\rho(a)Vx$ on that domain. These are the definitions used in (see barnes). In particular the question does not require irreducibility.

### Theorem
There is a separable unital symmetric Banach $*$-algebra $A$ with faithful Gelfand--Naimark norm and continuous isometric involution, and a continuous unital faithful algebraically cyclic representation $\pi$ on a separable Hilbert space, such that $\pi$ is not Naimark-related to any $*$-representation of $A$.

### Dense invariant domains
We first record an elementary observation. Suppose $\pi$ is a continuous unital representation of a unital Banach algebra on a Banach space $X$, and $\pi(A)x_0=X$ for some $x_0$. The orbit map $a\mapsto\pi(a)x_0$ is bounded and surjective. By the open mapping theorem, the image of $\{1+b:\|b\|<1\}$ contains a neighbourhood of $x_0$. If $D\subset X$ is a dense invariant linear subspace, choose $y=\pi(1+b)x_0\in D$ from this neighbourhood. Since $1+b$ is invertible, invariance gives $x_0=\pi((1+b)^{-1})y\in D$ and hence $D=X$. Thus any closed Naimark intertwiner for an algebraically cyclic unital representation has full domain (and is then bounded). This need not follow from topological cyclicity alone.

### The algebra
Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ and $W=W^{2,2}(\mathbb T;\mathbb C)$. Fourier series and their first derivatives converge uniformly for $f\in W$ by Cauchy--Schwarz, since
$$
 \sum_{n\in\mathbb Z}(1+n^2)^{-2}<\infty,\qquad
 \sum_{n\in\mathbb Z}n^2(1+n^2)^{-2}<\infty.
$$
Thus $W$ embeds continuously into $C^1(\mathbb T)$. The product rule and these bounds give $\|fg\|_W\le C\|f\|_W\|g\|_W$. Indeed terms involving first derivatives are bounded, and those involving second derivatives have an $L^2$ factor and a bounded factor.

Take $A=M_2(W)$ with pointwise multiplication and adjoint, using the matrix Sobolev norm multiplied by a fixed constant large enough to be submultiplicative. It is a separable unital Banach $*$-algebra and adjoint is isometric. Its inclusion into $C(\mathbb T,M_2)$ is dense and inverse-closed. To see the latter, if $a(t)$ is invertible for every $t$, its determinant $f$ belongs to $W$ and is bounded away from zero. The reciprocal lies in $W$, because its first derivative is $-f'/f^2$ and
$$
 (1/f)''=2(f')^2/f^3-f''/f^2
$$
belongs to $L^2$ (the identities also hold for weak derivatives). The matrix inverse is $\operatorname{adj}(a)/f$, so belongs to $A$. Spectra in $A$ and $C(\mathbb T,M_2)$ therefore agree. In particular, $\sigma_A(a^*a)\subset[0,\infty)$, which proves symmetry.

For any $*$-representation $\rho$, spectral inclusion gives
$$
 \|\rho(a)\|^2=r(\rho(a^*a))
 \le r_A(a^*a)=\max_{t\in\mathbb T}\|a(t)\|^2.
$$
For a nonunital representation one can first restrict to $\rho(1)H$, since it is zero on the orthogonal complement. Evaluations at points of the circle are $*$-representations, so
$$
 \gamma(a)=\max_{t\in\mathbb T}\|a(t)\|.
 
$$
In particular $\gamma$ is a norm, with completion $C(\mathbb T,M_2)$.

### A faithful cyclic representation
On the separable Hilbert space
$$
 X=W^{2,2}(\mathbb T;\mathbb C^2)\oplus\mathbb C^2\oplus\mathbb C^2
$$
define
$$
 \pi(a)(u,v,w)=(au,\ a(0)v,\ a'(0)v+a(0)w).
$$
The product estimates and continuous evaluation of values and first derivatives prove continuity. The identity $(ab)'(0)=a'(0)b(0)+a(0)b'(0)$ proves the representation law, and $\pi(1)=I$. Thus $\pi$ is essential. If $\pi(a)=0$, apply the first component to constant coordinate-vector functions; both columns of $a$ vanish identically, so $\pi$ is faithful. Its kernel is therefore $\gamma$-closed.

Let $e_1,e_2$ be the coordinate vectors in $\mathbb C^2$ and put $x_0=(e_1,e_2,0)$, using a constant function in its first component. The orbit $\pi(a)x_0$ consists of the first column of $a$, the second column at zero, and the derivative of the second column at zero. Given any $(u,v,w)\in X$, take $a$ with first column $u$ and second column $v+w\sin t$. This gives $\pi(a)x_0=(u,v,w)$, proving algebraic cyclicity.

### Obstruction to an intertwiner
Suppose $V$ were a Naimark intertwiner from $\pi$ to a Hilbert-space $*$-representation $\rho$. The dense invariant domain observation gives $x_0\in\mathcal D(V)$ and indeed $\mathcal D(V)=X$. Let $a_n(t)$ be the matrix with first column zero and second column $(\sin(nt)/n)e_2$. Then $\gamma(a_n)\le1/n$ by the displayed formula for $\gamma$, but
$$
 \pi(a_n)x_0=(0,0,e_2)=:y\ne0
$$
for every $n$. Intertwining gives $Vy=\rho(a_n)Vx_0$, whence
$$
 \|Vy\|\le\gamma(a_n)\|Vx_0\|\longrightarrow0.
$$
This contradicts injectivity of $V$ and completes the counterexample.

### The algebraically cyclic criterion
More generally, let $\pi$ be a nonzero continuous unital algebraically cyclic representation of a unital Banach $*$-algebra with continuous involution. Fix a cyclic vector $x_0$ and let $I_0=\{a:\pi(a)x_0=0\}$. Let $B$ be the universal $C^*$-completion of $A/\ker\gamma$, with canonical map $j:A\to B$. Then $\pi$ is Naimark-related to a $*$-representation if and only if a state $\omega$ on $B$ satisfies
$$
 I_0=\{a\in A:\omega(j(a)^*j(a))=0\}.
$$
In fact, a Naimark intertwiner $V$ is everywhere defined by the preceding observation, and its target representation extends to $B$ by the definition of $\gamma$. The normalized vector functional of $Vx_0$ is the required state, by injectivity and intertwining. Conversely, for the GNS representation $(\rho_\omega,H_\omega,\xi_\omega)$ of $\omega$, define
$$
 V(\pi(a)x_0)=\rho_\omega(j(a))\xi_\omega .
$$
The equality of kernels makes $V$ well-defined and injective; cyclicity in the GNS construction and density of $j(A)$ give dense range. The estimate $\|V(\pi(a)x_0)\|\le\gamma(a)\le C_A\|a\|$, together with the open mapping theorem for the orbit map, proves boundedness. The intertwining is immediate.

In our example, $I_0$ consists of matrices whose first column vanishes identically and whose second column has zero value and first derivative at zero. It is not $\gamma$-closed: take first column zero and second column $(\sin t-\sin(nt)/n)e_2$, converging uniformly to $\sin t\,e_2$, whose derivative at zero is nonzero. Thus the representation kernel is $\gamma$-closed but the cyclic vector annihilator is not. This identifies the distinction needed by the original question.

### Related work and scope
Barnes's Theorem~1 in (see barnes) uses a state construction for algebraically irreducible representations, and Lemma~2 concerns $\gamma$-closed left ideals of separable algebras. The cyclic criterion above extends the state construction using the dense invariant domain observation; GNS itself is classical. In his later correction (see correction), Barnes identifies a gap in the closability argument of his 1977 Theorem~3 and proves, among other results, an affirmative theorem for essential cyclic representations of $C^*$-algebras on separable Hilbert spaces. Our algebra is a proper dense Banach $*$-subalgebra of its $C^*$-completion; the representation need not be irreducible. The counterexample does not conflict with those results and does not rely on the withdrawn argument. Only the general Question~1 is answered here.

For complete bibliographic details, see [the note](note.pdf) and [bibliography](refs.bib).

## AI Usage

An OpenAI research agent derived the dense-domain observation, the matrix Sobolev representation using first derivatives, the intertwining obstruction, and the cyclic-vector state criterion, and checked the exact question and related literature.

## AI Reviewers

An independent OpenAI mathematical reviewer verified the original question, symmetry and Gelfand–Naimark norm, representation and cyclicity, closed-intertwining obstruction, and state criterion. No formal verification is claimed.
