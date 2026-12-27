::: slopquestion
Can the interior of the spectrum of an operator on a Hilbert space always be removed in a superalgebra of its singly generated algebra?
:::

::: theorem
**Theorem 1**. *There is a bounded injective weighted shift $T$ on $\ell^2(\mathbb N_0)$ such that $A_T=\overline{\mathbb C[T]}$ satisfies $$\sigma_{A_T}(T)=\overline{\mathbb D}
=\left\{\lambda:\inf_{\|P\|=1,\,P\in A_T}\|(T-\lambda I)P\|=0\right\}.$$ In particular no point of this disk is removable by a unital Banach algebra extension.*
:::

# A subadditive cost

Let $\delta_j>0$ run through the positive rationals, each infinitely often, and $L_j=j$. Introduce integer denominations, starting with length $1$ at cost $1$. Recursively choose $N_j>L_j$, larger than all previous denominations, with $c_jN_j>1+\delta_jL_j$, where $c_j>0$ is the smallest previous cost per unit length. Add denominations $N_j+l$ at cost $1+\delta_j(L_j-l)$ for $0\le l\le L_j$.

Let $f(n)$ be the minimum cost of a multiset of denominations of total length $n$, with $f(0)=0$. These minima exist since length $1$ is available and the possibilities for fixed $n$ are finite. Concatenation gives subadditivity. Moreover $$f(N_j+l)=1+\delta_j(L_j-l)\qquad(0\le l\le L_j).$$ Indeed, later denominations are too long, and using only older ones costs more than $1+\delta_jL_j$. At most one current denomination can be used, since $2N_j>N_j+L_j$; its length is at most $N_j+l$, so its cost is at least the displayed value. The single denomination attains it.

Put $\alpha_n=e^{f(n)}$. Then $\alpha_0=1$, $\alpha_n\ge1$, and $\alpha_{m+n}\le\alpha_m\alpha_n$. Since $f(N_j+L_j)=1$, Fekete's lemma yields $\alpha_n^{1/n}\to1$.

# The shift and its spectrum

Define $Te_n=(\alpha_{n+1}/\alpha_n)e_{n+1}$ on the usual basis. Its positive weights are at most $\alpha_1=e$, so it is bounded and injective. For $k\ge0$, $$T^ke_m=\frac{\alpha_{m+k}}{\alpha_m}e_{m+k},\qquad\|T^k\|=\alpha_k.$$ The upper bound follows from submultiplicativity and orthogonal coordinates; equality holds on $e_0$. Thus the spectral radius in $A_T$ is one. Conjugation by the diagonal unitaries $e_m\mapsto e^{im\theta}e_m$ rotates $T$, hence its spectrum contains the unit circle. For $|\lambda|\le1$ and any polynomial $p$, $$|p(\lambda)|\le\max_{|z|=1}|p(z)|\le r_{A_T}(p(T))\le\|p(T)\|.$$ Evaluation at $\lambda$ extends to a bounded character on $A_T$. The spectrum is therefore the closed disk.

# Polynomial approximate divisors

Fix rational $\delta>0$ and $\lambda=e^{-\delta}$. Along the subsequence $\delta_j=\delta$ put $$P_j=\sum_{l=0}^{L_j-1}\lambda^{-l}T^{N_j+l}.$$ Since $\alpha_{N_j+l}=\alpha_{N_j}\lambda^l$, the $L_j$ nonzero coordinates of $P_je_0$ all equal $\alpha_{N_j}$. Thus $\|P_j\|\ge\sqrt{L_j}\alpha_{N_j}$. Cancellation leaves only the endpoint powers: $$(T-\lambda I)P_j=\lambda^{-(L_j-1)}T^{N_j+L_j}-\lambda T^{N_j}.$$ Its norm is at most $2\lambda\alpha_{N_j}$. The normalized product norm tends to zero as $L_j\to\infty$. Unitary rotation gives all points of radius $e^{-\delta}$, and their union is dense in the disk. The lower modulus $a\mapsto\inf_{\|b\|=1}\|ab\|$ is 1-Lipschitz by the triangle inequality, so it vanishes on the whole disk. Outside it, invertibility gives a positive lower bound.

In an extension with an equivalent induced norm, the normalized approximate divisors still have norms bounded below and products tending to zero. A bounded inverse of $T-\lambda I$ would contradict this. Invertibility outside the disk persists in every unital extension.

# Scope

Murphy and West already cite Shilov's weighted $\ell^1$ example in a general commutative Banach algebra. Our construction instead realizes the approximate divisors as polynomials of an actual Hilbert operator, with the original operator norm on its generated algebra, not the ambient full operator algebra. Read's inverse-producing extension theorem [@read] resolves a different question about removing the complement of the approximate-divisor spectrum.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the minimum-cost subadditive sequence and the Hilbert-space polynomial approximate divisors. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the two historical formulations, subadditivity, power norm identities, spectral argument and extension obstruction.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
