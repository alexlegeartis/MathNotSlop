# Original question

Garcia and Ross ask:

> Are the truncated Toeplitz operators with bounded symbols norm dense in $\mathcal T_u$? *Garcia and Ross (2011), Section 3, after Corollary 3.6. (Garcia and Ross 2011)*

Here $K_u=H^2\ominus uH^2$ for an inner function $u$; $\mathcal T_u$ denotes bounded truncated Toeplitz operators on $K_u$ with $L^2$ symbols. The norm is the operator norm. We use inner products linear in the first variable.

# Construction and localization

Let $\theta_n=2^{-n}$, $d_n=2^{-10n-20}$, $\epsilon_n=d_n^{3/2}$, and $\zeta_n=e^{i\theta_n}$, for integers $n\ge1$. Take the Blaschke product $u$ with ordered zero pairs $a_{n,\pm}=(1-\epsilon_n)e^{i(\theta_n\pm d_n)}$, in the order $1+,1-,2+,2-,\ldots$. They satisfy the Blaschke condition and accumulate only at $1$, so $u$ extends analytically and unimodularly through all $\zeta_n$. Let $f_n,g_n$ be the consecutive Takenaka–Malmquist vectors for the two zeros in pair $n$. These form an orthonormal basis of the model space $K_u$; on the circle their squared moduli are the Poisson kernels for $a_{n,+}$, $a_{n,-}$ respectively, since preceding factors have modulus one. Write $P_n$ for the orthogonal projection onto $\operatorname{span}(f_n,g_n)$.

Denote $p_a(\zeta)=(1-|a|^2)/|\zeta-a|^2$. At its own point $\zeta_n$, the two Poisson values are equal by reflection and their sum $D_n\ge \epsilon_n/d_n^2=d_n^{-1/2}$. In fact each numerator is at least $\epsilon_n$, and each denominator is at most $\epsilon_n^2+d_n^2\le2d_n^2$. At a different $\zeta_n$ the angular gap to either zero of pair $m\ne n$ is at least $2^{-\min(m,n)-2}$, since $|\theta_m-\theta_n|\ge2^{-\min(m,n)-1}$ and $d_m\le2^{-\min(m,n)-2}$. On the present range of radii $r=|a|\ge1/2$ and principal angular gap $v$, $|1-re^{iv}|^2\ge 2v^2/\pi^2\ge v^2/8$. Therefore the sum $E_n$ of all other Poisson values is at most $512\sum_{m\ge1}\epsilon_m4^m<\infty$, uniformly in $n$.

By the boundary reproducing kernel theorem (here $u$ is analytic through $\zeta_n$), $k_{\zeta_n}$ represents point evaluation and has squared norm $|u'(\zeta_n)|=D_n+E_n$; the last equality also follows by Parseval in the displayed basis. Let $v_n=k_{\zeta_n}/\|k_{\zeta_n}\|$ and $\ell_n=\|(I-P_n)v_n\|^2=E_n/(D_n+E_n)$. The above estimates give $\sum_n\ell_n<\infty$.

# Operator-norm separation

Since $P_n v_n$ are mutually orthogonal and have norm at most one, they form a Bessel sequence of bound one. The error sequence $(I-P_n)v_n$ is Bessel by $\sum_n\ell_n<\infty$ and Cauchy–Schwarz. Consequently $v_n$ is Bessel and $$\langle Ax,y\rangle=\sum_n\langle x,v_n\rangle\langle v_n,y\rangle$$ defines a bounded positive operator on $K_u$. This is the bounded form given by the point measure $\sum_n\|k_{\zeta_n}\|^{-2}\delta_{\zeta_n}$. To verify it really is a TTO with an $L^2$ symbol in the survey’s sense, use Sarason’s shift-invariance characterization (Sarason 2007, Theorem 4.1 and subsequent shift-invariance equivalence). For each $h$ with $h,zh\in K_u$, the boundary evaluation of $zh$ at $\zeta_n$ equals $\zeta_n h(\zeta_n)$, as follows from radial limits; hence the quadratic form gives $\langle A(zh),zh\rangle=\langle Ah,h\rangle$. This is exactly that characterization.

For $\langle A f_n,g_n\rangle$, the summand with $v_n$ has modulus $D_n/(2(D_n+E_n))\to1/2$. The sum of the other terms tends to zero: for each $m\ne n$ its modulus is at most $\tfrac12\|P_n v_m\|^2\le\tfrac12\ell_m$, and for fixed $m$, $\|P_n v_m\|\to0$ as $n\to\infty$ by orthogonality. Dominated convergence for series applies. Thus $|\langle A f_n,g_n\rangle|\to1/2$.

Let $I_n$ be the arc of angular radius $d_n/2$ around the argument of $a_{n,+}$. A Poisson kernel of radial width $\epsilon_n$ has mass $O(\epsilon_n/d_n)$ outside an arc of radius $d_n/2$ centered at its argument, by $p_a(e^{it})\lesssim\epsilon_n/|t-\arg a|^2$ for principal angular gaps. The same bound applies to $g_n$ inside $I_n$ since the two centers differ by $2d_n$. Cauchy–Schwarz on $I_n$ and its complement gives $\int |f_n g_n|\,dm=O((\epsilon_n/d_n)^{1/2})\to0$, where $m$ denotes normalized arc length. Thus for every bounded symbol $\varphi$, $|\langle A_\varphi^u f_n,g_n\rangle|\le\|\varphi\|_\infty\int|f_n g_n|\,dm\to0$. As the two test vectors are unit, $\|A-A_\varphi^u\|\ge 1/2$ for every $\varphi\in L^\infty$, and the same is true of its operator norm closure.

# A complemented quotient subspace

Write $\mathcal S_u$ for the norm closure of bounded-symbol TTOs. For $a=(a_n)\in\ell^\infty$, let $A_a=\sum_n a_n v_n\otimes v_n$ as a bounded form; Bessel gives $\|A_a\|\lesssim\|a\|_\infty$, and the same quadratic form argument gives $A_a\in\mathcal T_u$ (condition for a complex form is valid and can also follow by splitting into real and imaginary parts). The normalized cross tests $$Z_n(A)=\frac{\langle A f_n,g_n\rangle}{\langle f_n,v_n\rangle\langle v_n,g_n\rangle}$$ are bounded uniformly in $n$, since the denominator has modulus $D_n/(2(D_n+E_n))$ bounded away from zero. The same dominated off-block proof gives $Z_n(A_a)-a_n\to0$, and the bounded-symbol argument shows $Z_n(C)\to0$ for all $C\in\mathcal S_u$, by approximation and uniform bounds. To see $A_a\in\mathcal S_u$ when $a\in c_0$, approximate by finite sums in operator norm. A single rank-one $v_n\otimes v_n$ is the norm limit of bounded-symbol TTOs whose symbols are $\mathbf 1_{I}/(m(I)\|k_{\zeta_n}\|^2)$ for shrinking arcs $I$ centered at $\zeta_n$. Indeed, $u$ extends analytically across a neighborhood of $\zeta_n$; there $\zeta\mapsto k_\zeta$ is norm-continuous by the reproducing kernel formula and continuous extension of its mixed inner product across the diagonal (the diagonal is $|u'(\zeta)|$). The averaged kernel forms thus converge in norm to the indicated rank-one. We obtain bounded maps $\ell^\infty/c_0\to\mathcal T_u/\mathcal S_u\to\ell^\infty/c_0$ with composition the identity, so the first map embeds a complemented copy. This optional strengthening uses only the same packet estimates.

# Related Work

Baranov, Bessonov and Kapustin proved weak density, as recorded by Garcia and Ross (Garcia and Ross 2011, Corollary 3.6). Bessonov showed that every compact truncated Toeplitz operator lies in the norm closure of those with bounded symbols (Bessonov 2014, Lemma 3.5). Recent results characterize when all truncated Toeplitz operators actually have bounded symbols and construct trace-class operators with no bounded symbol (Looi 2026); these are distinct from separation in operator norm. The counterexample above is noncompact and tests norm separation directly.

# AI Usage

OpenAI Dot constructed the angular zero pairs and the Bessel family of normalized kernels, then used cross-test pairs with vanishing boundary-product norm to prove operator-norm separation and a complemented quotient subspace. No computational proof or proof assistant was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original norm-density question, the kernel and Toeplitz-form estimates, and the complemented quotient.





Bessonov, Roman V. 2014. “Fredholmness and Compactness of Truncated Toeplitz and Hankel Operators.” <https://arxiv.org/abs/1407.3466>.





Garcia, Stephan Ramon, and William T. Ross. 2011. “Recent Progress on Truncated Toeplitz Operators.” <https://arxiv.org/abs/1108.1858>.





Looi, Sam. 2026. “Bounded Symbols and One-Component Geometry.” <https://arxiv.org/abs/2610.31382>.





Sarason, Donald. 2007. “Algebraic Properties of Truncated Toeplitz Operators.” *Operators and Matrices* 1 (4): 491–526. <https://doi.org/10.7153/oam-01-29>.




