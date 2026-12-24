# Reflectionless Cantor Measures Are Not Critical for Any Compact Polar Set

Primary: [Martinez-Finkelshtein–Rakhmanov (2008), Van Assche Problem 5.1. Finite-energy equilibrium of a fat Cantor set is reflectionless but not critical for any compact polar set.](https://wis.kuleuven.be/analyse/members/walter/jatopen-problems.pdf#page=13). Full references: [refs.bib](refs.bib).

## The question

For a measure $\mu$ on the plane put $$E(\mu)=\iint\log(1/|x-y|)\,d\mu(x)d\mu(y).$$ Van Assche [Van Assche](https://wis.kuleuven.be/analyse/members/walter/jatopen-problems.pdf) (Problem 5.1, manuscript pp. 12--13) asks whether every reflectionless measure of finite energy is $A$-critical for some compact polar set $A$. Criticality means vanishing first variation of $E$ under $z\mapsto z+th(z)$ for every globally $C^1$ field $h$ vanishing on $A$. Reflectionlessness means the principal-value Cauchy transform vanishes $\mu$-almost everywhere. The question also appears as Conjecture 5.13 in [Martínez-Finkelshtein–Rakhmanov](https://arxiv.org/abs/0902.0193v3).

## The analytic obstruction

Let $\mu$ be a finite positive nonzero compactly supported real measure of finite logarithmic energy. Define $C(z)=\int(z-x)^{-1}d\mu(x)$, and let $S$ be the closed set where the a.e. function $C^2$ has no local holomorphic representative, so $S\subseteq\operatorname{supp}\mu\subset\mathbb R$.

### Theorem.

For the global $C^1$ variation definition, $\mu$ is $A$-critical for a compact set $A$ if and only if $S\subseteq A$. If $\operatorname{supp}\mu$ is nowhere dense on the real line, then $S=\operatorname{supp}\mu$.

### Proof.

Finite energy gives atomlessness and integrability of $\log^+(1/|x-y|)$ under $\mu\otimes\mu$. For distinct $x,y$ in its support and any bounded disk $D$, $$\int_D\frac{dA(z)}{|z-x|\,|z-y|}
 \le C_D(1+\log^+(1/|x-y|)).$$ Indeed, put $d=|x-y|$. Within radius $d/2$ of either center, the other inverse distance is at most $2/d$, and polar integration gives a constant. Outside these balls but within $2d$ of $x$ both distances are at least $d/2$, again contributing a constant. Beyond $2d$ the integrand is at most $2/|z-x|^2$, giving the logarithm. Fubini proves $C^2\in L^1_{\rm loc}$ and validates its product expansion.

For compactly supported $C^1$ fields $h$, partial fractions and $\bar\partial(1/(z-x))=\pi\delta_x$ give $$\int_{\mathbb C}C^2\bar\partial h\,dA=-\pi T(h),\qquad
 T(h)=\iint\frac{h(x)-h(y)}{x-y}\,d\mu(x)d\mu(y).$$ The quotient is uniformly bounded by a Lipschitz constant on the support. Direct expansion of the logarithm under the pushforward gives $E(\mu_t)-E(\mu)=-\operatorname{Re}(tT(h))+O(|t|^2)$, as in [Martínez-Finkelshtein–Rakhmanov](https://arxiv.org/abs/0902.0193v3) (Lemma 3.7). Using $h$ and $ih$ yields equivalence of criticality and $T(h)=0$ for all allowed fields, which can be localized by a cutoff equal to one near the support.

Criticality tested with fields supported off $A$ implies $\bar\partial C^2=0$ there and hence a holomorphic representative by Weyl's lemma: $S\subset A$. Conversely let $S\subseteq A$ and $h|_A=0$. Choose smooth cutoffs $\chi_\varepsilon=0$ within distance $\varepsilon$ of $S$, equal to one beyond $3\varepsilon$, with gradient $O(\varepsilon^{-1})$. Since $|h(z)|\le C\operatorname{dist}(z,S)$, the derivative $\bar\partial(h\chi_\varepsilon-h)$ is uniformly bounded and supported in a shrinking neighborhood of $S$. As $S$ has zero planar area and $C^2$ is locally integrable, $$\int C^2\bar\partial h\,dA=\lim_{\varepsilon\downarrow0}\int C^2\bar\partial(h\chi_\varepsilon)\,dA=0.$$ This proves the equivalence.

Now assume the real support is nowhere dense. If a support point were outside $S$, take a symmetric disk $D$ about it with holomorphic representative $R=C^2$. On the dense real gaps $C$ is real, so $R\ge0$ on $D\cap\mathbb R$. The function $R$ is not identically zero since $\operatorname{Im} C<0$ in the upper half-plane. Its zeros are isolated. At any real point with $R>0$ take a small symmetric disk with analytic square root $k$ real positive on the real subinterval. On each half-disk $C/k=\pm1$, and signs agree by conjugation. Hence $C$ extends across that interval. By $\bar\partial C=\pi\mu$ the interval has measure zero. The isolated zeros cannot carry mass either. Thus $\mu(D\cap\mathbb R)=0$, contradicting the choice of support point. This proves $S=\operatorname{supp}\mu$.

## A reflectionless counterexample

Choose a positive-length nowhere dense fat Cantor set $E\subset[0,1]$, deleting the central proportion $2^{-j-2}$ from each surviving interval at step $j$. Its equilibrium probability $\mu$ has finite energy by comparison with normalized Lebesgue measure on $E$. Melnikov, Poltoratski and Volberg [Melnikov–Poltoratski–Volberg](https://arxiv.org/abs/0704.0621) (Theorem 5.4) prove that harmonic measure at infinity of $\mathbb C\setminus E$ (the equilibrium probability) is reflectionless in the required principal-value sense. It is also absolutely continuous, as noted in that work. The support lies in $E$ and has positive logarithmic capacity since $\mu$ has finite energy. By the theorem it cannot be critical for any compact polar $A$.

The compactness convention is explicit in [Van Assche](https://wis.kuleuven.be/analyse/members/walter/jatopen-problems.pdf); the same obstruction rules out closed polar fixed sets with compactly supported tests. We make no claim for arbitrary nonclosed dense polar sets, for which continuous variations vanishing there vanish everywhere. The separate finite-analytic-arc question was already settled by [Martínez-Finkelshtein–Rakhmanov](https://arxiv.org/abs/0902.0193v3) (Proposition 5.23). The reflectionlessness of the witness is known; the analytic-square obstruction and its use resolve the compact-polar question. No equivalent later result was found in the checked literature.

### AI Usage.

OpenAI Dot (Astra 6.2) developed the analytic-square obstruction and connected it with the known equilibrium theorem.

### AI Reviewers.

Independent root AI review checked the exact primary formulation, absolute integrability, energy expansion, distributional identity and local continuation. No external or formal verification.

