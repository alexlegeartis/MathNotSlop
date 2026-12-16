# The actual integration range of a Fréchet-valued vector measure (2007)

Posted by Alexey Kravatskiy

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/). 16 December 2026.

## Original Question

The integration range of a vector measure $m$ consists of the vectors $\int f\,dm$ for integrable scalar functions $f$. Ricker's Banach-space result, quoted by [Sofi, Theorem 6.6, p. 289](https://dehesa.unex.es/server/api/core/bitstreams/67faa8db-b671-41ab-b797-0a0cea04047f/content#page=33), identifies its closure. [Sofi's Problem 11, p. 292 (2007)](https://dehesa.unex.es/server/api/core/bitstreams/67faa8db-b671-41ab-b797-0a0cea04047f/content#page=36) asks about the actual range in a Fréchet space: if the closed convex hulls of the two measure ranges coincide,

> … it follows that $I_\mu(L^1(\mu))=I_\nu(L^1(\nu))$, where $I_\mu,I_\nu$ are the associated integration maps?

Here $L^1(m)$ consists of the measurable $f$ integrable against every scalar variation $|\ell m|$, for which each scalar integral over a measurable set $B$ is represented by a vector $\int_B f\,dm\in X$. The map $I_m$ takes the integral over the whole domain.

**Theorem.** Let $X$ be a Hausdorff real or complex Fréchet space, and let $\mu,\nu$ be countably additive $X$-valued measures on possibly different measurable spaces. If the closed convex hulls of their ranges are translates of one another, their actual integration ranges agree. More generally it suffices that
$$
 |a\mu|(\Omega_\mu)=|a\nu|(\Omega_\nu)\qquad(a\in (X_{\mathbb R})'),
 \tag{1}
$$
where $X_{\mathbb R}$ is the underlying real space. In this case one may take a linear map $T:L^1(\mu)\to L^1(\nu)$ with $I_\nu Tf=I_\mu f$ and
$$
 \int|Tf|\,d|\ell\nu|\leq \int|f|\,d|\ell\mu|
 \quad\text{for each continuous ($X$-scalar-field) linear functional $\ell$.}
 \tag{2}
$$
There is a transfer in the reverse direction too. Integrands can use either the real field in both spaces or the field of $X$; with complex integrands the transfer is complex-linear. In particular all families of seminorm bounds are preserved *simultaneously* in the image, not merely after taking a closure.

## Proof

### 1. Variations and vector integrability

For a real linear functional $a$, the variation of the signed measure $a m$ on its entire domain is
$\sup_{A\in\Sigma_m} a(m(A))-\inf_{A\in\Sigma_m} a(m(A))$, by positive and negative variation. This is the width in direction $a$ of the closed convex hull of the range. Translation leaves widths invariant, giving (1).

Fix the defining seminorms $p_k$ of $X$ and the Banach completion $X_k=\overline{X/\ker p_k}$. For a scalar measurable $h$, write
$$
 q_{m,k}(h)=\sup\left\{\int |h|\,d|\ell m|:
           \ell\in X',\quad |\ell(x)|\leq p_k(x)\ \forall x\in X\right\}.
$$
Here $X'$ uses the field of $X$; when $X$ is complex but $h$ is real, the same formula still applies. Hahn–Banach implies
$p_k(\int_B h\,dm)\leq q_{m,k}(h)$ whenever the vector integral exists. These seminorms are finite for bounded measurable $h$: apply the uniform boundedness principle to the range of the Banach-valued measure obtained in $X_k$, viewed as a family of scalar-evaluation operators on $X_k'$. For the real scalar measure the variation on $A$ is at most twice the supremum of absolute values on subsets of $A$; in the complex case split into real and imaginary parts for factor four. Thus
$$
 q_{m,k}(1_A)\leq 4\sup_{B\subset A,\ B\in\Sigma_m}p_k(m(B)).
 \tag{3}
$$
Uniform approximation by simple functions and completeness of $X$ give the vector integrals for all bounded measurable functions, on every measurable set.

If $f\in L^1(m)$, let $n(B)=\int_B f\,dm$. This is countably additive in $X$. Indeed, for each $X_k$ and each disjoint sequence of measurable sets, every subseries of the corresponding vectors satisfies weak convergence to the vector for the corresponding union (scalar absolute integrability and the definition on **all** unions). Orlicz–Pettis gives norm countable additivity in $X_k$; since the seminorms generate the topology, this proves countable additivity in $X$. The scalar variations satisfy $|\ell n|=|f|\,|\ell m|$. Consequently, $q_{m,k}(f)=q_{n,k}(1)<\infty$.

Moreover any countably additive vector measure $n$ has
$\sup_{B\subseteq A_i}p_k(n(B))\to0$ if $A_i\downarrow\varnothing$. Otherwise choose $i_j$ and $B_j\subseteq A_{i_j}$ with $p_k(n(B_j))>\varepsilon$. Given $B_j$, countable additivity and $B_j\cap A_i\downarrow\varnothing$ allow $i_{j+1}>i_j$ with $p_k(n(B_j\cap A_{i_{j+1}}))<\varepsilon/2$. The disjoint sets $B_j\setminus A_{i_{j+1}}$ have seminorm of their measures $>\varepsilon/2$, impossible. Applied to $n$ and (3), this proves
$$
 q_{m,k}\big(f1_{\{|f|>N\}}\big)\longrightarrow 0
 \quad\text{for every }k. \tag{4}
$$
It is legitimate to take scalar functions finite everywhere modulo the control measure below; a measurable set where an extended-real representative is infinite is null under each of the countably many controlling scalar variations, so one may set it to zero.

### 2. A common family of weighted ratio laws

Write $D=(X_{\mathbb R})'$. Apply [Rybakov's theorem](https://www.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=9502&wshow=paper) to the two projected real Banach-space vector measures for each of the seminorms $p_k$; interleave their pulled-back Rybakov functionals into one sequence $a_j\in D,\ j\ge1$. (If a projected measure is zero one may use the zero functional.) For $m=\mu,\nu$ let
$$
 \lambda_m=\sum_{j\ge1}\frac{2^{-j}|a_jm|}{1+|a_jm|(\Omega_m)}.
$$
This finite positive measure vanishes on exactly the $m$-null sets, where $m$-null means $m(B)=0$ for every measurable subset $B$ of the given set. Indeed, containment of all the relevant quotient control measures yields that on each $X_k$; the converse is immediate. In particular every scalar measure $am$, $a\in D$, is absolutely continuous with respect to $\lambda_m$. For each scalar $a$ choose a measurable, everywhere finite version $d_m(a)$ of $d(am)/d\lambda_m$. The choices need not be pointwise linear in $a$. Every finite linear identity holds off its own $\lambda_m$-null set by ordinary scalar Radon–Nikodym uniqueness, which suffices below.

Fix $j$. Under the finite measure $|d_m(a_j)|\,d\lambda_m$, the joint law on $\mathbb R^N$ of $(d_m(b_i)/d_m(a_j))_{i=1}^N$ is the same for $\mu,\nu$, for every finite list $b_1,\ldots,b_N\in D$; ratios may be set to zero where $d_m(a_j)=0$ for this assertion. In fact let $b$ be a real linear combination of these $b_i$, let $\varphi$ be smooth with compact support, and use the distributional identity
$$
 \int_{\mathbb R}|d_m(b)(\omega)+s\,d_m(a_j)(\omega)|\,\varphi''(s)\,ds
 =2|d_m(a_j)(\omega)|\,\varphi\big(-d_m(b)(\omega)/d_m(a_j)(\omega)\big).
$$
The right side is interpreted as zero if the denominator vanishes. Fubini follows from the integrability of the two scalar densities and the compact support of the test. By (1) the integral on the left averaged in $\omega$ is independent of $m$. Hence the weighted finite laws of the one-dimensional projections coincide (smooth compactly supported tests determine finite Borel measures). Cramér–Wold gives equality of the joint finite laws, including their total mass by (1).

Define
$$
 S_j^m=\{d_m(a_i)=0\ (i<j),\ d_m(a_j)\ne0\},
 \qquad \kappa_j^m=|d_m(a_j)|\,\lambda_m\big|_{S_j^m}.
$$
The complement of the disjoint union of the $S_j^m$ is $\lambda_m$-null by its definition as a weighted sum. Set $Z=\mathbb R^D$ with the product **cylinder sigma-algebra**, and $R_j^m:S_j^m\to Z$ equal to the list of all ratios $d_m(b)/d_m(a_j)$. Each coordinate is measurable, hence so is the map into this sigma-algebra. The just-proved equality of joint laws also holds upon restriction to $S_j^m$: append $a_1,\ldots,a_{j-1}$ to the tested coordinates and require those ratios to be zero. Therefore the two pushed measures agree on cylinder sets and hence on the whole cylinder sigma-algebra by uniqueness of finite measures. Denote the common measure by
$$
 P_j=(R_j^\mu)_*\kappa_j^\mu=(R_j^\nu)_*\kappa_j^\nu.
$$
No vector-valued Radon–Nikodym derivative, separability of the dual, or uncountable intersection of full-measure sets was used.

### 3. Transfer via signed pushforwards

On $S_j^m$ put $s_j^m=\operatorname{sgn}d_m(a_j)$, which takes values in $\{-1,1\}$. For $f\in L^1(\mu)$ set
$$
 H_{j,f}=\frac{d\,[(R_j^\mu)_*(f\,s_j^\mu\,\kappa_j^\mu)]}{dP_j},
 \qquad
 (Tf)(\omega)=s_j^\nu(\omega)\,H_{j,f}\big(R_j^\nu(\omega)\big)
        \quad(\omega\in S_j^\nu),
 \tag{5}
$$
and take $Tf=0$ on the null complement. The pushforward is a finite scalar measure: in the complex case each $a_j$ is the real part of a continuous complex linear functional, giving $\int |f|\,d|a_j\mu|<\infty$. The Radon–Nikodym derivative in (5) is for **one finite scalar measure on $Z$**. If $P_j=0$ choose it to be zero. Choices give the same $Tf$ $\lambda_\nu$-almost everywhere, because $\lambda_\nu|_{S_j^\nu}$ and $\kappa_j^\nu$ have the same null sets. Linearity of (5) holds for equivalence classes. If $|f|\le M$ almost everywhere, variation of its pushed measure is at most $MP_j$, so $|Tf|\le M$ almost everywhere.

For a continuous linear functional $\ell$, define the scalar measurable function $r_\ell$ on $Z$ as its coordinate for the real case, or the coordinate of $\operatorname{Re}\ell$ plus $i$ times that of $\operatorname{Im}\ell$ in the complex case. For each fixed $\ell$, its scalar measure on $S_j^m$ has density $s_j^m r_\ell(R_j^m)$ relative to $\kappa_j^m$; its variation hence has density $|r_\ell(R_j^m)|$. Total variation decreases under pushforward, so for every nonnegative measurable weight $w$ on $Z$,
$$
 \int_Z |H_{j,f}|\,w\,dP_j
 \leq \int_{S_j^\mu}|f|\, w(R_j^\mu)\,d\kappa_j^\mu .
$$
Set $w=|r_\ell|$, then sum over $j$ to obtain (2). For the signed identity, first use bounded tests against the defining derivative in (5), then use the weighted inequality to pass to the integrable complex or real test $r_\ell$ by truncation. The signs cancel on the target, giving
$$
 \int_{S_j^\nu} Tf\,d(\ell\nu)
 = \int_Z H_{j,f} r_\ell\,dP_j
 = \int_{S_j^\mu} f\,d(\ell\mu).
 \tag{6}
$$
The two series in $j$ are absolutely summable by (2) and scalar integrability. This proves equality of scalar integrals. It remains to prove vector integrability of $Tf$, as equality of integrals over the whole space alone is not sufficient.

### 4. All local vector integrals and the actual range

Let $f_N=f1_{\{|f|\le N\}}$ and $g_N=Tf_N$. Then $g_N$ is bounded, so it is $\nu$-integrable on every measurable set. The contraction (2), applied to $f-f_N$ and using linearity of the classes in (5), gives
$q_{\nu,k}(Tf-g_N)\le q_{\mu,k}(f-f_N)\to0$ for each $k$, by (4). Linear scalar variation bounds imply for every measurable $B$ that $\int_B g_N\,d\nu$ is Cauchy in every $p_k$. It therefore converges in $X$, by Fréchet completeness. Each continuous linear functional on $X$ is bounded by a constant times a defining seminorm (taking the defining sequence increasing); in addition (2) gives $L^1(|\ell\nu|)$ convergence. Applying $\ell$ to the vector limit shows that limit represents the scalar integral of $Tf$ on $B$. This proves $Tf\in L^1(\nu)$. By (6), all functionals pair equally on $I_\nu Tf$ and $I_\mu f$; Hahn–Banach gives their equality. Interchanging the measures proves the theorem.

## Related Work

[Okada, Ricker and Rodríguez-Piazza (2014), p. 336](https://idus.us.es/server/api/core/bitstreams/af479350-acbd-4079-9247-7f407f347fc9/content#page=22) identify Proposition 2 of Ricker's *The range of a vector measure determines its semivariation and its integration map* (1998/99) as the Banach-space closure result. Their own Theorem 4.5 concerns closures of unit-ball images, with equality before closure in (4.7) for the portions coming from bounded densities.

The decomposition theorem of [Rodríguez-Piazza (1995), Corollary 2.2](https://doi.org/10.4064/sm-112-2-165-187) gives an alternative route to the actual-range conclusion: apply the finite-dimensional case to finitely many dual tests and a countable dyadic magnitude partition, use weak-* product compactness to match all scalar variations simultaneously, and sum the transferred bounded pieces with the seminorm tail estimate (4). The weighted law argument is also related to [Molchanov, Schmutz and Stucki (2014), Theorem 2](https://arxiv.org/pdf/1203.6085#page=4) on finite-dimensional zonoid equivalence. The proof here transfers all integrable functions by a single linear map in each direction. No priority claim is made.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the proof and drafted this note. No Lean formalization is claimed.

## AI Reviewers

A separate OpenAI Dot review checked the signed pushforward, the control measures, and convergence of the local vector integrals.
