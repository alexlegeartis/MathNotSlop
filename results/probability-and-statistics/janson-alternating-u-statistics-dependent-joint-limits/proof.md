# Dependent Joint Limits of Alternating U-Statistics (2025)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Exact question and answer

Svante Janson, *Cyclic and alternating U-statistics*, arXiv:2510.12480v1, submitted 14 October 2025, §9.1 printed p33 (PDF33), https://arxiv.org/pdf/2510.12480v1#page=33, DOI 10.48550/arXiv.2510.12480. In the case where two distinct U-statistics have degenerate limits, the author observes they must be uncorrelated, apart from the ordinary/cyclic pair, and conjectures joint convergence to independent limits. The explicit sentence is: “We conjecture that, more strongly, in these cases there is joint convergence to independent limits, but we leave this as an open problem.” The proof below refutes this universal independence statement and gives a stronger result: for every nonzero completely degenerate square-integrable real kernel, the ordinary statistic and either singly alternating statistic have dependent joint limits. The bi-alternating statistic and either singly alternating statistic also have dependent joint limits. All five completely degenerate statistics converge jointly, in a common Gaussian representation. The joint-convergence method extends the author's suggested blocking and known marginal limits. The conclusion concerns the completely degenerate case; it is not a general result on mixed degenerate/nondegenerate regimes or the other questions of Section 9.

Use the notation of the source Eqs. (1.3), (1.7)–(1.10). Let X_1,X_2,... be independent identically distributed random elements with law ν on a measurable space $\mathcal X$. Let $f\in L^2(\nu\otimes\nu)$ be real and completely degenerate:
$$
 \int f(x,y)\,d\nu(y)=0\quad(\nu\text{-a.e. }x),
 \qquad
 \int f(x,y)\,d\nu(x)=0\quad(\nu\text{-a.e. }y).
$$
Thus f equals the f12 kernel in the source Hoeffding decomposition, and all expectations below are zero. Define
$$
\begin{aligned}
 U_n&=\sum_{1\le i<j\le n} f(X_i,X_j),\\
 U_n^{+-}&=\sum_{i<j}(-1)^j f(X_i,X_j),\\
 U_n^{-+}&=\sum_{i<j}(-1)^{i+1}f(X_i,X_j),\\
 U_n^{--}&=\sum_{i<j}(-1)^{i+j}f(X_i,X_j),\\
 U_n^\circ&=\sum_{i=1}^{n}\sum_{1\le d<n/2} f(X_i,X_{i+d}),
\end{aligned}
$$
where the index of the last statistic is taken modulo n in $\{1,\ldots,n\}$. The minus sign in the first-index convention is important: the source Eq. (1.8) has exponent i+1, whereas Eq. (1.9) has exponent j. The completely degenerate normalization in the source is $n^{-1}$, not $\binom n2^{-1}$. The even-n antipodal pairs are excluded in the cyclic version.

### A concrete refutation

Take $\mathcal X=\mathbb R$, ν the standard normal law, and $f(x,y)=xy$, a nonzero completely degenerate kernel of norm 1. Let B and W be independent standard Brownian motions on [0,1]. We prove below (as a special case of the common representation) that
$$
 (n^{-1}U_n,n^{-1}U^{+-}_n)
 \ \xrightarrow{\mathrm{d}}\
 \left(\frac{B(1)^2-1}{2},\ \int_0^1 B(t)\,dW(t)\right)=:(P,Q).
$$
The mean of P is zero. Conditional on the entire B path, Q is centered normal of variance $\int_0^1 B(t)^2\,dt$. Hence, using the elementary Gaussian identity $\mathbb E[(B(1)^2-1)B(t)^2]=2t^2$,
$$
 \mathbb E[P Q^2]
 =\frac12\int_0^1\mathbb E[(B(1)^2-1)B(t)^2]\,dt
 =\int_0^1 t^2\,dt=\frac13.
$$
All these moments are finite, and $\mathbb E[P]\mathbb E[Q^2]=0$. Thus the two limits are not independent, though they have covariance zero. This single admissible example fully refutes the original universal conjecture. The source Example 8.1 already identifies the two marginal distributions for this kernel; the dependence in their actual joint realization is the issue at stake.

### Full joint convergence in the completely degenerate case

Let $H_0=L^2_0(\nu)$, the real space of square-integrable mean-zero functions. Let $\mathcal H=L^2([0,1];H_0)$, with Lebesgue measure on [0,1]. If $H_0$ is nonseparable, it suffices to restrict it to a closed separable subspace supporting f: finite sums of product functions are dense in $L^2(\nu\otimes\nu)$, and applying the orthogonal projection onto mean-zero functions in each variable gives an approximating sequence of finite mean-zero tensors. The countable set of their factors spans such a subspace. This reduction does not change f in $L^2$.

Define Hilbert–Schmidt integral operators K and C on $\mathcal H$ by their kernels, with (s,x) the output variable and (t,y) the integration variable,
$$
 K((s,x),(t,y))=\mathbf{1}_{s<t} f(x,y),\qquad
 C((s,x),(t,y))=\mathbf{1}_{0<(t-s)\bmod1<1/2}\ f(x,y).
$$
Here (t-s) modulo 1 is its representative in [0,1); time boundary choices have measure zero. Both are legitimate operators on the stated mean-zero spatial subspace. Put
$$
 A=(K+K^*)/2,\qquad D=(C+C^*)/2,
$$
where * denotes the real Hilbert-space adjoint. These are self-adjoint Hilbert–Schmidt operators.

Let $\Gamma_0,\Gamma_1$ be independent isonormal Gaussian processes over $\mathcal H$: each is a centered jointly Gaussian linear map in its argument with covariance $\mathbb E\Gamma_a(h)\Gamma_a(k)=\langle h,k\rangle$. For any orthonormal basis $u_j$ let $Z_{aj}=\Gamma_a(u_j)$. For self-adjoint Hilbert–Schmidt R and any Hilbert–Schmidt L define
$$
 Q_R(\Gamma_a)=\lim_{m\to\infty}
   \sum_{i,j\le m}\langle u_i,Ru_j\rangle(Z_{ai}Z_{aj}-\delta_{ij}),
 \qquad
 B_L(\Gamma_0,\Gamma_1)=\lim_{m\to\infty}
   \sum_{i,j\le m}\langle u_i,Lu_j\rangle Z_{0i}Z_{1j},
$$
with limits in $L^2$; $\delta_{ij}=1$ when i=j and 0 otherwise. Gaussian moment identities give second moments $2\|R\|_\mathrm{HS}^2$ and $\|L\|_\mathrm{HS}^2$, respectively. These equalities establish existence, basis-independent meaning as functions of the Gaussian processes, and continuity in Hilbert–Schmidt norm. The notation Q_R does not require R to be trace-class; subtracting the finite-dimensional trace before taking the limit is essential.

**Theorem.** Under the completely degenerate assumptions,
$$
 \frac1n(U_n,U_n^\circ,U_n^{+-},U_n^{-+},U_n^{--})
 \ \xrightarrow{\mathrm{d}}\
 (Q_A(\Gamma_0),Q_D(\Gamma_0),
       B_K(\Gamma_0,\Gamma_1),-B_{K^*}(\Gamma_0,\Gamma_1),
       Q_A(\Gamma_1)).
 \tag{1}
$$
In particular the cyclic and ordinary limits use the same unalternated Gaussian process, not separate independent copies. The sign of the fourth coordinate is the source convention.

**Proof.** First suppose $f(x,y)=\sum_{a,b=1}^r c_{ab}e_a(x)e_b(y)$, where the $e_a$ are real orthonormal mean-zero functions in $L^2(\nu)$. Fix a finite integer m≥2 and partition (0,1] into intervals $I_p=((p-1)/m,p/m]$, p=1,...,m. Index times are i/n. For each p form vectors
$$
 Z^{(n)}_{0,p,a}=n^{-1/2}\sum_{i:\,i/n\in I_p}e_a(X_i),\quad
 Z^{(n)}_{1,p,a}=n^{-1/2}\sum_{i:\,i/n\in I_p}(-1)^i e_a(X_i).
$$
All these finitely many coordinates converge jointly to
$\Gamma_\ell(\mathbf{1}_{I_p}\otimes e_a)$, $\ell=0,1$.
Indeed the considered vector is a sum of independent centered vectors. Its Lindeberg condition follows from finite second moments: the contribution of the event that the summand norm exceeds ε is bounded, up to a fixed dimension-dependent constant, by $\mathbb E[\|e(X_1)\|^2\mathbf{1}_{\|e(X_1)\|>c_\varepsilon\sqrt n}]\to0$, where $e=(e_a)_{a=1}^r$. Covariances across distinct p vanish; same-p same-sign covariances tend to $|I_p|\delta_{ab}$; same-p different-sign covariance is $n^{-1}\delta_{ab}\sum_{i:\,i/n\in I_p}(-1)^i\to0$, since a consecutive integer alternating sum is bounded by 1. The finite-dimensional Lindeberg–Feller theorem proves the claim.

Replace the time triangle $s<t$ by the union of off-diagonal cells $I_p\times I_q$ with p<q. Replace the cyclic condition by the union of off-diagonal cells wholly on the positive half-circle side of the boundaries $t-s=0,\pm1/2$ (using cell interiors suffices, omitting boundary-crossing cells). No pair of indices from the same time interval is then used. The five finite sums restricted to these cell unions are finite polynomials in the block vectors: e.g. the singly alternating one is $\sum_{p<q}\sum_{a,b}c_{ab} Z_{0,p,a}^{(n)} Z_{1,q,b}^{(n)}$; the first-index version has a minus sign and reversed Gaussian processes. Continuous mapping gives the joint limit for fixed m of these polynomials. Since distinct time intervals correspond to orthogonal subspaces and hence independent Gaussian coordinates, their products need no diagonal subtraction. The polynomials are exactly the variables in (1) with K,C replaced by their time-cell approximations. For Q, symmetrizing the causal or cyclic kernel preserves the quadratic polynomial. For the first-index alternating term, swapping the independent Gaussian labels transposes K and accounts for the specified sign.

We give error bounds that are uniform as n→∞. Complete degeneracy implies that terms $f(X_i,X_j)$ and $f(X_k,X_l)$ have covariance zero whenever their unordered pairs are distinct: disjoint pairs are independent; if they share one index, condition on that index and use the appropriate zero conditional mean in each coordinate. If a pair is used in both orientations, use Cauchy–Schwarz on the at most two terms for that unordered pair. Thus any discarded sum involving L unordered pairs with absolute coefficients at most one has squared $L^2$ norm at most $4L\|f\|_{L^2(\nu^2)}^2$. The discarded triangle/circle cells have index differences within $2n/m+2$ of a boundary line (zero or an antipodal separation), or share a time interval. For each i there are at most $O(n/m+1)$ possible j in this union, with an absolute constant; hence there are $O(n^2/m+n)$ discarded pairs. Consequently each normalized statistic changes by squared $L^2$ error at most $O((1/m+1/n)\|f\|_2^2)$, uniformly in n and all five variants. This argument includes odd n, even n with omitted antipodal pairs, and the endpoints of time intervals. In the Gaussian limits, the approximating kernels converge in Hilbert–Schmidt norm to K,C because their time indicators differ on a union of strips of vanishing area. The stated Gaussian $L^2$ isometries imply the corresponding joint Gaussian variables converge in $L^2$. The usual approximation argument (bounded Lipschitz test functions, first n→∞ for fixed m, then m→∞) proves (1) for finite-rank f.

Finally choose finite-rank completely degenerate approximants $f_r\to f$ in $L^2(\nu^2)$ as described above, choosing a common countable subspace and taking a real orthonormal basis of the factors. By the same unordered-pair covariance argument, all five normalized statistics change in squared $L^2$ norm by at most $4\|f-f_r\|_2^2$, uniformly in n. The operator kernels converge in Hilbert–Schmidt norm for both K and C because the time indicators are bounded by one. The Gaussian variables therefore converge in $L^2$. Applying the same bounded Lipschitz approximation proves (1) for every admissible f. ∎

Note that the author already suggests extending marginal convergence by blocking even/odd and half-interval samples in §9.1, and proves degenerate marginals with similar Hilbert–Schmidt operators. Formula (1) records their actual common joint realization; the main new claim below is the strict unavoidable dependence. When f(x,y)=xy and ν standard normal, the spatial subspace is the one-dimensional space generated by x. Set $B(t)=\Gamma_0(\mathbf{1}_{[0,t]}\otimes x)$, $W(t)=\Gamma_1(\mathbf{1}_{[0,t]}\otimes x)$, taking the continuous Brownian versions. The symmetric K kernel A is 1/2 for almost every pair of times times $xy$, so Q_A=(B(1)^2-1)/2. The triangle approximants to B_K are $\sum_q B((q-1)/m)(W(q/m)-W((q-1)/m))$; they converge in $L^2$ to $\int_0^1 B(t)\,dW(t)$ by the Itô isometry (or conditional integration with B independent of W and usual stochastic integral definition). This proves the claimed concrete joint limit and mixed third moment above without relying on informal convergence of stochastic integrals.

### Strict dependence for every nonzero kernel

For a self-adjoint Hilbert–Schmidt R and an arbitrary Hilbert–Schmidt L, one has
$$
 \operatorname{Cov}\bigl(Q_R(\Gamma_0)^2,
                       B_L(\Gamma_0,\Gamma_1)^2\bigr)
          =8\|RL\|_\mathrm{HS}^2. \tag{2}
$$
Here all moments concern the limits, not higher moments of the original sample kernel. To prove (2), first work in finite dimension with independent standard normal vectors x,y. Then $Q_R=x^T R x-\operatorname{tr}R$ and $B_L=x^T L y$. Conditional on x, the latter has second moment $x^T LL^T x$. Put $S=LL^T$. The standard third mixed centered Gaussian quadratic-form moment is
$$
 \mathbb E[(x^T R x-\operatorname{tr}R)^2(x^T S x-\operatorname{tr}S)]
     =8\operatorname{tr}(R^2 S).
$$
For completeness, the logarithm of the joint moment generating function of uncentered forms is $-\tfrac12\log\det(I-2uR-2vS)$ for u,v sufficiently close to zero. Expand $\tfrac12\sum_{k\ge1}\operatorname{tr}((2uR+2vS)^k)/k$; subtracting means only changes terms of first degree. The coefficient of $u^2v$ in degree 3 is $4\operatorname{tr}(R^2 S)$, so differentiation gives $8\operatorname{tr}(R^2 S)$. The centered third cumulant equals the centered third moment. This proves the finite-dimensional identity, and $\operatorname{tr}(R^2 LL^T)=\|RL\|_\mathrm{HS}^2$.

For infinite dimension compress R,L to a common increasing finite-dimensional subspace whose projections tend strongly to the identity. The compressions converge in Hilbert–Schmidt norm. Gaussian $L^2$ convergence upgrades to $L^4$ for both forms by elementary moment bounds: for a real symmetric finite matrix M,
$$
 \mathbb E|Q_M|^4=12(\operatorname{tr}M^2)^2+
                          48\operatorname{tr}M^4
                    \le60\|M\|_\mathrm{HS}^4.
$$
One way to verify this is diagonalize M and use the second and fourth cumulants of $Z^2-1$, equal to 2 and 48. A bilinear form B_L with independent Gaussian vectors is itself a centered Gaussian quadratic form on the direct sum with symmetric off-diagonal blocks L/2 and L*/2, so the same bound applies with its corresponding norm. Applying the bounds to approximation differences establishes $L^4$ convergence. Hence the covariance of the squares converges by Hölder; the right hand side converges by Hilbert–Schmidt continuity of products (operator norm ≤ Hilbert–Schmidt norm). Formula (2) follows.

For the causal K in (1), $A=(K+K^*)/2\ne0$ if f is nonzero: on the time triangle $s<t$, the kernel of A is $f(x,y)/2$, so its Hilbert–Schmidt norm is positive. We claim $AK\ne0$ and $AK^*\ne0$. If $AK=0$, then taking adjoints gives $K^* A=0$. The compact self-adjoint operator A has a nonzero eigenvalue λ with eigenvector v. Then $K^*v=0$ and $Kv=2Av=2\lambda v$, so $AKv=2\lambda^2 v\ne0$, a contradiction. Interchanging K and K* proves $AK^*\ne0$ in the same way. This argument only uses compactness and the definition of A.

Applying (2) to $R=A,L=K$ and $R=A,L=K^*$, the covariance of the squares of the ordinary and either singly alternating limits is strictly positive. To compare the bi-alternating limit $Q_A(\Gamma_1)$ with the singly alternating limits, interchange $\Gamma_0,\Gamma_1$, which transposes the bilinear operator; the same two positive quantities appear. The fourth-coordinate minus sign has no effect on its square.

Thus the independence conjecture fails not just for special symmetric rank-one kernels but for every nonzero completely degenerate kernel in each of these four pairings. Their limits remain uncorrelated: each bilinear cross limit has conditional mean zero given either Gaussian process, and the ordinary/bi-alternating limit is a function of one process. This is consistent with the first-moment covariance observation in §9.1. We do not assert that every other pair is dependent: for example the ordinary and bi-alternating limits depend on independent Gaussian processes, as already anticipated in source Remark 5.2 for a symmetric kernel. The theorem supplies a single joint law without forcing independence where not warranted. No complete classification of all other pairs is needed for the original universal yes/no conjecture.


## Relation to earlier results

Janson's original [arXiv:2510.12480v1](https://arxiv.org/abs/2510.12480v1), Sections 2–6, establishes the classical and alternate marginal limits, using sample blocking and Hilbert–Schmidt integral operators, and suggests a route to joint convergence in Section 9.1. Remark 5.2 already gives independent ordinary and bi-alternating limits for symmetric kernels; Example 8.1 gives the rank-one marginal laws. The Gaussian joint realization above establishes the strict dependence in the stated four pairings.

The trace/cumulant identities for Gaussian quadratic forms are classical: H. O. Lancaster, *Traces and Cumulants of Quadratic Forms in Normal Variables*, JRSS B 16 (1954), 247–254, [DOI 10.1111/j.2517-6161.1954.tb00167.x](https://doi.org/10.1111/j.2517-6161.1954.tb00167.x). The independence of multiple Wiener–Itô integrals is characterized by Üstünel and Zakai, *On Independence and Conditioning on Wiener Space*, Ann. Probab. 17 (1989), 1441–1453, [DOI 10.1214/aop/1176991164](https://doi.org/10.1214/aop/1176991164); the covariance-of-squares criterion is credited to J. Rosiński and G. Samorodnitsky, [*Product formula, tails and independence of multiple stable integrals*](https://ecommons.cornell.edu/entities/publication/b639c511-0104-4c8d-a293-e8f9caad3bb4), Contemporary Mathematics 234 (1999), 169–194, and discussed in I. Nourdin and J. Rosiński, *Asymptotic independence of multiple Wiener–Itô integrals and the resulting limit laws*, Ann. Probab. 42 (2014), 497–526, [DOI 10.1214/12-AOP826](https://doi.org/10.1214/12-AOP826), [arXiv:1112.5070v3](https://arxiv.org/pdf/1112.5070v3#page=1), Theorem 1.1 and (1.2). See also S. Janson, [*Gaussian Hilbert Spaces*, Chapter 11](https://www.cambridge.org/core/books/abs/gaussian-hilbert-spaces/limit-theorems-for-generalized-ustatistics/F1D0018E6117A7DA04C80FFE61DF247D) (1997) for standard degenerate U-statistic chaos limits. No novelty is claimed for generic Gaussian independence criteria or known marginal laws. The specific common representation and nonvanishing contraction establish the negative answer to the source conjecture.

## AI Usage

OpenAI Dot was used for literature search, mathematical discovery, proof development and manuscript preparation.

## AI Reviewers

An independent OpenAI Dot research agent checked the complete proof, exact source question, scope, exposition and relevant priority. The reviewer identified additional references to the classical Wiener-chaos independence criteria, included above. No human peer review or formal proof verification is claimed.
