# Complete positivity and infinite extendibility of bivariate extreme-value copulas (2019)

Alexey Kravatskiy\
Research led by OpenAI Dot\
30 December 2026

## Abstract

We characterize the symmetric bivariate extreme-value copulas admitting an infinite exchangeable extension. A copula is extendible if and only if a specified sequence of finite Toeplitz matrices, obtained by smoothing its weighted log-ratio spectral measure, is completely positive. The extension may always be chosen extreme-value. A single positive test yields an extendible approximation with an explicit uniform error, and finite spectral support admits one exact finite feasibility criterion. The characterization also gives a level-controlled, pointwise consistent statistical test for independent bivariate observations with known margins.

## Original question
For a symmetric bivariate extreme-value copula, its stable tail dependence function $\ell$ is defined by
$$
C(u,v)=\exp[-\ell(-\log u,-\log v)],\qquad 0<u,v\le1.
$$
[Mai (2020)](https://doi.org/10.1214/19-PS336), §7.2 asks for a useful analytical test of infinite extendibility for this model:
> “But given some specific stable tail dependence function, how can we tell effectively whether or not this given function has the desired form?”
>
> — Mai, [2019 preprint, §7.2, p. 69](https://arxiv.org/pdf/1907.04054v1#page=69); [published version, p. 744](https://projecteuclid.org/journals/probability-surveys/volume-17/issue-none/The-infinite-extendibility-problem-for-exchangeable-real-valued-random-vectors/10.1214/19-PS336.pdf#page=68).
The source explicitly notes that even the bivariate case is open, and asks whether an analytical criterion could lead to a statistical test. It distinguishes $\mathfrak M^*$, unrestricted infinite extendibility, from $\mathfrak M^{**}$, extendibility retaining the given model in every finite dimension. [Mai–Scherer (2020)](https://doi.org/10.1016/j.jmva.2020.104670), §3, pp. 11–13 of the preprint pose the same bivariate membership question in terms of symmetric Pickands functions. Their Lemma 3.2 gives necessary bounds. We solve the bivariate membership problem for both kinds of extension, and hence also the bivariate extreme-value instance of the equality question in Mai's §7.5. We do not claim this equality for arbitrary dimensions or other models.

## Spectral measure and the criterion
The bivariate symmetric spectral representation is
$$
\ell(x,y)=2\int_{[0,1]}\max(xq,y(1-q))\,H(dq),\qquad x,y\ge0,
$$
where $H$ is a unique symmetric probability on $[0,1]$; see [Mai–Scherer (2020)](https://doi.org/10.1016/j.jmva.2020.104670), Eq. (3). Symmetry gives mean $1/2$, and the Pickands function is $A(x)=\ell(x,1-x)$. Define
$$
r(q)=\log\frac{q}{1-q},\qquad q(r)=\frac{e^r}{1+e^r},\qquad
\rho=r_*\bigl[2\sqrt{q(1-q)}\,H|_{(0,1)}\bigr].
$$
This is a finite symmetric nonnegative measure on $\mathbb R$. Its weighted mass satisfies
$$
m=\int_{\mathbb R}\cosh(r/2)\,\rho(dr)=H((0,1))\le1,\qquad
\int e^{\pm r/2}\rho(dr)=m.
$$
Conversely, $H$ is $q_*(\cosh(r/2)\rho(dr))$ plus mass $(1-m)/2$ at each endpoint. In particular independence corresponds to $\rho=0$. Since $\max+\min$ is the sum of its arguments,
$$
\ell(x,y)=x+y-\int g_{x,y}(r)\,\rho(dr),\qquad
g_{x,y}(r)=\min(xe^{r/2},ye^{-r/2}).
\tag{1}
$$
For $h>0$, $j\in\mathbb Z$ and an integer $N\ge1$ put
$$
\psi_j(r)=[1-|r/h-j|]_+,\qquad
p_j(h)=\int\psi_j(r)\,\rho(dr),\qquad
K_{h,N}=(p_{i-j}(h))_{0\le i,j<N}.
$$
A symmetric real matrix is completely positive (CP) if it is a finite sum of $vv^{\mathsf T}$ with coordinatewise nonnegative real $v$. The cone is closed: its trace-one slice is the compact convex hull of $vv^{\mathsf T}$ with $v\ge0$, $\|v\|_2=1$. The zero matrix is included, and this fact also shows that integrable averages of nonnegative rank-one matrices are CP.

**Theorem.**
The following are equivalent:

1. The copula is conditionally iid (and thus infinitely extendible without restrictions).
2. It has an infinite exchangeable extreme-value extension.
3. $K_{h,N}$ is CP for every $h>0$ and $N\ge1$.
4. $K_{1/k,k^2}$ is CP for every integer $k\ge1$.

Moreover, a factorization of any one CP matrix $K_{h,N}$ constructs an infinitely extendible extreme-value stable tail dependence function $\ell'$ satisfying
$$
\sup_{x,y\ge0,\ x+y=1}|\ell(x,y)-\ell'(x,y)|
\le\frac h2+\frac{2}{eNh}.
\tag{2}
$$

The equivalences provide a countable family of finite CP tests. Every nonextendible copula has a failed test in the indicated sequence. For $h=1/k$, $N=k^2$, the approximation error is $O(1/k)$. This does not imply finite termination for arbitrary extendible laws or efficient CP membership algorithms.

### Necessity from unrestricted conditional independence
Write $Z_i=-1/\log U_i$ for the unit-Fréchet transforms of copula variables, so
$$
P(Z_i\le z)=e^{-1/z},\qquad
P(Z_1\le z_1,Z_2\le z_2)=e^{-\ell(1/z_1,1/z_2)}.
$$
These coordinatewise transforms preserve conditional iid. For $s,t>0$ the upper-tail limit is
$$
\begin{aligned}
T P(Z_1/T\ge s,Z_2/T\ge t)
&\longrightarrow 1/s+1/t-\ell(1/s,1/t)\\
&=2\int\min(q/s,(1-q)/t)\,H(dq).
\end{aligned}\tag{3}
$$
Indeed the expression before taking the limit equals
$T(1-e^{-1/(Ts)}-e^{-1/(Tt)}+e^{-\ell(1/s,1/t)/T})$.
The right side is the mass of $[s,\infty)\times[t,\infty)$ under the locally finite measure $\nu$ on the positive quadrant obtained from
$$
(x,y)=(a q,a(1-q)),\qquad 2a^{-2}\,da\,H(dq),
\quad a>0,\quad 0<q<1 .
$$
This follows by integrating from $a=\max(s/q,t/(1-q))$ to infinity. Positive coordinate lines have zero $\nu$-mass, even if $H$ has atoms, by continuity of the radial density. The axes of the full exponent measure do not enter these upper-tail integrals.

Set
$$
\phi_i(z)=\sqrt z\;1_{[ih,(i+1)h)}(\log z),\qquad 0\le i<N.
$$
If $\mathcal G$ is the common directing sigma-field, the matrix with $(i,j)$ entry $T\mathbb E[\phi_i(Z_1/T)\phi_j(Z_2/T)]$ is $\mathbb E[Taa^{\mathsf T}]$ with $a_i=\mathbb E[\phi_i(Z_1/T)\mid\mathcal G]\ge0$. It is CP. The entries converge to $\int\phi_i(x)\phi_j(y)\,\nu(dx,dy)$. To justify the integral limit directly, each $\phi_i$ is right-continuous of bounded variation with signed Stieltjes measure supported on $[e^{ih},e^{(i+1)h}]$, total variation $2e^{(i+1)h/2}$, and
$$
\phi_i(z)=\int 1_{\{z\ge u\}}\,d\phi_i(u).
$$
Using this representation twice, Fubini reduces the desired convergence to (3) on thresholds $u,v\ge1$. The finite Stieltjes variations and bounded upper-tail masses give dominated convergence. Continuous marginal distributions justify using either strict or non-strict inequalities.

At the point $(aq,a(1-q))$ the product of the test functions is $a\sqrt{q(1-q)}$ times the indicators that $\log a$ lies in both intervals
$$
[ih-\log q,(i+1)h-\log q),\quad
[jh-\log(1-q),(j+1)h-\log(1-q)).
$$
Integration in $da/a$ gives their overlap length $[h-|(i-j)h-r(q)|]_+$. Hence the limiting entry is $h p_{i-j}(h)$. By closedness of the CP cone and $h>0$, $K_{h,N}$ is CP. This argument assumes only conditional independence of the given pair, not max-stability of any higher-dimensional extension.

### Construction from a CP factorization
Suppose $K_{h,N}=\sum_a v^a(v^a)^{\mathsf T}$ with all $v^a\ge0$. Discard zero factors and set
$$
\mu_a=N^{-1/2}\sum_{j=0}^{N-1}v_j^a\delta_{jh},
\qquad R=\sum_a\mu_a*\widetilde\mu_a,
$$
where the tilde denotes reflection about zero. For every integer $l$,
$$
R(\{lh\})=(1-|l|/N)_+p_l(h).
\tag{4}
$$
Indeed, for $|l|<N$ the $N-|l|$ index pairs with difference $l$ contribute $p_l(h)/N$ each. The triangular weights $\psi_l$ form a partition of unity, supported where $|r-lh|\le h$. Consequently $R(\mathbb R)\le\rho(\mathbb R)\le1$ and
$$
m_R=\int\cosh(u/2)\,R(du)
\le e^{h/2}\int\cosh(r/2)\,\rho(dr)\le e^{h/2}.
$$
Here we used $\cosh((r+d)/2)\le e^{|d|/2}\cosh(r/2)$. Put $\gamma=\min(1,1/m_R)$ if $m_R>0$ and $\gamma=1$ otherwise. Then $\gamma\ge e^{-h/2}$, $\gamma m_R\le1$. Multiply the factors by $\sqrt\gamma$ to obtain $R'=\gamma R$.

For any nonzero finite factor $\mu$ supported on finitely many real points, write
$$
A_\mu=\int e^{u/2}\mu(du),\quad B_\mu=\int e^{-u/2}\mu(du),\quad w=A_\mu B_\mu.
$$
Both moments are strictly positive. Its autocorrelation satisfies
$\int\cosh(r/2)(\mu*\widetilde\mu)(dr)=w$ by symmetry and the product integrals.
Multiply $\mu$ by $1/\sqrt w$ and translate by $\log(B_\mu/A_\mu)$ to obtain $\mu'$ with
$\int e^{\pm u/2}\mu'(du)=1$. Translation cancels under autocorrelation.

Now let $F$ be the distribution of $X=e^u$ under the probability $e^{-u/2}\mu'(du)$. This is a positive mean-one random variable. For iid $X,Y\sim F$, $\ell_F(x,y)=\mathbb E\max(xX,yY)$ is a standard bivariate extendible extreme-value model [Mai (2018)](https://doi.org/10.1016/j.jmva.2018.02.005); [Mai (2020, canonical spectral representation)](https://doi.org/10.1007/s10687-019-00361-3). Its spectral law is the law of $X/(X+Y)$ weighted by $(X+Y)/2$. The additional log-ratio weighting defining $\rho$ is then $\sqrt{XY}$, so
$$
\rho_F=\mu'*\widetilde\mu'=(\mu*\widetilde\mu)/w .
\tag{5}
$$
Apply this normalization to each scaled factor of $R'$. Their weights $w_a$ sum to $\gamma m_R\le1$. The stable tail dependence function
$$
\ell'=\sum_a w_a\ell_{F_a}+(1-\gamma m_R)\Pi ,
\qquad \Pi(x,y)=x+y
$$
is the bivariate margin of an infinite exchangeable extreme-value sequence: each law $F_a$ has the consistent spectral family $\mathbb E\max_{i\le d}(x_i X_i)$ with iid mean-one marks, obtainable by the standard Poisson max-stable construction. Weighted sums correspond to independent scaled max-stable components, with any remaining weight assigned to independence. If all factors vanish, use independence alone. By (5), the weighted log-ratio measure of $\ell'$ is $R'$. Its interior spectral mass is $\gamma m_R$ and the remaining mass is distributed equally at the endpoints. Thus the construction respects the margins and the full spectral normalization.

### Error bound and passage to the limit
Fix $x,y\ge0$ with $x+y=1$. The function $g=g_{x,y}$ from (1) is nonnegative, bounded by $\sqrt{xy}\le1/2$, and has Lipschitz constant at most $1/4$: each branch away from their single intersection has derivative of magnitude $g/2$. When either coordinate is zero it vanishes. Also $g(r)\le e^{-|r|/2}$, using the decaying branch on each half-line. The partition of unity and (4) imply
$$
\begin{aligned}
\left|\int g\,d\rho-\int g\,dR\right|
&\le\int\sum_l\psi_l(r)|g(r)-g(lh)|\,\rho(dr)\\
&\quad+\int\sum_l\psi_l(r)\min(1,|l|/N)g(lh)\,\rho(dr)\\
&\le\frac h4+\frac{2}{eNh}.
\end{aligned}
$$
In the last inequality, the first term uses $|r-lh|\le h$. The second uses
$\min(1,|l|/N)g(lh)\le |lh|e^{-|lh|/2}/(Nh)\le2/(eNh)$, including excluded lags.
The normalization costs at most
$$
\left|\int g\,dR-\int g\,dR'\right|
\le(1-e^{-h/2})/2\le h/4 .
$$
Equation (1) proves (2).

If all tests $K_{1/k,k^2}$ are CP, the resulting bivariate stable tail dependence functions converge uniformly on the simplex to $\ell$, and pointwise by homogeneity. The infinite sequences of uniform copula variables constructed above have probability laws on the compact metrizable space $[0,1]^{\mathbb N}$. A subsequence converges weakly. Its finite-dimensional projections retain uniform margins and exchangeability. Every rectangular CDF threshold is a continuity point because each coordinate margin is continuous. The finite CDFs therefore pass their max-stability identities $C_d(u_1^a,\dots,u_d^a)=C_d(u_1,\dots,u_d)^a$ for every $a>0$ to the limit. The limit has bivariate copula $C$ by (2). This proves existence of an infinite extreme-value extension. Conversely, an infinite exchangeable sequence is conditionally iid by de Finetti's theorem. The remaining implication between the two test families is immediate, proving the theorem.

The definition of model-preserving extendibility using arbitrarily large finite exchangeable extreme-value copulas gives the same set. Extend each such finite law to the countable product by independent uniforms beyond its dimension and use the same compactness argument: any fixed finite projection eventually belongs to the extreme-value exchangeable model. No preassigned consistency of the finite extensions is needed.

In fact the whole spectral laws in the approximation converge weakly, including the endpoints. For a continuous $f$ on $[0,1]$, the interior mass integral before rescaling is the integral against $\rho$ of the weighted sum of
$f(q(lh))\cosh(lh/2)(1-|l|/N)_+$ with weights $\psi_l(r)$. For fixed $r$, as $h=1/k,N=k^2$ it converges to $f(q(r))\cosh(r/2)$ and is dominated by $e^{h/2}\|f\|_\infty\cosh(r/2)$. Thus $m_R\to m$, $\gamma\to1$, and the endpoint masses converge as well.

## One finite test for finite spectral support
Suppose $H$ has finite support. Its interior tilted log-ratio support $D=\operatorname{supp}\rho$ is finite and symmetric; if it is empty, the copula is independent. Otherwise put $S=\{0\}\cup (D\cap(0,\infty))$.

**Theorem.**
The copula is infinitely extendible if and only if there is a CP matrix $B=(B_{st})_{s,t\in S}$ satisfying
$$
\sum_{s,t\in S:\,s-t=r}B_{st}=\rho(\{r\})
\qquad (r\in(S-S)\cup D),
\tag{6}
$$
with empty sums and masses outside $D$ understood as zero.


For sufficiency, factor $B=\sum_a b^a(b^a)^{\mathsf T}$ and take $\mu_a=\sum_{s\in S}b_s^a\delta_s$. Equation (6) asserts exactly that $\sum_a\mu_a*\widetilde\mu_a=\rho$. The generator normalization in (5) now applies without the approximation and rescaling of the preceding section, and the total mixture weight is $m\le1$.

For necessity, an extreme-value extension admits the established canonical spectral representation [Mai (2020, canonical spectral representation)](https://doi.org/10.1007/s10687-019-00361-3), Theorem 2.2
$$
\ell=b\Pi+(1-b)\int \ell_F\,\lambda(dF),
$$
where $0\le b\le1$, $\lambda$ is a probability on laws $F$ on $[0,\infty)$ with mean one. Define
$\mu_F(du)=e^{u/2}(\log)_*(F|_{(0,\infty)})(du)$.
It is finite by $\mathbb E\sqrt X\le1$ and nonzero by $\mathbb E X=1$. In the $\sqrt{XY}$ weighting, a zero mark contributes only to the spectral endpoints. The same product calculation as for (5) therefore yields
$$
\rho=(1-b)\int\mu_F*\widetilde\mu_F\,\lambda(dF).
\tag{7}
$$
Since $\rho\ne0$, $b<1$. Because the measures in the mixture are nonnegative and $\rho(D^c)=0$, almost every $F$ has $(\mu_F*\widetilde\mu_F)(D^c)=0$. This forces every difference between two support points of $\mu_F$ to lie in $D$: otherwise neighborhoods of those two points with positive mass give differences in the open set $D^c$, a contradiction. Equivalently, one can take the common full-measure event on the countable family of rational intervals contained in $D^c$.

As $D$ is finite, the nonempty support of $\mu_F$ is finite (fix one support point and take its translate of $D$). If $a_F$ is its minimum, the translated support is contained in $S$. Write $v_s(F)=\mu_F(\{a_F+s\})$ for $s\in S$. This is measurable: $a_F$ is the infimum of rational thresholds at which $\mu_F((-\infty,q])>0$, and its point masses are limits of interval masses with measurable endpoints. Values off the full-measure event may be defined as zero. Let $B=(1-b)\int vv^{\mathsf T}\lambda(dF)$. Its trace is $\rho(\{0\})$ by (7), so the entries are finite by the arithmetic-geometric mean inequality. The integral is CP by the closed trace-slice argument, and (7) gives (6).

If $0\notin D$, the trace constraint forces $B=0$, so no nonzero $\rho$ of this kind is extendible. Also, by conic Carathéodory, a CP matrix of order $M$ needs at most $M(M+1)/2$ nonnegative rank-one factors. Thus (6) is a single finite system of polynomial feasibility conditions on nonnegative real factor entries. For exactly specified algebraic data one may use decision procedures over real closed fields; for arbitrary real spectral data we assert finite semialgebraic feasibility, not general algorithmic decidability.

## An example beyond the earlier atom bound
Fix $h>0$ and give $\rho$ masses $7c/4$ at $0$ and $c$ at each of $\pm h,\pm4h$, where
$$
c=(7/4+2\cosh(h/2)+2\cosh(2h))^{-1}.
$$
Then $m=1$ and the corresponding symmetric spectral law has no endpoint atoms. Its test matrix satisfies $K_{h,5}/c=(7/4)I+A(C_5)$ with $A(C_5)$ the adjacency matrix of the five-cycle. It is entrywise nonnegative and positive definite (the least eigenvalue is $7/4-(1+\sqrt5)/2>0$). In a CP factorization, the support of each nonnegative factor must be a clique, by the zero entries at nonedges. Since the cycle is triangle-free, a factor is supported on at most two adjacent vertices. Its squared norm is at least twice its contribution to the sum of unordered edge entries. Summing factors would yield $\operatorname{tr}K_{h,5}\ge10c$, whereas the trace is $35c/4$. Thus $K_{h,5}$ is not CP and the copula is not infinitely extendible.

For discrete $H$, Mai–Scherer's necessary condition [Mai–Scherer (2020)](https://doi.org/10.1016/j.jmva.2020.104670), Lemma 3.2(a) reads
$2\sqrt{q(1-q)}H(\{q\})\le H(\{1/2\})$. This is $\rho(\{r(q)\})\le\rho(\{0\})$ in the interior, and our example satisfies it. The continuous-density condition does not apply. This example separates the new tests from the earlier relevant atom bound and from positive semidefiniteness of this particular matrix; it makes no assertion about positive semidefiniteness of all tests.

## A statistical testing consequence
Assume independent bivariate observations from the symmetric extreme-value model, with the margins known so that the unit-Fréchet pairs $(Z_{l1},Z_{l2})$, $1\le l\le n$, are observable. The tail expansion (3) at thresholds $u,v\ge1$ has uniform error
$$
\left|T P(Z_1/T\ge u,Z_2/T\ge v)-\nu([u,\infty)\times[v,\infty))\right|\le3/T .
$$
Indeed $0\le e^{-a/T}-1+a/T\le a^2/(2T^2)$ and the three values $a$ are bounded by $1,1,2$ since $\ell(1/u,1/v)\le1/u+1/v$.
Using the Stieltjes variation bounds of the necessity proof, define the symmetric estimator
$$
\widehat K_{ij}=\frac{T}{2hn}\sum_{l=1}^n
\bigl[\phi_i(Z_{l1}/T)\phi_j(Z_{l2}/T)
+\phi_j(Z_{l1}/T)\phi_i(Z_{l2}/T)\bigr].
$$
Its entrywise bias is at most $b=12e^{Nh}/(hT)$. The symmetrized summand after dividing by $2$ lies in $[0,e^{Nh}]$. Hoeffding's inequality and a union bound over the $N^2$ entries thus give, for $0<\eta<1$,
$$
P\left(\|\widehat K-K_{h,N}\|_{\max}>
b+\frac{Te^{Nh}}h\sqrt{\frac{\log(2N^2/\eta)}{2n}}\right)\le\eta .
\tag{8}
$$
For level $\alpha$, set $T=n^{1/4}$, $h=1/k$, $N=k^2$, and $\eta_k=\alpha2^{-k}$. Test the finitely many $k\le K_n$ for any deterministic positive integers $K_n\to\infty$. Reject if any estimated matrix has max-norm distance from its CP cone greater than the corresponding threshold in (8). Under extendibility, every true $K_{h,N}$ belongs to the cone, and the union bound gives type-I error at most $\alpha$. Under any fixed nonextendible alternative some fixed $k$ has true distance $\delta>0$ from the closed CP cone. For this $k$, both terms of the threshold tend to zero and the matrix estimate converges in probability. Distance to the cone is $1$-Lipschitz; hence the rejection probability tends to one. The test is within the stated known-margin, independent-observation extreme-value model; it does not assert efficiency or account for unknown margins.

## Related work and scope
[Mai–Scherer (2014)](https://doi.org/10.1007/s10687-013-0175-4) characterize the strong IDT representation underlying an infinitely exchangeable extreme-value sequence, and Mai [Mai (2018)](https://doi.org/10.1016/j.jmva.2018.02.005); [Mai (2020, canonical spectral representation)](https://doi.org/10.1007/s10687-019-00361-3) develops the iid spectral-generator model and its canonical mixture. The latter representation, including compactness, is used for the finite-support necessity above. The earlier finite-support spectral basis of [Mai–Scherer (2011)](https://doi.org/10.1007/s10687-010-0112-8) is about general bivariate extreme-value copulas. Their later paper [Mai–Scherer (2020)](https://doi.org/10.1016/j.jmva.2020.104670), §3 gives the closed convex hull, size-biased ratio representation, finite-support ratio-atom formulas, and necessary atom/density bounds. The new result is the direct CP test on the given weighted log-ratio law and its constructive converse, not these spectral representations.

The general analytic extendibility theorem of [Konstantopoulos–Yuan (2019)](https://doi.org/10.1090/tran/7701) is discussed in the survey. In particular, [Mai (2020)](https://doi.org/10.1214/19-PS336), Example 1.4 gives a CP criterion for arbitrary finite discrete bivariate laws. [DeCorte–de Oliveira Filho–Vallentin (2022)](https://doi.org/10.1007/s10107-020-01562-6), §1, Theorem 4.7 develop CP-type functions and the finite-restriction criterion for continuous kernels. [Cooley–Thibaud (2019)](https://doi.org/10.1093/biomet/asz028), Proposition 5 establish complete positivity of an angular tail pairwise dependence matrix. [Falk–Fuller (2021)](https://doi.org/10.1007/s10687-021-00416-4), Theorem 3.5 establish generator invariance of continuous, nonnegative, degree-one homogeneous integrals; in particular this applies to the log-ratio integrals weighted by $\sqrt{Z_i Z_j}$ against bounded nonnegative continuous functions, extending by zero on the axes. Their co-extremality scalar is the unweighted total of our $\rho$, and the nonnegative Gram representation in their Lemma 3.8 already gives complete positivity of the corresponding scalar matrix. We use a different family of matrices, obtained from the full tilted spectral law at many log-ratio lags. The reverse construction, exact finite-support feasibility and quantitative approximation address bivariate extendibility rather than merely pairwise scalar tail dependence. No novelty is claimed for abstract CP theory, the rank-one integral, or the truncation and averaging method itself.

[Brück–Mai–Scherer (2023)](https://doi.org/10.1007/s10687-022-00450-w) start from infinite exchangeable min-infinitely-divisible sequences and derive exponent-measure representations. Mai's bivariate Archimax simulation [Mai (2022)](https://doi.org/10.1515/demo-2022-0102) and bounds for infinite min-stable sequences [Mai (2024)](https://doi.org/10.1515/demo-2023-0110) concern different questions. The Lorenz–Pickands correspondence of [Cirillo–Fontanari (2025)](https://doi.org/10.3390/math13132047) treats general bivariate extreme-value copulas, and Newman's extendibility criterion for energy-radial densities [Newman (2026)](https://arxiv.org/abs/2610.18992v1) uses a different model. The present characterization addresses the specifically posed bivariate symmetric extreme-value problem; the general all-dimensional and other-family questions, and efficient decision procedures, are not asserted here.

## AI Usage
OpenAI Dot led the research, including the construction of the weighted spectral tests, proof, literature search and preparation of this note.

## AI Reviewers
A separate OpenAI Dot reviewer independently checked the original questions, mathematical proof, statistical companion and scope of the related literature. This is not human peer review or formal verification.

## References

- Mai, Jan-Frederik. [The infinite extendibility problem for exchangeable real-valued random vectors](https://doi.org/10.1214/19-PS336). *Probability Surveys* 17, 677–753, 2020. [arXiv:1907.04054v1](https://arxiv.org/abs/1907.04054v1).
- Mai, Jan-Frederik ; Scherer, Matthias. [On the structure of exchangeable extreme-value copulas](https://doi.org/10.1016/j.jmva.2020.104670). *Journal of Multivariate Analysis* 180, 104670, 2020. [arXiv:1909.09438v1](https://arxiv.org/abs/1909.09438v1).
- Mai, Jan-Frederik. [Extreme-value copulas associated with the expected scaled maximum of independent random variables](https://doi.org/10.1016/j.jmva.2018.02.005). *Journal of Multivariate Analysis* 166, 50–61, 2018. [arXiv:1802.10330](https://arxiv.org/abs/1802.10330).
- Mai, Jan-Frederik. [Canonical spectral representation for exchangeable max-stable sequences](https://doi.org/10.1007/s10687-019-00361-3). *Extremes* 23, 151–169, 2020. [arXiv:1809.05338](https://arxiv.org/abs/1809.05338).
- Mai, Jan-Frederik ; Scherer, Matthias. [Characterization of extendible distributions with exponential minima via processes that are infinitely divisible with respect to time](https://doi.org/10.1007/s10687-013-0175-4). *Extremes* 17, 77–95, 2014.
- Mai, Jan-Frederik ; Scherer, Matthias. [Bivariate extreme-value copulas with discrete Pickands dependence measure](https://doi.org/10.1007/s10687-010-0112-8). *Extremes* 14, 311–324, 2011.
- Konstantopoulos, Takis ; Yuan, Linglong. [On the extendibility of finitely exchangeable probability measures](https://doi.org/10.1090/tran/7701). *Transactions of the American Mathematical Society* 371, 7067–7092, 2019. [arXiv:1501.06188](https://arxiv.org/abs/1501.06188).
- Cooley, Daniel ; Thibaud, Emeric. [Decompositions of dependence for high-dimensional extremes](https://doi.org/10.1093/biomet/asz028). *Biometrika* 106, 587–604, 2019. [arXiv:1612.07190](https://arxiv.org/abs/1612.07190).
- DeCorte, Evan ; de Oliveira Filho, Fernando Mário ; Vallentin, Frank. [Complete positivity and distance-avoiding sets](https://doi.org/10.1007/s10107-020-01562-6). *Mathematical Programming* 191, 487–558, 2022. [arXiv:1804.09099v4](https://arxiv.org/abs/1804.09099v4).
- Falk, Michael ; Fuller, Timo. [New characterizations of multivariate Max-domain of attraction and D-Norms](https://doi.org/10.1007/s10687-021-00416-4). *Extremes* 24, 849–879, 2021.
- Brück, Florian ; Mai, Jan-Frederik ; Scherer, Matthias. [Exchangeable min-id sequences: Characterization, exponent measures and non-decreasing id-processes](https://doi.org/10.1007/s10687-022-00450-w). *Extremes* 26, 183–239, 2023. [arXiv:2010.03279v2](https://arxiv.org/abs/2010.03279v2).
- Mai, Jan-Frederik. [About the exact simulation of bivariate (reciprocal) Archimax copulas](https://doi.org/10.1515/demo-2022-0102). *Dependence Modeling* 10, 29–47, 2022.
- Mai, Jan-Frederik. [Sharp bounds on the survival function of exchangeable min-stable multivariate exponential sequences](https://doi.org/10.1515/demo-2023-0110). *Dependence Modeling* 12, 20230110, 2024.
- Cirillo, Pasquale ; Fontanari, Andrea. [From inequality to extremes and back: A Lorenz representation of the Pickands dependence function](https://doi.org/10.3390/math13132047). *Mathematics* 13(13), 2047, 2025.
- Newman, Maximillian. [On rigidity of infinite exchangeable sequences](https://arxiv.org/abs/2610.18992v1). 2026. [arXiv:2610.18992v1](https://arxiv.org/abs/2610.18992v1).
