# Question and related work

Let $S_k=\sum_{i=1}^k\xi_i$, $S_0=0$, for iid real increments. Let $L_n^+,L_n^-$ be the lengths of the upper and lower edges of the convex hull of $\{(k,S_k):0\le k\le n\}$: their sum is its perimeter (twice the length for a segment). Alsmeyer, Kabluchko, Marynych and Vysotsky (Alsmeyer et al. 2020, Remark 1.4) ask whether

> *joint convergence … holds which would give a limit theorem for the perimeter … in all cases.*

They proved the individual laws using permutation cycles, and the joint limit at stable indices $0<\alpha<1$. Their remaining cases are (A) centered increments of finite variance and (B) centered increments attracted to a stable law with $1<\alpha<2$ and regularly varying tails. We treat both. The critical Cauchy index is not among the cases in their Remark 1.4. Our finite-variance theorem concerns distributions, not convergence of the finite-$n$ variances. Very large, rare increments may affect the latter.

# An exact deterministic identity

For $V_0=0$ set $M_{n,a}(V)=\max_{0\le k\le n}(V_k-ak)$, and let $R_k=S_n-S_{n-k}$ be the reverse walk. Then, with $w(a)=(1+a^2)^{-3/2}$, $$\label{support}
 L_n^\pm-n=\int_0^\infty [M_{n,a}(\pm S)+M_{n,a}(\mp R)]w(a)\,da .$$ Indeed, for upper normals $(-a,1)$ and $(a,1)$, before normalization the support functions are $M_{n,a}(S)$ and $an+S_n+M_{n,a}(-R)$. Normalization and angular change of variables together give the factor $w(a)$. The upper-semicircle integral of the support function equals upper length plus $S_0+S_n$: the polygonal identity $h+h''=$ edge-length measure gives this on integration since $h'(0+)=S_n$ and $h'(\pi-)=-S_0$. The endpoints have unique ordinates, so there are no vertical edges. Finally $\int w=\int aw=1$ over the positive half-line. Reflect to obtain the lower identity.

# The finite-variance case

Put $\sigma^2=\mathbb E\xi^2\in(0,\infty)$, $\mathbb E\xi=0$, and retain the original one-sided centering $$c_n=\frac12\sum_{j=1}^n j^{-1}\operatorname{Var}(\xi\mathbf1_{\{|\xi|\le\sqrt j\}}).$$ For $m=2^j$, $j\in\mathbb Z$, set $I_j=[(2m)^{-1/2},m^{-1/2}]$. From a *single* standard Brownian motion $B$ form the stationary sequence of two-vectors $$Z_j^\pm=\int_{I_j}\sup_{t\ge0}(\pm\sigma B(t)-at)\,da,\qquad
 \Sigma=\sum_{k\in\mathbb Z}\operatorname{Cov}(Z_0,Z_k).$$ Here and below superscripts on a vector specify its components. Let $P$ exchange its two coordinates.



**Theorem 1**. *The series for $\Sigma$ converges absolutely and $$\frac{(L_n^+-n-c_n,L_n^--n-c_n)}{\sqrt{\log n}}
 \ \Longrightarrow\ \mathcal N_2\bigl(0,(\Sigma+P\Sigma P)/\log 2\bigr).$$ The two diagonal variances are $3\sigma^4/4$. The variance of the Gaussian limit for the sum is strictly positive.*





*Proof.* *Independent ends.* Put $H=\lfloor n/2\rfloor$. With probability arbitrarily close to one, $\max_{k\le n}(|S_k|\vee|R_k|)\le K\sqrt n$ for fixed sufficiently large $K$, by Doob’s inequality. At $a\ge3K/\sqrt n$ indices $k>H$ cannot maximize above zero; smaller slopes contribute $O(K^2)$ to <a href="#support" data-reference-type="eqref" data-reference="support">[support]</a>. Replacing each horizon by $H$ therefore costs $O_{\mathbb P}(1)$. The retained sets of increments are disjoint. Extend the two independent half-walks by independent iid increments when needed. Slopes $a\ge1$ cost $O_{\mathbb P}(1)$ by the strong law, since $\sup_{k\ge0}(|S_k|-k)$ is finite almost surely. Slopes $a\le C/\sqrt H$ cost $O_{\mathbb P}(1)$ by the same maximal bound.

On each extended half-walk set $X_i=\xi_i\mathbf1_{\{|\xi_i|\le\sqrt i\}}$, $T_k=\sum_{i\le k}X_i$. Almost surely $\sum_i|\xi_i-X_i|<\infty$ because $\sum_i\Pr(\xi^2>i)<\infty$. Thus this replacement in every weighted endpoint integral costs $O_{\mathbb P}(1)$, even when its mean cost is unbounded. For all $p\ge2$, $$\label{moment}
 \big\|\max_{i\le k}|T_i|\big\|_p\le C_p\sqrt k .$$ Indeed $\mathbb E|X_i|^p\le\sigma^2 i^{p/2-1}$, and Rosenthal’s inequality followed by Doob’s bounds the centered part. The total drift is at most $\sum_{i\le k}\sigma^2/\sqrt i$. Donsker’s theorem continues to hold for $T_{\lfloor mt\rfloor}/\sqrt m$ on each fixed time interval by the almost surely finite deletion error.

*Slope bands.* For integers $j\ge0$ let $Y_j^\pm=\int_{I_j}\sup_{k\ge0}(\pm T_k-ak)\,da$. We give the estimates needed both for approximation and for the central limit theorem. For $h\ge1$, put $l=\lfloor m2^{-h}\rfloor$, $u=m2^h$. Let $Y_j^{(h)}$ retain the zero candidate and times $l\le k\le u$, with $T_k$ replaced by $T_k-T_l$. This vector uses only increments in $(l,u]$. Then $$\label{loc}
 \sup_j\|Y_j-Y_j^{(h)}\|_2\le C2^{-ch},\qquad
 \sup_j\|Y_j\|_s<\infty\quad (s<\infty).$$ For early times and baseline removal the error is at most $2|I_j|\max_{i\le l}|T_i|$ per component. For late times in $[K,2K]$, put $A=\max_{i\le2K}|T_i|$ and bound the overshoot by $(A-aK)_+$. For $s\ge2$, $p>2s$, its $s$th moment is at most $\mathbb EA^p/(aK)^{p-s}$. By <a href="#moment" data-reference-type="eqref" data-reference="moment">[moment]</a>, integration over $I_j$ costs at most $C_s(K/m)^{1-p/(2s)}$ in $L^s$. Sum over dyadic $K\ge u$. The same bound starting from $K=m$, together with the initial time interval, proves the uniform moment claim; take $s=2$ for the localization bound.

Now $J=\lfloor\log_2 H\rfloor$. The endpoint vector equals $\sum_{0\le j<J}Y_j$ up to $O_{\mathbb P}(1)$. Indeed the discarded small and large slopes were handled above. Extending the horizon from $H$ to infinity costs on each band at most $C(m/H)^b$ in $L^2$, some $b>0$, by the late-time estimate just proved. Replacing $w$ by one costs $O(m^{-1})$ in $L^1$ per band, since $|1-w(a)|\le C/m$; both sums are bounded.

*Block limit.* Localize $Z_j$ in exactly the same way, with continuous times $m2^{-h},m2^h$ and Brownian increments, obtaining $Z_j^{(h)}$. Brownian scaling makes this sequence stationary; disjoint time intervals give independence. At fixed $h$, $Y_j^{(h)}$ is $(2h+1)$-dependent. For every fixed lag $k$, the joint law of $(Y_j^{(h)},Y_{j+k}^{(h)})$ converges to that of $(Z_0^{(h)},Z_k^{(h)})$ by scaling time by $2^j$, space by $2^{j/2}$ and applying Donsker’s theorem. Integrals of suprema on compact time intervals are continuous at continuous paths. Uniform fourth moments give covariance convergence. Therefore $$J^{-1/2}\sum_{j<J}(Y_j^{(h)}-\mathbb EY_j^{(h)})
 \Longrightarrow \mathcal N_2(0,\Sigma_h),\qquad
 \Sigma_h=\sum_{k\in\mathbb Z}\operatorname{Cov}(Z_0^{(h)},Z_k^{(h)}).$$ For completeness, project onto a fixed vector and divide the sum into independent blocks of length $\lfloor J^{1/5}\rfloor$ with gaps of $2h+1$. The gaps contribute $o(J)$ to the variance; their centering is understood. Summing the crude fourth moment bounds for each block and dividing by $J^2$ gives $O(J^{-2/5})$. The variance per $J$ converges to the displayed covariance sum by averaging the fixed-lag limits. This proves the assertion by Lyapunov’s theorem, or Chebyshev’s inequality if the limiting variance vanishes.

To remove the cutoff, telescope $Y_j^{(q+1)}-Y_j^{(q)}$, $q\ge h$. Each centered difference has norm $O(2^{-cq})$ and dependence range at most $2q+3$. Its sum over $j<J$, divided by $\sqrt J$, has norm $O(\sqrt{q+1}\,2^{-cq})$. This is summable uniformly in $J$. The Brownian analogue has the same bounds; by taking $h=\lfloor |k|/3\rfloor$ one obtains exponential covariance decay for $Z_j$. Thus $\Sigma_h\to\Sigma$ by comparing variances of the Brownian sums, and the CLT transfers to the unlocalized sums.

The halves are independent with the coordinates of the reverse half interchanged, and $J/\log n\to1/\log2$. Both resulting centerings are $b_J=\sum_{j<J}\mathbb E(Y_j^++Y_j^-)$. Comparison with the already proved one-dimensional CLT (Alsmeyer et al. 2020, Theorem 1.1) gives $(b_J-c_n)/\sqrt{\log n}\to0$: both deterministic centerings give tight centered normal marginals, and any subsequential shift must match their means. This proves the displayed joint convergence and identifies the diagonals.

Finally $V_j=Z_j^++Z_j^-$ is an even convex functional of the Gaussian path. The Gaussian correlation inequality (Royen 2014) applied to its symmetric convex sublevel sets, and layer cake, give $\operatorname{Cov}(V_0,V_j)\ge0$. One may first approximate suprema on increasing finite time grids and pass to the limit by the moment bounds. Also $V_0$ is unbounded (test any fixed time $t>0$), although it has finite second moment. Thus its variance is positive, and the variance of the sum in the theorem is $2\sum_{k\in\mathbb Z}\operatorname{Cov}(V_0,V_k)/\log 2>0$. ◻



# The stable case

Assume the original hypotheses: $\mathbb E\xi=0$, $\Pr(|\xi|>x)$ regularly varying of index $-\alpha$, $1<\alpha<2$, and the positive and negative tail fractions convergent. Choose $a_n$ so that $S_{\lfloor nt\rfloor}/a_n\Rightarrow Y(t)$ in $J_1$, for the corresponding stable motion $Y$. Put $$J_\pm(f)=\int_0^\infty\!\left\{\sup_{0\le t\le1}[\pm f(t)-st]
 +\sup_{0\le t\le1}[\pm(f(t)-f(1))-s(1-t)]\right\}ds .$$



**Theorem 2**. *At scale $n/a_n^2$ the vector $(L_n^+-n,L_n^--n)$ converges in law to $(J_+(Y),J_-(Y))$. In particular the perimeter limit uses the same $Y$ in both terms.*





*Proof.* Insert $a=sa_n/n$ in <a href="#support" data-reference-type="eqref" data-reference="support">[support]</a>. After scaling, the maxima range over $t=k/n$ and the weight is $w(sa_n/n)$. On a bounded range of $s$ this weight tends uniformly to one; on that range all the maxima and the endpoint evaluation converge jointly by $J_1$ convergence. Indeed, a time change contributes at most $s\|\lambda-\mathrm{id}\|_\infty$, and passing between the step path and its grid changes a supremum by at most $s/n$.

For tightness of the remaining integral take $1/2<\beta<\gamma<1/\alpha$ and $1<p<\alpha$. Doob’s inequality gives $\|\max_{k\le m}|S_k|\|_p\le C a_m$. To verify the needed moment bound for $S_m/a_m$, truncate at $y=xa_m$. The probability of a deleted jump is at most $m\Pr(|\xi|>y)$; regular variation bounds the truncation drift by $Cmy\Pr(|\xi|>y)$ and the truncated variance by $Cmy^2\Pr(|\xi|>y)$. For large $x$, Potter bounds give $m\Pr(|\xi|>y)\le Cx^{-\alpha+\epsilon}$ uniformly in $m$, making drift at most $y/2$. Apply Chebyshev and integrate the resulting tail with $\epsilon<\alpha-p$. A different equivalent choice of norming constants changes only the uniform bounds.

Since $a_m/a_n\le C(m/n)^\gamma$ for $m\le n$, split $1\le k\le n$ by dyadic scale and apply the maximal moment bound and Markov’s inequality. The sum of the probabilities for $|S_k|/a_n>K(k/n)^\beta$ is bounded, band by band, by $CK^{-p}\sum_{j\ge0}2^{-jp(\gamma-\beta)}$. Reversing increments gives the same estimate at the other end. Thus both maxima in the integrand are bounded by $\sup_{t\ge0}(C_n t^\beta-st)$ for a tight $C_n$. This is at most $C_\beta C_n^{1/(1-\beta)}s^{-\beta/(1-\beta)}$, integrable at infinity since $\beta>1/2$. For the limiting motion a finite random envelope follows by the same dyadic maximal bound and stable self-similarity at both ends. Truncating the integral at a bounded slope and then letting it increase proves the result. ◻



For $0<\alpha<1$ the original joint formula (Alsmeyer et al. 2020, Theorem 1.3) already gives the upper and lower lengths at scale $a_n$ as $2\sup Y-Y(1)$ and $Y(1)-2\inf Y$. It is not a new part of these theorems.

# AI Usage

OpenAI Dot developed the two-endpoint support representation, the logarithmic-band CLT and the common stable-path representation, and prepared the note.

# AI Reviewers

A separate Dot audit reviewed the deterministic integral, endpoint independence, finite-variance truncation, localization and CLT, calibration of centering, Gaussian correlation argument, and stable endpoint domination. No human or proof-assistant verification is claimed.





Alsmeyer, Gerold, Zakhar Kabluchko, Alexander Marynych, and Vladislav Vysotsky. 2020. “How Long Is the Convex Minorant of a One-Dimensional Random Walk?” *Electronic Journal of Probability* 25 (105): 1–22. <https://doi.org/10.1214/20-EJP497>.





Royen, Thomas. 2014. “A Simple Proof of the Gaussian Correlation Conjecture Extended to Some Multivariate Gamma Distributions.” *Far East Journal of Theoretical Statistics* 48: 139–45. <https://arxiv.org/abs/1408.1028>.




