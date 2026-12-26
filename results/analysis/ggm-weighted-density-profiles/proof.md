# Proof: An exact criterion for all weighted density profiles
Write \(s=\alpha+1\). Given prescribed functions \(l(s)=d(s-1), u(s)=\bar d(s-1)\) on \(s>0\), continuous, l nonincreasing and u nondecreasing, \(0\le l\le u\le1\), let \(L=d(-1)\), \(U=\bar d(-1)\). Define
\[
  k_{s,t}(x)=s e^{-s(t-x)}1_{\{x\le t\}},\qquad (s>0,\ t\in\mathbb R).
\]
The following conditions are necessary and sufficient for some \(A\subset\mathbb N\) to have exactly all these lower and upper densities.

(i) Endpoint restriction: \(\sup_{s>0}l(s)\le L\le U\le\inf_{s>0}u(s)\).

(ii) For each rational \(s_0>0\), separately for \(e=l(s_0)\) and \(e=u(s_0)\), and every finite list \((s_i,t_i)_{i=1}^{m}\) with rational \(s_i>0\), \(t_i=\log q_i,\ q_i\in\mathbb Q_{>0}\), define \(L_i=l(s_i),U_i=u(s_i)\), and append one extra index 0 with \((s_0,t_0)=(s_0,0)\), \(L_0=U_0=e\). For every rational vector \(c=(c_0,\dots,c_m)\) require
\[
 \boxed{\quad \sum_{i=0}^m \bigl(\max(c_i,0)L_i+\min(c_i,0)U_i\bigr)
 \ \le\ \int_\mathbb R\left(\sum_{i=0}^m c_i k_{s_i,t_i}(x)\right)_+\,dx.\quad} \tag{C}
\]
Duplicates are allowed. There are only countably many tests, and each left side uses finitely many values of the specified functions. Every right side is an explicitly computable real algebraic number independent of the functions. Indeed let D be a common positive integer denominator of the \(s_i\) and put \(z=e^{x/D}\). On intervals between the finitely many breakpoints \(z_i=q_i^{1/D}\), the integrand times \(dx\) becomes the positive part of the polynomial
\[
 D\sum_{\{i:z\le z_i\}} c_i s_i q_i^{-s_i} z^{D s_i-1}\,dz.
\]
The exponent \(D s_i-1\) is a nonnegative integer. The coefficients and breakpoints are algebraic, and the domain is \((0,\max_i z_i]\); find real algebraic roots on each piece and integrate the polynomial where positive. Thus (C) gives a countable system of finite numerical algebraic-constant linear inequalities with no undescribed control/function/set as additional unknown. It is not a finite algorithm for verifying arbitrary input functions, and no claim that some simpler family of two-rate conditions suffices.

## Proof
### 1. Logarithmic-time continuous encoding, exact rounding
For any measurable \(0\le h(t)\le1\) on \(\mathbb R\), define \(D_s^h(t)=\int k_{s,t}(x)h(x)dx=\int_0^\infty s e^{-sv}h(t-v)dv\). Relate this to \(w(x)=h(\log x)\) for \(x\ge1\). If \(N\ge1\) and \(T_N=\log(N+1)\), then
\[
 D_s^h(T_N)=s(N+1)^{-s}\int_1^{N+1}x^{s-1}w(x)dx+O((N+1)^{-s}).
\]
Also \(T_N^{-1}\int_0^{T_N}h(t)dt=(\log(N+1))^{-1}\int_1^{N+1}w(x)dx/x\).
Define \(F(n)=\int_1^{n+1}w(x)dx\), \(F(0)=0\), \(a_n=\lfloor F(n)\rfloor-\lfloor F(n-1)\rfloor\in\{0,1\}\) and \(A=\{n:a_n=1\}\). Let \(w_n=\int_n^{n+1}w\). All partial discrepancies \(\sum_{n=1}^N(a_n-w_n)\) lie in \((-1,0]\). Abel summation gives, for fixed \(\alpha\ge-1\),
\[
 \left|\sum_{n=1}^N n^\alpha(a_n-w_n)\right|\le 2\max(1,N^\alpha),
\]
and the error between \(\sum n^\alpha w_n\) and \(\int_1^{N+1}x^\alpha w(x)dx\) is bounded by the sum of absolute consecutive differences of the monotone weight, at most \(\max(1,(N+1)^\alpha)\). Divide by \(\sum_{n\le N}n^\alpha\sim N^{\alpha+1}/(\alpha+1)\) if \(\alpha>-1\), and \(\sim\log N\) if \(\alpha=-1\); all discrepancies tend to zero. Conversely any \(A\) corresponds to \(w(x)=1_A(\lfloor x\rfloor)\), hence \(h(t)=w(e^t)\) for t≥0 and arbitrary for t<0, with same negligible quadrature discrepancy.

The mesh of \(T_N\) tends to zero and \(D_s^h(t)\) is Lipschitz in t (for example it satisfies \((D_s^h)'=s(h-D_s^h)\) a.e.). The Cesàro average is also continuous with vanishing variation on these shrinking gaps. Consequently the liminf/sup of all discrete densities are exactly the liminf/sup of \(D_s^h(t)\) as \(t\to\infty\), and \(\alpha=-1\) corresponds to liminf/sup \(t^{-1}\int_0^t h\).

### 2. Necessity and finite-dimensional support criterion
For each s>0, \(\int_0^t(D_s^h-h)=(D_s^h(0)-D_s^h(t))/s\) is bounded uniformly in t. This gives
\(l(s)\le L\le U\le u(s)\), hence (i).
Fix rational \(s_0\) and e equal to either endpoint of its realized profile. Choose \(t_n\to\infty\) such that \(D_{s_0}^h(t_n)\to e\). The functions \(h(t_n+\cdot)\) are in the weak*-compact set
\(\mathcal Q=\{v\in L^\infty(\mathbb R):0\le v\le1\}\)
and have a weak*-convergent subsequence because \(L^1(\mathbb R)\) is separable. Its limit v satisfies
\[
  l(s)\le D_s^v(t)\le u(s)\quad\forall s>0,\ t\in\mathbb R,\qquad D_{s_0}^v(0)=e. \tag{W}
\]
Indeed \(k_{s,t}\in L^1\), and \(D_s^h(t_n+t)\) lies asymptotically within the desired interval for every fixed pair. Convolving with k is jointly continuous in (s,t) on \(s>0\) by translation/dominated convergence in L¹. No uncountable exceptional set issue: convergence weak* is over every fixed L¹ test. Since \(0\le v\le1\), for each finite list (C) follows by bounding \(\sum c_i D_{s_i}^v(t_i)\) below by the left side and above by the positive-part integral.

Conversely, assuming (C), a witness v for (W) exists for each pinned target. For a finite list of constraints consider compact convex set
\(K=\{(\int v k_{s_i,t_i})_i:v\in\mathcal Q\}\)
and the compact box \(B=\prod_i[L_i,U_i]\). Then
\[
 \inf_{b\in B} c\cdot b=\sum_i (\max(c_i,0)L_i+\min(c_i,0)U_i),\quad
 \sup_{z\in K}c\cdot z=\int(\sum_i c_i k_{s_i,t_i})_+.
\]
The second equality is attained at the indicator of the positive region of the sum of kernels. Two disjoint compact convex sets admit a strict separating linear functional (choose the difference of closest points). Thus (C) for real c implies K∩B nonempty. Rational c suffice by continuity of both sides (positive part Lipschitz and each k has L¹ norm1). For all finite constraint sets together with same distinguished equality, weak*-compactness and finite intersection property give a single v∈Q satisfying all rational/log-rational constraints and the equality. Continuity of l,u and of convolution in (s,t) extends them to all s>0,t∈R, proving (W).

### 3. Sufficiency by slow gluing with logarithmic endpoints
Define \(\mathcal K\) to be all \(v\in\mathcal Q\) such that \(D_s^v(t)\in[l(s),u(s)]\) for every s>0 and t∈R. It is translation invariant and convex. By (i), every constant c∈[L,U] belongs to K. By Step 2, for every rational s and either endpoint there is a concrete witness \(v_j\in K\) with \(D^{{v_j}}_{s_j}(0)=e_j\). Enumerate pairs (rational s, lower or upper) in an infinite sequence in which each pair recurs infinitely often.

We construct one h on all R as a time-dependent convex combination of countably many fixed functions in K (including constant L,U and shifted witnesses). Weight vector \(\lambda(t)\) is nonnegative, sums to one, at most two nonzero coordinates at all times. Begin with constant L on t≤0. At stage j, transition from previous constant to \(C_j=L\) for odd j, \(C_j=U\) for even j, over duration j, with linearly changing weights. Hold that constant for sufficiently long time \(M_j\); let \(T_j\) be the end of this plateau. Choose \(M_j\) so large that preceding stage-start time plus the initial transition duration divided by \(T_j\) is ≤1/j, and
\[
 \frac{\sum_{i=1}^j 2i}{T_j}\le 1/j.
\]
This is possible since all earlier times fixed. Next transition over interval \([T_j,T_j+j]\) from constant \(C_j\) to \(v_j(\cdot-t_j)\) where \(t_j=T_j+j\). Then transition over \([t_j,t_j+j]\) back to \(C_j\). At \(t_j\) the translated witness weight is exactly 1. All weight changes have ℓ¹ speed ≤2/j during stage j. This specifies h unambiguously, including arbitrary \(v_j\) representatives in [0,1] pointwise. No new witness intervals on negative times.

For each fixed s>0,
\[
 \left|D_s^h(t)-\sum_i\lambda_i(t)D_s^{u_i}(t)\right|
 \le \int_0^\infty s e^{-sv}\|\lambda(t-v)-\lambda(t)\|_1\,dv\longrightarrow0,
\]
where \(u_i\) are the constant and translated complete trajectories in \(\mathcal K\). To see the limit, fix V>0; on \(0\le v\le V\) every sufficiently late interval has speed bound tending to zero, so the integrand's norm difference tends uniformly to 0; on v>V bound it by 2 and then V→∞. The frozen-weight convex combination \(\sum_i\lambda_i(t)D_s^{u_i}(t)\) belongs to [l(s),u(s)]. Thus eventual liminf and limsup are contained in that interval. At every recurrent target (s,e), \(D_s^h(t_j)=D_s^{v_j}(0)+o(1)=e+o(1)\). This yields exact endpoints for rational s. For all real s>0, use uniform-in-t estimate
\(|D_s^h(t)-D_{s'}^h(t)|\le\int_0^\infty|s e^{-sv}-s'e^{-s'v}|dv\)
which tends to zero for \(s'\to s\); liminf and limsup inherit this continuity and match the continuous l,u everywhere.

Outside probe intervals \([T_j,T_j+2j]\), h is a mixture of constants in [L,U]. The total proportion of probe-time among [0,t] tends to 0: within stage j after its plateau, the total probe length so far is at most \(\sum_{i≤j}2i\), divided by \(t≥T_j\) it is ≤1/j. During the initial transition/new plateau before \(T_j\), only previous probes occur and denominator ≥T_{j-1}; ratio ≤1/(j−1). Therefore every Cesàro limit lies in [L,U]; at end \(T_j\) of each alternating plateau, \(|T_j^{-1}\int_0^{T_j}h-C_j|\le1/j\), by choice of duration. So logarithmic endpoint values exactly L,U, including L=U. Step 1 constructs the required single subset \(A\) with all densities simultaneously.

### 4. Separate upper or lower prescribed profile, source reprise
For only a prescribed continuous nondecreasing upper profile u on s>0 with endpoint U≤inf u(s), apply the criterion with l≡0,L=0: existence of original upper profile implies every upper pinned test by actual witnesses, while l≡0 pinned tests hold by constant-zero trajectory. Necessity of all listed inequalities for these reduced targets and sufficiency follow as above. Similarly for lower profile l, choose u≡1 and U=1. These give Grekos 2009 §2.1 as direct consequences, no separate count.


## Related work
The 2020 [Bukor–Filip–Tóth hierarchy theorem](https://doi.org/10.1216/rmj.2020.50.467) prescribes countably many densities for the iteratively logarithmic hierarchy, distinct from the power-weight continuum. [Bukor et al. (2022)](https://doi.org/10.1186/s13660-022-02885-y) obtain sharp two-weight comparisons. An obstruction beyond monotonicity follows from D₂≥D₁², as derived in the PDF. The separate 2009 question is a direct consequence of this earlier paired question.
