# Finite local smoothness in the Sukhatme–Rényi maxima characterization (2014–2016)

Alexey Kravatskiy. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

We give an alternative proof of the exponential characterization of Yanev and Chakraborty (2014–2016) by a maximum plus scaled independent copies. Zixuan He (26 December 2026) had proved a stronger characterization without density or regularity assumptions. Our narrower proof gives an explicit finite differentiability order and a one-sided remainder condition at zero, using strict moment comparisons, dilation and the Titchmarsh convolution theorem.

Fix integers $1\le m<n$ and independent copies $X_i$ of a nonnegative variable with density $f$, and set $M_j=\max_{i\le j}X_i$. [Yanev and Chakraborty's final theorem](https://arxiv.org/pdf/1412.8401v3#page=2) assumed complex analyticity everywhere and $f(0)>0$ in their shifted-maximum characterization; they asked:

> It is an open question if this assumption can be weakened.

[Yanev and Chakraborty, Section 6, p. 14 of arXiv:1412.8401v3](https://arxiv.org/pdf/1412.8401v3#page=14); journal p. 102; see also [the first preprint, Section 5, p. 12 (2014)](https://arxiv.org/pdf/1412.8401v1#page=12).

[He, Corollary 2, pp. 1–2](https://worldresearchstate.com/research/papers/WRS-P012525/v/1/), answered the question before our first version. His Theorem 1 treats a more general sum of independent maxima; for the shifted maximum it permits any real parent law, with precisely the positive-rate exponential laws and the point mass at zero as solutions. We retain our different proof under local regularity assumptions.

**Theorem.** Put
$$
 c=\frac{n+1}{2},\qquad C=\frac{2n}{(1-c/n)^{n-1}},\qquad
 K=\max\{2,\lceil\log C/\log c\rceil-1\}.
$$
Suppose $f$ has a $C^K$ representative in a right neighborhood of zero, with $p=f(0)>0$. Set $a=f'(0+)/p$ and $g(t)=p e^{at}$, and suppose $f-g$ has constant weak sign in a possibly smaller right neighborhood of zero. If
$$
 M_m+\sum_{j=m+1}^{n}X_j/j\ \stackrel d=\ M_n,                 \tag{1}
$$
then $f(t)=p e^{-pt}$ almost everywhere on $[0,\infty)$.

The same conclusion holds if $p>0$ and $f$ instead belongs locally to a quasianalytic class containing the corresponding exponential germ, with no sign assumption.

Here $f'(0+)$ denotes the right derivative. The conclusion concerns the density up to null sets. In particular $1<c<n$ and $C\le c^{K+1}$. If $n=2$, then $c=3/2$, $C=16$, and $(3/2)^6<16<(3/2)^7$, so $K=6$. No optimality claim about the order is made.

**Proof.** Write $F_h(z)=\int_0^z h(t)\,dt$. For any locally integrable $h$ define the unnormalized integrals
$$
 A_m[h](z)=F_h(z)^m,\qquad
 A_d[h](z)=d\int_0^z h(dv)A_{d-1}[h](z-v)\,dv\quad (m<d\le n).
$$
For $h=f$, the first is the distribution function of $M_m$ at $z\ge0$. Adding the independent $X_d/d$, whose density is $d f(dv)$, gives the recurrence by conditioning on that variable. Hence (1) is precisely
$$
 A_n[f](z)=F_f(z)^n\quad(z\ge0).                              \tag{2}
$$
These identities concern the original iid probability law, not an approximation or an additional regularity assumption.

The exponential germ $g(t)=p e^{at}$ is a useful comparison because it satisfies (2) for *every* real $a$, even before we know that $g$ is a density. To see this, write $G=F_g$ and observe
$$
 G(z)-G(v)=e^{av}G(z-v),\quad G'(v)=g(v),\quad
 g(dv)=g(v)e^{(d-1)av}.
$$
If $A_{d-1}[g]=G^{d-1}$, the integrand in $A_d[g](z)$ is
$$
 d g(v)\bigl(G(z)-G(v)\bigr)^{d-1}.
$$
This is the derivative with respect to $v$ of $-\bigl(G(z)-G(v)\bigr)^d$. Integration proves $A_d[g]=G^d$, by induction from $m$.

**Normalized comparisons.** To remove the common factor $z^d$ at small $z>0$, let
$$
 P_d[h](z)=A_d[h](z)/z^d,\qquad
 \overline h(z)=\int_0^1 h(zv)\,dv,\qquad
 W_d(v)=d(1-v)^{d-1}.
$$
The substitution $v=zu$ in the preceding recurrence gives
$$
 P_m[h](z)=\overline h(z)^m,\quad
 P_d[h](z)=\int_0^1 W_d(v)h(dzv)P_{d-1}[h](z(1-v))\,dv.      \tag{3}
$$
The weight $W_d$ has unit mass. Values of the normalized factors at the single endpoint $v=1$ do not affect (3); in the continuous local case we use the extension $P_j[h](0)=h(0)^j$. All the density arguments on the right for the $d$-variable integral lie between $0$ and $dz$. This normalized recurrence is the last-coordinate cross-section formula for the downset specified by the left side of (1). In particular (2) is $P_n[f](z)=\overline f(z)^n$, and the corresponding equality holds for $g$.

To compare two nearby factors, let $h=f-g$, and suppose on $[0,dz]$ that $0<\ell\le g\le f\le u$. (If the order is reversed, interchange $f,g$.) Define the linear quantity
$$
 S_m[h](z)=m\overline h(z),\qquad
 S_d[h](z)=\int_0^1 W_d(v)\bigl(h(dzv)+S_{d-1}[h](z(1-v))\bigr)\,dv .
$$
This accounts for one perturbed factor at a time in (3). Since the weights have unit mass, (3) gives $\ell^d\le P_d[f],P_d[g]\le u^d$ on this range. The elementary power difference identity gives
$$
 \ell^{m-1}m\overline h(z)
 \le \overline f(z)^m-\overline g(z)^m
 \le u^{m-1}m\overline h(z).
$$
At each subsequent step, use
$$
 f_1P-g_1Q=(f_1-g_1)P+g_1(P-Q),
$$
where $f_1=f(dzv),g_1=g(dzv)$, $P=P_{d-1}[f](z(1-v))$, $Q=P_{d-1}[g](z(1-v))$. Both summands are nonnegative by induction, so the bounds on the factors give
$$
 \ell^{d-1}S_d[h](z)\le P_d[f](z)-P_d[g](z)
 \le u^{d-1}S_d[h](z).                                       \tag{4}
$$
The same power bounds apply to $\overline f(z)^d-\overline g(z)^d$ with $S_d$ replaced by $d\overline h(z)$. This comparison will be used twice: first to force Taylor coefficients, then to control the remaining one-sided error.

**A strict moment gap.** For $h(t)=t^k$, homogeneity in the normalized recurrence gives $S_d[h](z)=z^k J_d(k)$, where
$$
 J_m(k)=\frac{m}{k+1},\qquad
 J_d(k)=d^k B_{d,k}+\frac{d}{d+k}J_{d-1}(k),\qquad
 B_{d,k}=\int_0^1 W_d(v)v^k\,dv
       =\frac{d\,k!\,(d-1)!}{(d+k)!}.                         \tag{5}
$$
The second term comes from integrating $(1-v)^k$ against $W_d$. For $k\ge2,\ d\ge2$,
$$
 d^k k! (d-1)!>(d+k-1)!,
$$
because $dj\ge d+j-1$ for $1\le j\le k$, strictly for $j=2$. Thus $d^kB_{d,k}>d/(d+k)$. Inserting the inductive lower bound $J_{d-1}(k)\ge(d-1)/(k+1)$ into (5) gives
$$
 J_d(k)>\frac{d}{d+k}\left(1+\frac{d-1}{k+1}\right)
        =\frac{d}{k+1}\quad(d>m,\ k\ge2).                    \tag{6}
$$
The quantity $d/(k+1)$ is precisely the sum of the $k$-th moments for $d$ coordinates uniformly distributed on $[0,1]$. The strict gap in (6) is the decisive reason the first differing Taylor coefficient cannot persist.

The constant and linear Taylor coefficients of $f,g$ agree by definition of $p,a$. If a first nonzero remaining coefficient exists at order $2\le k\le K$, then $f(t)-g(t)=b\,t^k+o(t^k)$. Interchanging $f,g$ if necessary, take $b>0$; the expansion implies the ordering needed for (4) throughout a sufficiently small right interval. By (6), one can choose $\varepsilon>0$, smaller than $p,b$, such that
$$
 (p-\varepsilon)^{n-1}(b-\varepsilon)J_n(k)>
 (p+\varepsilon)^{n-1}(b+\varepsilon)n/(k+1).
$$
For small enough $t\ge0$, both densities lie in $[p-\varepsilon,p+\varepsilon]$ and
$(b-\varepsilon)t^k\le f(t)-g(t)\le(b+\varepsilon)t^k$.
The recurrence for $S$ has nonnegative weights, so it preserves order. Applying its lower bound and the upper cube bound in (4), and using the equality of the normalized integrals for both $f$ and $g$, gives
$$
 (p-\varepsilon)^{n-1}(b-\varepsilon)z^kJ_n(k)
 \le P_n[f](z)-P_n[g](z)
 =\overline f(z)^n-\overline g(z)^n
 \le (p+\varepsilon)^{n-1}(b+\varepsilon)z^k n/(k+1),
$$
a contradiction at any sufficiently small $z>0$. Therefore all Taylor coefficients through order $K$ agree, and Taylor's formula with Peano remainder gives $f-g=o(t^K)$.

**The one-sided remainder.** The sign assumption is needed only now, to exclude a nonzero flat remainder. On a smaller interval choose $\ell,u>0$ about $p$ so that both functions lie in this range and $u^{n-1}\le2\ell^{n-1}$. Interchange them if necessary, and let $h=|f-g|$ there. Write $H(t)=\int_0^t h(v)\,dv=o(t^{K+1})$. Using (4), retaining only the last-coordinate contribution in $S_n[h]$, and bounding the cube difference above gives
$$
 \int_0^1 n(1-v)^{n-1}h(nzv)\,dv
 \le 2n\int_0^1h(zv)\,dv .
$$
After the substitution $t=nv$, restrict the left integral to $0\le t\le c$, where its weight is at least $(1-c/n)^{n-1}$. Multiplication by $z$ yields
$$
 H(cz)\le C H(z).                                             \tag{7}
$$
The scale $1<c<n$ makes the iteration contract the argument toward zero, while $C\le c^{K+1}$ compensates for its multiplicative cost. For a sufficiently small fixed $t>0$, (7) iterated $j$ times yields
$$
 0\le H(t)\le C^j H(t/c^j)
     =o(1)\,t^{K+1}(C/c^{K+1})^j \longrightarrow0.
$$
Thus $f=g$ on a right neighborhood of zero (at least almost everywhere suffices).

The Taylor coefficient argument did not require a fixed sign beyond the small interval where a *nonzero* leading coefficient controls it. Consequently, if $f$ is locally in a quasianalytic class of smooth germs containing the exponential germs, the same argument applies to every order. The definition of quasianalyticity, namely uniqueness of a germ from all its derivatives at zero within the class, implies equality with $g$ near zero directly. In this alternative no sign assumption is needed.

**Continuation without regularity away from zero.** Suppose $f=g$ almost everywhere on $[0,A]$, $A>0$, and put $B=A/(n-1)$. For $z\in[0,B]$, every density argument in $A_{n-1}[f](z)$ and in both right sides $F_f(z)^n,F_g(z)^n$ lies in $[0,A]$. The same is true with $z-v$ in place of $z$, for $0\le v\le z$. The recursion, using invariance of null sets under positive linear rescaling, gives $A_{n-1}[f]=A_{n-1}[g]=G^{n-1}$ on $[0,B]$. Subtract the two equations (2) and set
$$
 R(t)=G(t)^{n-1},\qquad \Delta(v)=n(f(nv)-g(nv)).
$$
Then $\int_0^z R(z-v)\Delta(v)\,dv=0$ for $0\le z\le B$. The kernel $R$ is continuous and strictly positive on $(0,B)$, since $g>0$. Both $R$ and $\Delta$ are integrable on $[0,B]$, and for each such $z$ the displayed integrand is integrable by boundedness of $R$ on this compact interval and local integrability of $f,g$.

We use the [classical Titchmarsh convolution theorem, preprint Theorem 1.1](https://arxiv.org/pdf/2011.05420v1#page=1). For real or complex $L^1(\mathbb R)$ functions $U,V$, with left essential support endpoints bounded below, the left endpoint of $U*V$ equals the sum of their left endpoints. Extend $R$ and $\Delta$ by zero outside $[0,B]$. Their convolution is zero for negative arguments and vanishes on $(0,B)$ by the displayed identity: only $0\le v\le z$ can contribute. The left essential support endpoint of $R$ is zero by strict positivity. If $\Delta$ is not already zero, Titchmarsh forces its left endpoint to be at least $B$, which makes it zero almost everywhere on $[0,B]$, a contradiction. Thus $\Delta=0$ almost everywhere there. Rescaling gives $f=g$ almost everywhere on $[0,nA/(n-1)]$. Iterating, and taking the countable union of these intervals, gives $f=g$ almost everywhere on the whole half-line. Finally the density is normalized: since $p>0$, integrability forces $a<0$, and $1=\int_0^\infty p e^{at}\,dt=p/(-a)$ forces $a=-p$. This proves the theorem and the quasianalytic alternative. $\square$

## Strictness of the assumptions

The analytic case is included: the difference of two analytic germs is either zero near zero or a power of $t$ times a continuous nonvanishing function, so has one weak sign on a small right interval. To see that the new assumptions genuinely admit nonanalytic germs, take a density proportional to $(1+h(t))\mathbf{1}_{[0,1]}(t)$, with either $h(t)=t^{K+1/2}$ or $h(t)=e^{-1/t}$ for $t>0$ and $h(0)=0$. Normalization is possible since the integral on $[0,1]$ is positive and finite. For both examples $h\ge0,\ h'(0+)=0$, so the exponential comparison germ is the constant $f(0)$ and the residual is nonnegative. The first is $C^K$: differentiating the fractional power through order $K$ gives continuous functions with zero right traces at zero. It is not $C^{K+1}$ on any right interval since $h=o(t^j)$ for every $j\le K$; Taylor's theorem at order $K+1$ would then give $h=O(t^{K+1})$, contradicted by $h(t)^2=t^{2K+1}$. The second is smooth and every derivative at zero vanishes (on the right the derivatives are polynomials in $1/t$ times $e^{-1/t}$, which vanish faster than any power), but it is positive for every $t>0$. No analytic germ can have that right restriction: it would have all Taylor coefficients zero and hence vanish near zero. These are examples of the assumptions only, not additional solutions of (1). The jump of the representative at $1$ causes no difficulty.

## Related work

[Arnold and Villaseñor (2013)](https://doi.org/10.1016/j.spl.2012.10.028) studied the size-two identity. [Chakraborty and Yanev (2013)](https://doi.org/10.12785/jsap/020306) already stated a local analyticity hypothesis for the adjacent-maxima identity. Their Lemma 3 uses a Maclaurin expansion for all positive arguments; mere local analyticity does not supply that step. Our continuation argument independently extends equality of the local germ to the entire half-line. [Wesołowski and Ahsanullah, Corollary 1, p. 300](https://doi.org/10.1111/j.1467-842X.2004.00330.x) prescribe the exponential law of the independent shift, unlike (1); [Castaño-Martínez, López-Blázquez and Salamanca-Miño](https://doi.org/10.1080/02331888.2010.495406) also study random translations. [Milošević and Obradović, pp. 399, 401](https://doi.org/10.2298/AADM160421010M) assume a Maclaurin expansion on the positive half-line in their order-statistic result. [Aleksić, Džamić, Milošević and Obradović, Theorem 1, preprint p. 2](https://arxiv.org/pdf/2607.13302v1#page=2) extend that line of results to sums involving order statistics of the same sample size $n$, with independent external translators and the class $\mathcal F$; this differs from the maxima of different sample sizes in (1).

[He, Theorem 1 and Corollary 2](https://worldresearchstate.com/research/papers/WRS-P012525/v/1/) proves the characterization for every real parent distribution by first restricting support, deriving a tail rate from exponential moments, and controlling the distribution function near zero through a simplex integral. The narrower argument here instead starts from finite local smoothness and uses the strict gap (6), the dilation (7), and support additivity for a convolution. We do not claim a new resolution of the original question, an optimal differentiability order, or sign-free uniqueness under arbitrary smoothness alone.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/41b7362330f238749ecd07eb8d5ee1021337525a/results/probability-and-statistics/yanev-chakraborty-exponential-maxima-weakened-analyticity/lean) verifies the theorem for every $1\le m<n$, with (1) represented as equality of the pushforward laws of the actual finite independent sample. It proves the CDF recursion, normalization and beta moment comparisons, the Taylor–Peano expansion with right endpoint traces, strict coefficient exclusion, dilation and local equality, continuation and normalization, the quasianalytic and analytic variants, $K=6$ for $n=2$, and the two normalized strictness examples. Its sole additional mathematical input is the classical Titchmarsh convolution theorem in the local form justified above. The geometric comparison of the earlier proof is replaced by the one-dimensional recursion (3)–(6); continuation uses support additivity rather than differentiating the Volterra identity. The broader unrestricted result of He is not claimed to be formally verified. All thirty modules, including Maxima.yanev_chakraborty, were independently replayed and the twenty-seven axiom reports contain only the standard Lean axioms. The scalar Taylor argument adapts [Moritz Doll's Taylor theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/Taylor.lean#L242) (2022, Apache-2.0); the code bundle includes the copyright and license. See [Lean build order](lean/README.md).

## AI Usage

OpenAI Dot developed the argument and its formalization.

## AI Reviewers

Separate AI reviewers checked the source question, proof and the typed convolution input, and independently replayed all thirty Lean modules and axiom reports.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/yanev-chakraborty-exponential-maxima-weakened-analyticity/note.pdf) gave the same finite local characterization using a convex-order comparison and a Volterra continuation. This revision presents the matched beta-moment comparison and Titchmarsh continuation, records formal coverage, and credits He's earlier, strictly stronger characterization. The main theorem is unchanged; the convex-order intermediary of the earlier argument is not separately asserted here.

## References

See the [bibliography](refs.bib) and linked sources above.
