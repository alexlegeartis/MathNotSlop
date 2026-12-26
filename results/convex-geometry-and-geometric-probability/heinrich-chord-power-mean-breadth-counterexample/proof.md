# Heinrich 2014 Conjecture 2: the mean-breadth lower bound for chord powers
Frozen 2026-12-26; geom26-146, key heinrich-2014-conjecture2-chord-power-mean-breadth. Full universal conjecture refutation in the intended (nonendpoint) range; independent root mathematical review PASS (26 Dec 2026). No claim about Davy's different (14), nor the optimum at a fixed dimension.

## Primary source and priority
Lothar Heinrich, Lower and Upper Bounds for Chord Power Integrals of Ellipsoids, Applied Mathematical Sciences 8 (2014), 8257–8269, DOI 10.12988/ams.2014.411913. Received Sept 1, published Nov 25, 2014. Primary publisher PDF:
https://www.m-hikari.com/ams/ams-2014/ams-165-168-2014/heinrichAMS165-168-2014.pdf#page=11
Printed p.8267, Conjecture 2, Eq. (22) visually verified from page image. The question begins "For any convex body \(K\subset\mathbb R^d\) with inner points and \(k\ge0\),". It proposes the two-sided inequality (paraphrased formula, same constants)
\[
 \frac{2^kd\kappa_{d+k}}{\kappa_d\kappa_{k+1}}
 (2/b(K))^{d-k}
 \le I_{k+1}(K)/V(K)^2
 \le \frac{2^kd\kappa_{d+k}}{\kappa_d\kappa_{k+1}}
 \bigl(\kappa_d/V(K)\bigr)^{(d-k)/d},
\]
with ball-only equality. Here I_p and b as in pp.8257,8261 below. The preceding discussion treats integer \(0\le k\le d-1\) (and the separate upper inequality (7) for 0≤k≤d). Our witness uses d=5,k=3, strictly inside that intended range and not the mentioned k=d-1 case. This is not a typo counterexample. Source (7) upper bound is classical and untouched. The earlier Davy ratio conjecture (14) is a different question.
 
Live actual repository main README 781134 chars, no exact Heinrich/chord-power/DOI/mean-breadth match (one unrelated Gardner–Soranzo–Volčič chord-power tomography row). Complete official LTS export https://lefttosolve.com/api/solved 90970 rows with zero exact relevant author/DOI/title or chord-power hits (screen before substantive attack at ~06:52 UTC). Targeted exact modern searches found no direct refutation. Related: Davy (1984), Inequalities for moments of secant length, is the different surface-area ratio question; Heinrich's planar 2009 conjecture \(P(K)I_2(K)\ge32|K|^2/3\) is distinct, and the 2026 preprint On Gamow's liquid drop model in dimension two, https://arxiv.org/abs/2612.13277, Cor.3.1 explicitly solves that planar inequality, not ambient mean-width question. Heinrich's later Some inequalities for chord power integrals of parallelotopes, Monatsh. Math. 181 (2016), 821–838, DOI10.1007/s00605-016-0888-y, official abstract https://link.springer.com/article/10.1007/s00605-016-0888-y, studies special parallelotopes/cuboids, not products of balls. Full journal and advertised author repository 2015 preprint https://opus.bibliothek.uni-augsburg.de/opus4/3174, attempted deliver/file and files links, not retrieved (publisher paywall, repository HTML/error in place of PDF). Thus cannot rule out an exact prior observation in its text. 2015 author's lecture abstract https://www2.karlin.mff.cuni.cz/~rataj/sem-stoch-geom/Lothar_2015.pdf discusses lower/upper extremal comparisons for parallelotopes and Davy and says analogous bounds for ellipsoids in 2014; it does not explicitly discuss generalized Conj2 counterexamples. No absolute novelty/firstness claim.

## Normalization and reduction
\(B^m\) denotes the Euclidean unit m-ball, \(\kappa_m=|B^m|\).
For convex body K in R^d, direction u on S^{d-1}, z in u-perp, chord length \(\ell_{K,u}(z)=\mathcal H^1(K\cap(z+\mathbb R u))\). Heinrich's Eq.(1) is
\[
 I_p(K)=\tfrac12\int_{S^{d-1}}\int_{u^\perp}\ell_{K,u}(z)^p\,dz\,d\sigma(u)
\]
for p>0, ordinary (not probability) surface measure. Eq. in Section3 defines mean breadth by \(b(K)=\frac{2}{d\kappa_d}\int_{S^{d-1}} h_K(u)\,d\sigma(u)\). Thus \(a(K):=b(K)/2=\mathbb E_U h_K(U)\) with U uniform on the sphere, translation invariant.

Let \(s=d+1-p\) satisfy \(0<s<d\), so p>1, and let X,Y be independent uniform in K. Then
\[
 I_p(K)=\tfrac{p(p-1)}2 |K|^2 \mathbb E\|X-Y\|^{-s}.
\]
Proof: polar difference coordinates y=x+ru and Tonelli give the unnormalized double integral of |x-y|^{-s} as \(\int_{S^{d-1}}\int_0^\infty r^{d-1-s}\int 1_K(x)1_K(x+ru)\,dx\,dr\,d\sigma(u)\). On each parallel line the overlap has length (\ell-r)_+. Integrating r, with d−1−s=p−2, yields \(\ell^p/[p(p-1)]\). The identity follows including the factor 1/2.
At p=k+1, the ball constant in Conj2 is exactly \(I_p(B^d)/\kappa_d^2\): directly on any u,
\[
 I_p(B^d)=2^{p-1}d\kappa_d\int_{B^{d-1}}(1-|z|^2)^{p/2}dz
 =2^{p-1}d\kappa_d\,\frac{\kappa_{d+p-1}}{\kappa_p}.
\]
Consequently the lower conjecture is equivalent for \(1\le k\le d-1\), s=d−k, to
\[
 Q_s(K):=a(K)^s \mathbb E\|X-Y\|^{-s}\ \ge\ Q_s(B^d).
\]

## Explicit five-dimensional refutation
Take \(d=5, k=3\) (p=4,s=2), \(K=B^4\times[-\epsilon,\epsilon]\) with \(\epsilon=1/10000\). K is centrally symmetric, full dimensional and compact. Its uniform random vector is (A,T) with A uniform in B^4, T uniform in interval independent. For two independent samples,
\[
 \|(A,T)-(A',T')\|^{-2}\le\|A-A'\|^{-2}
\]
a.s. Hence its inverse-square energy is ≤ the B^4 inverse-square energy.

For any m>s the exact ball energy E_{m,s} is
\[
 E_{m,s}=\frac{m\kappa_{m-1}}{\kappa_m}\frac{2^{m-s}}{m-s}B\left(\frac{m-s+1}{2},\frac{m+1}{2}\right).
\]
Indeed the overlap volume of two unit m-balls at center distance r≤2 is \(2\kappa_{m-1}\int_{r/2}^1(1-t^2)^{(m-1)/2}dt\) (two congruent caps, perpendicular slice areas); write the double integral using the radial difference, divide by \(\kappa_m^2\), and interchange r∈[0,2t] with t∈[0,1]. Integral of r^{m−1−s} gives (2t)^{m−s}/(m−s), substitution t² gives beta. Directly:
m=4,s=2: \(\kappa_3/\kappa_4=8/(3\pi)\), \(B(3/2,5/2)=\pi/16\); E=4/3.
m=5,s=2: \(\kappa_4/\kappa_5=15/16\), \(B(2,3)=1/12\); E=25/24.

Support \(h_K(u)=\sqrt{1-u_5^2}+\epsilon|u_5|\).
Uniform U_5 on the sphere S^4 has density \((3/4)(1-t^2)\) for -1<t<1. Hence \(\mathbb E\sqrt{1-U_5^2}=(3/4)(3\pi/8)=9\pi/32\).
Using \(|U_5|\le1\) and \(\pi<1571/500\) (classical rational upper bound 355/113 is already smaller), 
\[
 a(K) \le 9\pi/32+\epsilon < 14139/16000+1/10000=70703/80000.
\]
Exact integer square: \(70703^2=4\,998\,914\,209<5\,000\,000\,000=(25/32)\,80000^2\). Thus
\[
 Q_2(K) \le (4/3)a(K)^2 < (4/3)(25/32)=25/24=Q_2(B^5).
\]
This violates the proposed lower bound with its exact normalization, using the interior of intended k-range. A second larger-margin witness d=6,k=4, K=B^5×[-1/100,1/100], if desired: E_{5,2}=25/24 and E_{6,2}=9/10 from the same beta formula; by Cauchy E sqrt(1-U_6²)≤sqrt(5/6)<11/12. Thus Q₂(K) <(25/24)(139/150)²=19321/21600<9/10. Optional, not a separate problem.
 
Smooth symmetric positive-curvature witnesses follow by approximating K in Hausdorff distance by even spherical smoothing of its support function plus arbitrarily small constant (standard rotation mollification and a ball), making \(\nabla_S^2 h+hI\) positive definite. Width averages continuous. For bounded K_j→K full dimensional, volumes and indicator functions converge in L1. The energy double integral is continuous since on a common enclosing ball \(\sup_x\int |x-y|^{-s}\,dy<\infty\) for s<d, and by difference of products the L1 indicator error times this bound controls the double-integral difference. Strict inequality persists.

## Additional quantitative conclusion: no dimension-independent fraction
For every fixed real s>0, the sharp dimensional *order* of the minimal mean-breadth-normalized Riesz energy is
\[
 \inf_{\substack{K\subset\mathbb R^d\\K\text{ convex body}}}Q_s(K)\asymp_s d^{-s/2}
 \quad(d\longrightarrow\infty).
\]
In particular, for fixed positive integer s and \(k=d-s\), the conjectured lower factor fails by a factor of order \(d^{s/2}\) in the worst case.

Lower: let D be the diameter, attained by x,y in K. Width \(h_K(u)+h_K(-u)\ge|u\cdot(x-y)|\), giving \(a(K)\ge (D/2)\mathbb E|U_1|\). All distances ≤D give \(Q_s(K)\ge(\mathbb E|U_1|/2)^s\). The spherical first-coordinate expectation is \(\Gamma(d/2)/[\sqrt\pi\,\Gamma((d+1)/2)]\asymp d^{-1/2}\). 
Upper: fix integer m>s; for d>m, let K=B^m×d^{-1}B^{d-m}. Product law implies inverse-power energy ≤ E_{m,s}≤m/(m-s), the latter from centered-ball maximization of the integral \(\int_{B^m}|x-y|^{-s}dy\le \int_{B^m}|y|^{-s}dy\) by layer cake for each x. Its mean half-width is \(\mathbb E|P_mU|+d^{-1}\mathbb E|P_{m^\perp}U|\le \sqrt{m/d}+d^{-1}\le(\sqrt m+1)/\sqrt d\). All finite positive s fixed give the matching bound. 
Finally \(Q_s(B^d)=E_{d,s}\to 2^{-s/2}\) as d→∞ at fixed s: the beta formula is
\[
 E_{d,s}=\frac d{d-s}\frac{2^{d-s}\Gamma(d/2+1)\Gamma((d-s+1)/2)}
 {\sqrt\pi\,\Gamma(d+1-s/2)}.
\]
Duplication formula in the denominator yields \(2^{-s/2}\) times d/(d−s) and the two gamma ratios \(\Gamma(d/2+1)/\Gamma(d/2+1-s/4)\), \(\Gamma(d/2+1/2-s/2)/\Gamma(d/2+1/2-s/4)\), whose powers \(d^{s/4}\) and \(d^{-s/4}\) cancel. Therefore the proposed constant cannot even be salvaged by a positive dimension-independent factor in this regime. This is a new nontrivial scope strengthening within same proof group, not separate original count.

No prior-free claim about every d,k, no exact fixed-d minimizer, no resolution of Davy's distinct Conj1. Recommend ★3 due simple high-dimensional geometry but exact nonendpoint 2014 refutation plus sharp dimensional rate. AI generated proof and source/prior screens; no symbolic or numerical black box. Independent root review passed: source, energy factor, beta constants, rational gap, dimensional asymptotics and smoothing checked.
