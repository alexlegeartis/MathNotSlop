# The Gaussian dilation Busemann–Petty problem in dimensions five and six (2006/2008)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 23 December 2026; revised 31 December 2026

## Abstract

We prove that the Gaussian dilation Busemann–Petty comparison fails in dimensions five and six, answering the question of Milman and Zvavitch (2006/2008). In fact a single comparison of radial perturbations, using three signed latitudes, gives counterexamples for every positive continuous nonincreasing radial density in every dimension at least five. The central-section order is exact under every common dilation and survives radial truncation. Thus the Gaussian comparison holds exactly in dimensions two through four among positive dimensions.

## The question

The Gaussian dilation problem, posed by V. Milman, appears as Question 1 in the [2006 preprint of Zvavitch, p. 2](https://www.math.kent.edu/~zvavitch/zvavitch_sections_shifts_dilates.pdf#page=2) and as the Dilation Problem in his [2008 published paper, author PDF p. 2](https://www.math.kent.edu/~zvavitch/zvavitch_sections_translations_dilates.pdf#page=2). If $P,Q\subset\mathbb R^n$ are origin-symmetric convex bodies and the Gaussian measures of $rP\cap u^\perp$ are no larger than those of $rQ\cap u^\perp$ for every $r>0$ and every unit normal $u$, does it follow that the Gaussian measure of $P$ is no larger than that of $Q$? The answer was known to be negative in dimensions $n\ge7$, while the ordinary Gaussian Busemann–Petty theorem already gives an affirmative answer for $2\le n\le4$. Both the preprint and the journal article explicitly leave dimensions five and six open. [Lafi and Zvavitch (2024 preprint, 2025 journal, Question 3)](https://arxiv.org/html/2403.15682v2#S1) similarly leave the rotation-invariant log-concave case in dimensions five and six open, despite their solution for nonradial densities in $n\ge5$ and radial densities in $n\ge7$. The strictly decreasing radial-density case was explicitly reposed at the [2024 Oberwolfach meeting, p. 3335](https://publications.mfo.de/bitstream/handle/mfo/4274/OWR_2024_58.pdf?isAllowed=y&sequence=1#page=35) and in [Lafi's 2026 thesis (Problem 2, p. 96)](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=kent1783528487096836&disposition=inline#page=103).

**Theorem.** Let $n\ge5$, and let $\varphi:[0,\infty)\to(0,\infty)$ be continuous and nonincreasing. Write $\mu_E$ for the measure with density $x\mapsto\varphi(\|x\|_2)$ with respect to Euclidean Lebesgue measure in a subspace $E$. There are smooth origin-symmetric convex bodies $P,Q$ in $\mathbb R^n$ with positive principal curvatures such that
$$
\begin{gathered}
\mu_{u^\perp}(rP\cap u^\perp)\le\mu_{u^\perp}(rQ\cap u^\perp)\qquad(r>0,\ u\in S^{n-1}),\\
\mu_{\mathbb R^n}(P)>\mu_{\mathbb R^n}(Q).
\end{gathered}
$$
Moreover the ordinary central-section volume comparison for $rP,rQ$ survives intersection with any centered ball. Consequently the Gaussian dilation comparison holds among positive dimensions exactly for $2\le n\le4$. No integrability at infinity is assumed.

## Three-latitude kernel

*Proof.*

Put $N=n-4$, so $N\ge1$. For $s\le1$ set
$$
 k(s,x)=(\sqrt{(s-x)_+})^N,\qquad
 x_1=\tfrac14,\quad x_2=\tfrac12,\quad x_3=\tfrac34,\quad z_i=\sqrt{x_i}.
$$
Define
$$
 A_*=(\sqrt{2/3})^N,\qquad B_*=(\sqrt{1/3})^N,\qquad
 C=\frac{A_*}{16NB_*},\qquad A=A_*-CB_*.
$$
Both $A,C$ are positive. We claim the signed three-mass kernel
$$
 G(s)=A k(s,x_1)-k(s,x_2)+Ck(s,x_3)
$$
is nonnegative for every $s\le1$ and vanishes at $1$.

For $s\le x_2$ the latter two terms vanish. Otherwise put
$$
 t=\frac{s-1/2}{s-1/4}\in[0,2/3],\qquad
 r=\sqrt{3t/2},\qquad q=\sqrt{3(2t-1)_+}.
$$
Then $r,q\in[0,1]$, and factoring $k(s,x_1)$ out of $G(s)$ gives the bracket
$$
 A_*(1-r^N)-CB_*(1-q^N).
$$
Indeed $s-3/4=(s-1/4)(2t-1)$ and $s-1/2=(s-1/4)t$. Since $q^2\ge 3(2t-1)$, we have
$$
 1-q\le 1-q^2\le4(1-r^2)\le8(1-r).
$$
For $x\in[0,1]$, the geometric sum gives $1-x\le1-x^N\le N(1-x)$. Therefore
$$
 1-q^N\le8N(1-r^N),\qquad
 A_*(1-r^N)-CB_*(1-q^N)\ge\tfrac12A_*(1-r^N)\ge0 .
$$
At $s=1$ we have $r=q=1$, proving the claim. 

Fix a unit axis $a$. The cylinder
$$
 L_0=\{x:|\langle a,x\rangle|\le1,\ 
           \|x-\langle a,x\rangle a\|_2\le1\}
$$
has radial function depending on latitude $z=|\langle a,v\rangle|$:
$$
 \rho_0(z)=\frac{1}{\max(\sqrt{1-z^2},z)},\qquad 0\le z\le1.
$$
The reciprocal-of-maximum form includes the endpoints. Define
$$
 H(z)=\rho_0(z)(\sqrt{(1-z^2)_+})^{N+1}.
$$
On the cylindrical side at $z_1,z_2$, $H(z_i)=k(1,x_i)$: the factor of $\sqrt{1-z_i^2}$ in the spherical density cancels the reciprocal in the radius. At $z_3$ the cap gives $H(z_3)<k(1,x_3)$. Thus
$$
 A H(z_1)-H(z_2)+C H(z_3)<G(1)=0. \tag{1}
$$
Also $\rho_0(z_1)=\rho_0(z_3)=\sqrt{4/3}$, whereas $\rho_0(z_2)=\sqrt2$. Choose the intermediate threshold $b=\sqrt{3/2}$.

## One-sided smooth bumps

The atoms are normalized with respect to ordinary Lebesgue measure $dz$, not the latitude density on the sphere. The latter is included explicitly in the kernel and $H$.

Replace the positive atoms at $z_1,z_3$ by nonnegative $C^\infty$ unit-integral bumps $\beta_1,\beta_3$, supported in arbitrarily short intervals immediately to the left of their respective latitudes, remaining in $(0,1)$. Replace the negative atom by a nonnegative unit-integral bump $\beta_2$ immediately to the right of $z_2$, also in $(0,1)$. Such bumps exist by the ordinary smooth compactly supported bump construction divided by its strictly positive Lebesgue integral. Set
$$
 w_0(z)=A\beta_1(z)-\beta_2(z)+C\beta_3(z).
$$
The support restriction matters: for each fixed $s$, the entire kernel $z\mapsto k(s,z^2)$ is nonincreasing on $z\ge0$. Therefore moving a positive mass left can only increase its contribution, while moving the negative mass right can only increase its signed contribution. The masses are unchanged by the normalization. Consequently, simultaneously for every $s\le1$,
$$
 \int_{\mathbb R}w_0(z) k(s,z^2)\,dz\ \ge G(s)\ge0. \tag{2}
$$


The intervals may further be chosen so short that
$$
 \int w_0(z)H(z)\,dz<0,\qquad
 \rho_0(z)<b-d\ \ (w_0(z)>0),\qquad
 \rho_0(z)>b+d\ \ (w_0(z)<0)                        \tag{3}
$$
for some $d>0$. To see the first assertion quantitatively, write the left side in (1) as $-g<0$, require $|H(z)-H(z_i)|<g/[2(A+1+C)]$ on each bump support, and use unit mass. The integral is at most $-g/2$. The sign conditions follow by continuity, taking $d$ at most half the two strictly positive differences $b-\sqrt{4/3}$ and $\sqrt2-b$. A positive signed value requires at least one positive bump to be nonzero, and a negative signed value requires the negative bump to be nonzero. Thus these strict margins hold even without relying on disjointness of the intervals.

Define $w(v)=w_0(|\langle a,v\rangle|)$ for $v\in S^{n-1}$. This is the restriction of the globally smooth even function $x\mapsto w_0(\langle a,x\rangle)+w_0(-\langle a,x\rangle)$, since $w_0$ vanishes outside a compact subinterval of $(0,1)$.

We use ordinary spherical coordinates and polar integration (Zvavitch, 2005, arXiv v1, pp. 5–9). On the ambient sphere the absolute latitude has density a positive constant times $(\sqrt{1-z^2})^{N+1}$ on $0\le z\le1$. For a unit normal $u$ put $s=1-|\langle a,u\rangle|^2$. On the unit sphere of $u^\perp$, the latitude is $\sqrt{s}$ times the absolute first coordinate of the unit sphere of this $(n-1)$-dimensional Euclidean space, by projecting $a$ to $u^\perp$. For $s>0$ its density is consequently a positive constant times $s^{-(N+1)/2} k(s,z^2)$ on $0\le z\le\sqrt{s}$. These coordinate density formulas follow by parametrizing the unit sphere in dimension $D$ by $(z,\sqrt{1-z^2}\,\omega)$ with $\omega\in S^{D-2}$: the $D-2$ tangential factors are $\sqrt{1-z^2}$ and the longitudinal factor is $1/\sqrt{1-z^2}$. The factor two passes from signed to absolute coordinates. The change $z=\sqrt{s}\,y$ then yields the displayed factor. It equals the usual axial Funk-transform kernel, with exponent $N/2$. At $s=0$ the entire equator has latitude zero, and $w_0(0)=0$.

It follows from (2)–(3) that
$$
 Rw(u):=\int_{S^{n-1}\cap u^\perp}w\,d\sigma_u\ge0
 \quad\text{for all }u,\qquad
 \int_{S^{n-1}}\rho_0 w\,d\sigma<0.                 \tag{4}
$$
Here $\sigma_u$ is ordinary surface measure in $u^\perp$; the positive normalization constants in the coordinate formulas cannot change either sign.

## Smooth convex geometry and a strict volume reversal

We recall two standard geometric inputs, not new parts of the construction. First, every origin-symmetric convex body with origin interior admits smooth positive-curvature symmetric approximants in the uniform radial metric. For example, Schneider (1993), Theorem 3.3.1, pp. 158–160: regularize its support function by the homogeneous convolution there, preserving symmetries and attaining arbitrary Hausdorff accuracy, and add an arbitrarily small ball as on p.160 to obtain class $C^\infty_+$. Uniform radial accuracy follows because the body's support function is bounded below by the radius of an interior centered ball; an additive support error $\eta$ gives multiplicative upper and lower bounds on the body using $1\pm\eta/c$, where $c>0$ is that inradius. In particular approximate the actual cylinder $L_0$. The proof does not need the approximant to be axial, although the symmetry-preserving construction can retain the axial symmetry.

Second, for any smooth positively curved origin-symmetric body $L$ and any smooth even function $w$ on the sphere, the power perturbation
$$
 \rho_K^{n-1}=\rho_L^{n-1}+\varepsilon w
$$
gives a smooth positively curved origin-symmetric convex body $K$ for all sufficiently small $\varepsilon>0$, with $\rho_K\to\rho_L$ uniformly. This is the elementary Lebesgue-density specialization of Zvavitch (2005), arXiv:math/0406406v1, Proposition 2 and its proof, pp. 9–10: use $f_{n-1}=1$ and $g=-w/(n-1)$. Positivity of the right-hand side is uniform for small $\varepsilon$ by compactness, and its positive root is smooth and converges in $C^2$ to $\rho_L$. Openness of positive curvature in this topology proves the assertion. This prior geometry fact is independent of the particular three masses or any section inequality. Equivalently, on a neighborhood of the boundary, a smooth regular defining function with interior on its nonpositive side has positive Hessian on the tangent space; this is the standard positive principal-curvature criterion used for the bodies. A positive common dilation preserves that criterion.

Choose the smooth approximation $L$ close enough to $L_0$ that the strict gap
$$
 g_L:=\int \rho_Lw\,d\sigma<0
$$
and the strict radius margin from (3) persist. More explicitly, set $M=\int|w|\,d\sigma<\infty$ and choose $0<\eta\le d/2$ so that $\int\rho_0w+\eta M<0$. Since $\|\rho_L-\rho_0\|_\infty<\eta$, integration gives the strict gap and at least $d/2$ radius separation for the positive/negative support. Then choose a number $0<\delta\le d/4$ with $g_L+\delta M<0$. Use the general smooth perturbation with $\varepsilon>0$ sufficiently small that
$$
 |\rho_K-\rho_L|<\delta
$$
uniformly. Both radii are below $b$ wherever $w>0$, and both above $b$ wherever $w<0$.

We can prove ordinary volume reversal without differentiating under a sphere integral. Write $m=n-1$, $\ell=\rho_L(v)$ and $k=\rho_K(v)$. On the interval between these radii, $t$ differs from $\ell$ by at most $\delta$. If the interval is positively oriented, bound the factor $t$ above by $\ell+\delta$. If negatively oriented, bound it below by $\ell-\delta$ and reverse the integration limits. In both cases,
$$
 \int_{\ell}^{k}t^{m}\,dt
 \le \frac{\ell(k^{m}-\ell^{m})+\delta|k^{m}-\ell^{m}|}{m}.
$$
The power difference is exactly $\varepsilon w(v)$. Polar integration followed by (4) and the choice of $\delta$ therefore gives
$$
 |K|-|L|\le\frac{\varepsilon}{m}(g_L+\delta M)<0.     \tag{5}
$$


## Every dilation and radial truncation

For $r>0$, put $m=n-1$ as above. Monotonicity of $\varphi$ and the strict sign separation give the following exact, not first-order, comparison:
$$
 \int_{r\rho_L(v)}^{r\rho_K(v)}
          \varphi(t)t^{m-1}\,dt
 \ge \varphi(rb)\frac{(r\rho_K(v))^m-(r\rho_L(v))^m}{m}
 =\varphi(rb)\frac{r^m\varepsilon}{m}w(v).
$$
Indeed, when $w>0$ the positive interval lies below $rb$, so its density is at least $\varphi(rb)$. When $w<0$ the interval is negatively oriented and above $rb$, so its density is at most $\varphi(rb)$; reversal makes the inequality point in the same direction. If $w=0$, equality of positive powers gives equality of radii. Integration on each equator, using $Rw\ge0$, proves
$$
 \mu_{u^\perp}(rL\cap u^\perp)
 \le\mu_{u^\perp}(rK\cap u^\perp)
 \quad\text{for every }r>0,\ u\in S^{n-1}.            \tag{6}
$$

For ordinary section volume after truncation by a closed ball of radius $R\ge0$, intersecting with the ball simply replaces each radius by its minimum with $R$. If $R\ge rb$, positive increments are unchanged, while any truncated negative increment is at least its original signed increment; the integrated difference is bounded below by $r^m\varepsilon Rw(u)/m$. If $R<rb$, the negative increments disappear altogether and the remaining increments are nonnegative. This proves the claimed truncation comparison, including the zero cutoff. 

## Final small common scale and exact scope

By (5), $V_K=|K|<|L|=V_L$. Since $\varphi(0)>0$, choose $\eta'>0$ sufficiently small that
$$
 (\varphi(0)+\eta')V_K<(\varphi(0)-\eta')V_L.
$$
There is a common bound $B>0$ on the two positive continuous radii. By continuity at zero choose $t>0$ so small that $|\varphi(x)-\varphi(0)|\le\eta'$ on $[0,tB]$. Direct radial integration gives
$$
 (\varphi(0)-\eta')t^n|C|\ \le\ \mu_{\mathbb R^n}(tC)\
 \le\ (\varphi(0)+\eta')t^n|C|\qquad(C=K,L).
$$
Consequently $\mu_{\mathbb R^n}(tK)<\mu_{\mathbb R^n}(tL)$, with no hypothesis on the total measure of all space. The small-scale comparison was already used in Zvavitch 2008 (p. 5). Put $P=tL$, $Q=tK$. The whole family of section inequalities (6) and their ordinary truncations survives replacement of $r$ by $rt$.

In particular $\varphi(x)=\exp(-x^2/2)$ is positive and nonincreasing on the half-line, with convex Euclidean potential $\|x\|_2^2/2$; its normalized ambient density is rotation invariant and log-concave. The usual dimension-normalized Gaussian measures differ from the unnormalized integrals by positive constants, separately in dimension $n$ and in its $(n-1)$-dimensional subspace. Thus the counterexample answers the Milman–Zvavitch Dilation Problem negatively in dimensions 5 and 6, indeed all $n\ge5$. It also answers Lafi and Zvavitch's Question 3 (2024 preprint, 2025 journal) in the rotation-invariant log-concave setting; there the same ambient density is used in each central section, which likewise changes only a positive factor. In particular it answers the explicit later questions in dimensions five and six with strictly decreasing density. The affirmative cases $2\le n\le4$ follow by taking $r=1$ and applying Zvavitch's 2004 ordinary Gaussian Busemann–Petty theorem. In dimension one all central sections are the zero-dimensional space $\{0\}$, so centered intervals of different lengths give a counterexample. Thus among positive dimensions the Gaussian dilation comparison holds exactly for $2\le n\le4$.
 □

## Related work

Cylinder perturbations in the ordinary volume problem go back to Giannopoulos (1990). Zvavitch (2008, Theorem 1) and Lafi and Zvavitch (2025, Theorem 4.2) used the earlier section comparison against a ball for $n\ge7$. In a distinct problem, Zvavitch (2026, Theorem 1.1 and §3) used a two-point cylinder variation and smoothing for simultaneous unweighted section and projection comparisons. Here the three signed latitudes place increases at smaller radii than decreases, so the exact comparison survives every common dilation and nonincreasing radial weight. We do not address the special case in which one of the comparison bodies is a ball, or the problem of translated sections. The second open problem in the Oberwolfach report also has a negative answer as a universal statement over intersection bodies $M$: a Euclidean ball is an intersection body, and choosing it as $M$ with a quadratic potential gives the Gaussian example above. This does not establish failure for every fixed $M$.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8605171482942c94f9a3f20bb0693945a9dc86cb/results/geometry/milman-zvavitch-gaussian-dilation-busemann-petty/lean) verifies the explicit three-latitude kernel, ordinary normalized smooth bumps and sign-separated radii, actual symmetric convex body and hyperplane representations, the finite-difference volume reversal, all weighted dilation and ordinary truncation comparisons, and the final small common-scale argument. It also checks the normalization and log-concavity of the Gaussian specialization, the reduction of the low-dimensional cases to the ordinary Gaussian theorem, and the dimension-one failure. It uses three established mathematical inputs: ordinary polar integration and angular coordinate-density formulas on the Euclidean spheres and their central equators (given in the proof), smooth positive-curvature approximation, radial power perturbation and positive-dilation preservation (Schneider 1993; Zvavitch 2005; the elementary curvature scaling rule), and the ordinary Gaussian Busemann–Petty theorem in dimensions two through four (Zvavitch 2004). They enter as explicit theorem arguments, not additional conjectural premises.

Mathlib already formalizes polar decomposition via [the measure-preserving unit-sphere product homeomorphism](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L138-L144). The present development retains the explicit polar and angular formula interface rather than deriving the entire interface from that earlier formalization. The earlier theorem is a classical input, not a solution of the dilation problem.

## AI Usage

OpenAI Dot developed the three-latitude construction, the exact nonlinear comparison for every dilation and the common small-scale reversal. In the revised proof it uses explicit coefficients, one-sided smoothing and a finite-difference volume estimate.

## AI Reviewers

A separate AI research reviewer checked the original kernel and smoothing argument, the weighted comparison, and the original question. A subsequent independent AI reviewer checked the replacement estimates, the exact classical inputs and geometric scope, and replayed all fifteen Lean modules. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/geometry/milman-zvavitch-gaussian-dilation-busemann-petty/note.pdf) used endpoint derivatives, two-sided smoothing and a derivative for the volume comparison. The present proof uses explicit inequalities, one-sided bumps and a finite-difference estimate instead, retaining the same construction. The original wording "dimensions at most four" is clarified to mean the conventional range $2\le n\le4$; the dimension-one comparison fails trivially. The original open dimensions five and six and all $n\ge5$ conclusions are unchanged.

## References

- Apostolos A. Giannopoulos. A note on a problem of H. Busemann and C. M. Petty concerning sections of symmetric convex bodies. *Mathematika*, 37(2):239–244, 1990. [DOI](https://doi.org/10.1112/S002557930001295X).
- Malak Yasir Lafi. *Large Deviation Principles in Convex Geometry*. PhD thesis, Kent State University, 2026. [Thesis](https://rave.ohiolink.edu/etdc/view?acc_num=kent1783528487096836).
- Malak Lafi and Artem Zvavitch. Measure comparison problems for dilations of convex bodies. *Canadian Mathematical Bulletin*, 68(1):270–285, 2025. [DOI](https://doi.org/10.4153/S0008439524000729) · [arXiv:2403.15682v2](https://arxiv.org/abs/2403.15682v2).
- Rolf Schneider. *Convex Bodies: The Brunn–Minkowski Theory*. Encyclopedia of Mathematics and its Applications, 44. Cambridge University Press, 1993. [DOI](https://doi.org/10.1017/CBO9780511526282).
- Artem Zvavitch. Gaussian measure of sections of convex bodies. *Advances in Mathematics*, 188(1):124–136, 2004. [DOI](https://doi.org/10.1016/j.aim.2003.10.002).
- Artem Zvavitch. The Busemann–Petty problem for arbitrary measures. *Mathematische Annalen*, 331(4):867–887, 2005. [DOI](https://doi.org/10.1007/s00208-004-0611-5) · [arXiv:math/0406406v1](https://arxiv.org/abs/math/0406406v1).
- Artem Zvavitch. Gaussian measure of sections of dilates and translations of convex bodies. *Advances in Applied Mathematics*, 41(2):247–254, 2008. [DOI](https://doi.org/10.1016/j.aam.2007.03.003).
- Artem Zvavitch and Malak Lafi. Measure comparison problems for dilations of convex bodies. In Shiri Artstein-Avidan, Daniel Hug, and Elisabeth Werner (eds.), *Convex Geometry and its Applications*, Oberwolfach Reports, 21(4):3333–3335, 2024. [DOI](https://doi.org/10.4171/OWR/2024/58).
- Artem Zvavitch. Simultaneous Busemann–Petty and Shephard volume comparisons. [arXiv:2608.29505v1](https://arxiv.org/abs/2608.29505v1), 2026.
