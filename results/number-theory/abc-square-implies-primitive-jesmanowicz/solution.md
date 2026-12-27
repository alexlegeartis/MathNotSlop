# The Primitive Jeśmanowicz Conjecture (1956)

**Alexey Kravatskiy** · 15 December 2026

Part of [Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Assisted by OpenAI Dot

**Abstract.** We prove that $a^x+b^y=c^z$ has only the solution $(x,y,z)=(2,2,2)$ for a primitive positive Pythagorean triple $(a,b,c)$. Beal's theorem leaves the cases in which one of the two leg exponents is at most two. A new choice of test intervals in the absolute spectral height inequality bounds any remaining counterexample by $z\log c<33$. An exact finite check completes the proof.

## 1. The primitive conjecture

The primitive form [1, 2] of Jeśmanowicz's 1956 conjecture asks whether the quadratic identity gives the only positive integer solution for every primitive Pythagorean triple. The historical formulation also allows an arbitrary common multiplier [3]. We address the primitive form only.

Feng, Cao and Wang [4, Theorems 2 and 3] stated both conclusions in a 2024 preprint. Their argument proceeds via Gaussian integers. It does not explain how a solution with an odd leg exponent enters that representation, or why the resulting polynomial expressions cannot take values equal to powers at fixed integer inputs. Our proof instead uses absolute spectral heights [5] and the dihedral cover used in the proof of Beal's theorem [6].

An earlier note [7] obtained a conditional proof using the uniform inequality $C\le(2\operatorname{rad}(ABC))^{63/25}$. We retain its unconditional small-exponent exclusions and do not use that inequality.

**Theorem 1.** Let $a,b,c$ be positive integers with $a^2+b^2=c^2$ and $\gcd(a,b)=1$. If $a^x+b^y=c^z$ for positive integers $x,y,z$, then $(x,y,z)=(2,2,2)$.

## 2. Reduction to small leg exponents

Write a nonstandard solution as $u^h+v^t=c^z$, where $\{u,v\}=\{a,b\}$ and $h=\min(x,y)$, $t=\max(x,y)$. The unconditional exclusions in [7, §§1–6] give $z\ge 7$ and $t\ge 9$: for $z>2$, $u^z+v^z<c^z$ gives $t>z$, and [7, §6] excludes $(z,t)=(7,8)$. The primitive Euclidean parametrization
$$
a=m^2-n^2,\qquad b=2mn,\qquad c=m^2+n^2
$$
has $m>n\ge 1$, $\gcd(m,n)=1$ and opposite parities. It gives $a=m^2-n^2\ge m+n>\sqrt c$ and $b^2\ge 4(c-1)>c$, so $x,y<2z$. It also gives $c\ge5$ and shows that the even leg is divisible by four. Exactly one leg is divisible by three, and $3\nmid c$, by the identity modulo three and coprimality.

The bases $u,v,c$ are pairwise coprime, so Beal's theorem [6, Theorem 1.1] gives $h\le 2$. Set
$$
 A=-u^h,\qquad B=v^t,\qquad C=-c^z,\qquad H=z\log c,\qquad
 \alpha=u^h/c^z.
$$
Then $A=B+C$ is a primitive sum, $0<\alpha<c^{2-z}\le 1/3125$, $|B|=(1-\alpha)c^z$, and $|A|$ is smaller than either $|B|$ or $|C|$.

## 3. The dihedral height comparison

Use the dihedral cover $D$ and the determinant-one real metric of [6], with
$$
 r^2=-B/C,\qquad U^3=\frac{1+r}{1-r},\qquad
 P_U=[1-U:\zeta-\zeta^2U],
$$
where $\zeta$ is a primitive cube root of unity. The six rational flags have short and long heights, respectively,
$$
 S_0=\tfrac12\log 2-\tfrac14\log 3,\qquad
 S_1=\tfrac12\log 2+\tfrac14\log 3.
$$
We use the order profile
$$
 a_*(s)=2\,\mathbf1_{[1,L)}(s)+\mathbf1_{[L,T)}(s),\qquad
 L=\tfrac{11}{4},\quad T=\tfrac{15}{4},\quad
 R=\int a_*(s)\frac{ds}{s^2}=\tfrac{226}{165}.
$$
Thus frequencies below $L$ use two local tests and the remaining frequencies below $T$ use one.

At each place $\nu$ above a rational prime $p$, write $n_{\nu}=[E_{\nu}:\mathbb Q_p]/[E:\mathbb Q]$ in a Galois field $E$ containing the marks. Use valuations normalized by $v_p(p)=1$. Let $g_{\nu}$ be a lower bound for the local gain in [6, §4], after subtracting the flag charge and dividing by $R$. Write $\delta_{\nu}$ for the finite-height correction in [6, §3] and let a bar denote the mean over the fibre. For a target $\gamma_{\nu}$ fixed across the fibre put $\lambda_{\nu}=\gamma_{\nu}-\overline{g_{\nu}+\delta_{\nu}}$.

**Lemma 2.** For the profile above,
$$
 \sum_p\sum_{\nu\mid p}n_{\nu}\gamma_{\nu}\log p
 \le \frac H6+R_D(\alpha)+\frac14\log 3+\Phi+
       \sum_p\sum_{\nu\mid p}n_{\nu}\lambda_{\nu}\log p, \tag{1}
$$
where $R_D(\alpha)=\tfrac12\log Z$, with $Z$ the positive root of
$Z^3-3\alpha^{2/3}Z=4-2\alpha$. In the range $0<\alpha<1/3125$ we have $R_D(\alpha)<.2351$, and $\Phi<-.3742$.

**Proof.** Use [5, Theorems 2.1 and 3.3] once per mark. Its input profile may be any compactly supported nonnegative integer-valued step function, and the mark is constant in frequency. The marks are nonrational by the nonrationality lemma of [6, §3], since $|A|$ is smallest. Therefore Theorem 3.3 permits the finitely supported weights used here, with the unchanged flag charge $S_j$ whenever the weight is positive. Averaging over the fibre and using the mean height formula of [6, §3] gives (1), as in the derivation of the master inequality in [6, §4]. That height formula depends on the cover and metric, not on the order profile. The scalar and archimedean terms must be evaluated for the new profile.

For the archimedean term $R_D$, we have $\alpha^{2/3}<1/200$. At $Z=8/5$ the left side of its defining cubic exceeds $4$. It follows that $R_D<\frac12\log(8/5)<.2351$.

To evaluate $\Phi$, use reciprocal frequency. The two intervals are $[4/15,4/11]$ of order one and $[4/11,1]$ of order two. Let $F(x)=x\log x$, $F(0)=0$, and $\Gamma=\gamma+\log(2\pi)$, where $\gamma$ is Euler's constant. The same-mark archimedean form $C_P$ of [5, (2.3)] gets a contribution
$$
 \frac{b^2}{2}\bigl(F(h)-F(l)-F(h-l)-(h-l)\Gamma\bigr)
$$
from an interval $[l,h]$ of order $b$. Its cross term with the interval $[l',h']$ of order $b'$ to the right is
$$
 -\frac{bb'}2\bigl(F(h'-l)-F(l'-l)-F(h'-h)+F(l'-h)\bigr).
$$
Bounding all reflection signs by $+1$ in [5, (2.4)] gives $D_+$, with the term
$$
 \frac{bb'}4\bigl(F(h+h')-F(h+l')-F(l+h')+F(l+l')\bigr)
$$
for each ordered pair of intervals, including repetitions. These are the integrals evaluated in [6, §4] with our endpoints.

For the scalar contacts only the pairs $(s,ps)$ with $p=2,3$ occur, because $T<4$. At two the two slots have orders $(2,2)$ on $[1,11/8)$ and $(2,1)$ on $[11/8,15/8)$. At three the slot orders are $(2,1)$ on $[1,5/4)$. Thus integrating $p^{-1}a_*(s)a_*(ps)\,ds/s^2$ over the base frequency gives $122/165$ at two and $2/15$ at three. Substituting in (1) gives the fee
$$
 \Phi=\frac{C_P+D_++(122/165)\log 2+(2/15)\log 3}{2R}<-.3742.
$$
The final comparison uses the rational interval method described in the appendix.

## 4. The local losses

Take $\gamma_{\nu}=.153\,v_p(B)+.0602\,v_p(C)$, and let
$$
 K=(1-1/L)/R=105/226,\qquad \eta=2K/3=35/113.
$$
The isolated and paired tests of [6, §4] will be used with the new intervals. For an integral flag chart with contact lower bound $c_0\ge0$ and first-order coefficient lower bound $d_0\le c_0$, the isolated gains at weight $x$ are
$$
 I_1(x)=\min(x/2,c_0-x/2),\qquad I_2(x)=\min(x,d_0,2c_0-x).
$$
For disjoint slots of orders two and one at $s$ and $qs$ ($q=p$ here), the Two Frequencies lemma of [6] replaces $I_2(ws)+I_1(qws)/q$ by
$$
 J_q(x)=\min\!\left\{\frac{x}{2}+\frac{c_0}{q},\
 \frac{x}{2}+d_0+\frac1q,\
 \frac{3x}{2}+\frac2q,\
 d_0-\frac{x}{2}+\frac{c_0+1}{q}\right\},
 \qquad x=ws\le c_0.
$$
Here $w$ denotes the weight in units of $\log p$. The tests are integrated against $ds/s^2$, and the flag charge $S_jw$ is subtracted before division by $R$. The factor $1/q$ for the higher slot is already in $J_q$.

**Lemma 3.** The total local loss satisfies
$$
 \sum_p\sum_{\nu\mid p}n_{\nu}\lambda_{\nu}\log p
 \le \eta\log u-.38\log 2+.184\log 3. \tag{2}
$$

**Proof.** **Primes $p>3$.** If $p$ divides $B$ or $C$ to order $m$, the respective short and long flags on the dihedral cover have $c_0=m/2,\ d_0=m/2-1$ [6, §5]. For $B$, take weight $w=(59/225)m$. At $m=9$ the isolated gain exceeds $1.3779>9(.153)$. For $C$, take weight $w=(121/700)m$. At $m=7$ the gain exceeds $.4215>7(.0602)$. After division by $m$, the isolated gain can only increase with $m$, since $d_0/m$ increases while $c_0/m$ and $w/m$ stay fixed. These gains meet their targets, and $\delta_{\nu}=0$.

If $p\mid u$, put $k=v_p(u)$ and $m=hk$. The factors $1-r,1+r$ have orders $m,0$ in some order. Hence $U$ or $1/U$ has order $m/3$ and lies in a tame field. The first-order coefficient lemma of [6, §4] gives $d_0=-\ell$ in an integral chart with $c_0=0$, where $\ell=(1-m/3)_+$. At zero weight the gain is at least $-K\ell$, and $K\ell\le\eta k$. The height correction vanishes. If all three terms are units, simple-root lifting makes the branches unramified and zero gain is valid. Consequently $\lambda_{\nu}\le\eta v_p(u)$ for $p>3$.

**Prime two.** If $2\mid B$, its order $m=t v_2(v)$ is at least $18$. The contact calculation in [6, §6] gives a short flag with $c_0=m/2+1,\ d_0=m/2-1$, and $\delta_{\nu}=0$. Take $w=m/4+47/50$. Pair $[11/8,11/6]$ with its double and isolate all other slots. These paired slots have orders two and one, and $w(11/6)\le c_0$ for $m\ge18$. The gain at $m=18$ exceeds $3.1377$. It is a concave function of real $m\ge18$: write it as the sum over disjoint paired and unpaired bands, on each of which the integrand is a minimum of affine functions of $m$, and then subtract the affine flag charge. Its limiting slope exceeds $.1619$, so after subtracting $.153m$ it is nondecreasing. The saving exceeds $3.1377-18(.153)>.38$.

If $2\mid A$, put $k=v_2(u)\ge2$, $m=hk$. For $m\ge3$, the local calculation at two in [6, §6] gives a tame chart of ramification index at most three with first-order coefficient of valuation at least $-2/3$, and $\delta_{\nu}=1/3$. Isolated zero-weight gains give $\lambda_{\nu}\le\eta-1/3\le\eta k-.38$. When $m=2$, write $r^2=1+4w_0$ with $w_0$ an odd $2$-adic unit. Substitution $r=1+2s$ gives $s^2+s=w_0$, with simple roots over the unramified quadratic extension. Both $s$ and $1+s$ are units, so $v_2(1\pm r)=1$. The ratio $(1+r)/(1-r)$ and its cube roots are unramified units, and an integral chart has integral first-order coefficient. Thus $\delta_{\nu}=1/3$ and $\lambda_{\nu}\le-1/3\le\eta k-.38$. In both cases at two, $\lambda_{\nu}\le\eta v_2(u)-.38$.

**Prime three.** Suppose $3\mid B$. Here $m=t v_3(v)\ge9$, and the cube-root lemma of [6, §6] gives a short flag with $c_0=m/2-3/2,\ d_0=m/2-5/2$ and $\delta_{\nu}=1/2$. Take $w=m/4-73/100$. Pair $[1,5/4]$ with its triple, keeping the other slots isolated. The paired bound applies since $w(5/4)\le c_0$ for $m\ge9$. At $m=9$ the gain including $\delta_{\nu}$ exceeds $1.3427$, and by the same concavity argument the limiting slope exceeds $.1619$. Hence $\lambda_{\nu}\le9(.153)-1.3427<.04$.

Suppose instead $3\mid A$. Put $k=v_3(u)$, $m=hk$. The first-order bound in the zero-weight test of [6, §6] gives $d_0=-\ell$ with $\ell=\max(1/2,3/2-m/3)$. At zero weight and $c_0=0$, the pair $[1,5/4]$ and its triple improves the isolated estimate by $1/3$ on a band of mass $1/5$. Since $\delta_{\nu}\ge0$, we obtain
$$
 \lambda_{\nu}\le K\ell-\frac1{15R}
 \le \eta k+\frac K2-\frac1{15R}<\eta k+.184.
$$
The middle inequality follows by maximizing the difference from $\eta k$ at $h=k=1$. Since $3\nmid c$, these cases yield $\lambda_{\nu}\le\eta v_3(u)+.184$ at three.

The bounds apply at every place of every mark. Averaging over the fibre and using $\sum_{\nu\mid p}n_{\nu}=1$ proves (2).

## 5. The final bound and proof of Theorem 1

The product formula makes the left side of (1) equal to
$$
 (.153+.0602)H+.153\log(1-\alpha).
$$
Combining (1) and (2) with $\log u\le H/z$, $z\ge7$ and
$-\log(1-\alpha)\le1/3124$ gives
$$
 \left(.153+.0602-\frac16-\frac{35}{791}\right)H
 < .2351-.3742+.434\log 3-.38\log 2+\frac{.153}{3124}
 < .0744 .
$$
The positive coefficient is greater than $.0022855$; the inequality gives $H<33$. Thus $c^z<2^{48}$, and $z\ge7$ implies $c<128$. Also $c\ge5$ implies $z\le23$, a convenient bound for the finite check.

Use the primitive parameters $2\le m\le11$, $1\le n<m$, $\gcd(m,n)=1$, $m\not\equiv n\pmod2$, and $m^2+n^2<128$. There are 20 parameter pairs. For each pair test $1\le z\le23$ and $1\le x,y<2z$. The exact integer replay checks 324,300 equalities and returns the standard solution for each pair and no others. This proves Theorem 1.

## Appendix: Exact verification

Every numerical inequality used above is checked by exact arithmetic. The minima of affine functions are integrated by splitting at their rational intersections. On a subinterval $[l,r]$ with active affine function $As+B$, the integral against $ds/s^2$ is $A\log(r/l)+B(1/l-1/r)$. All quantities except logarithms and $\Gamma$ are represented by rational numbers.

Extract powers of two to reduce logarithm arguments to $1\le t\le2$. For $y=(t-1)/(t+1)$ a lower bound is $2\sum_{j=0}^{11}y^{2j+1}/(2j+1)$ and the remaining error lies in $[0,2y^{25}/(25(1-y^2))]$. For $\Gamma$ use the certified interval $(2.41509272,2.41509275)$ from the numerical fee calculation in [6, §4]. The following are strict enclosures for the local values. The slopes at infinity are computed by dividing the affine inputs by $m$ and taking the limit in the same fixed integrals.

| Test | Order $m$ | Gain | Limiting gain divided by $m$ |
| --- | ---: | ---: | ---: |
| $B$, $p>3$ | 9 | $(1.3779,1.3780)$ | n/a |
| $C$, $p>3$ | 7 | $(.4215,.4217)$ | n/a |
| $B$, $p=2$ | 18 | $(3.1377,3.1378)$ | $(.1619,.1620)$ |
| $B$, $p=3$, including height correction | 9 | $(1.3427,1.3428)$ | $(.1619,.1620)$ |

The rational enclosures and the integer comparisons can be reproduced from these bounds and finite ranges. The cited earlier argument [7] contains the finite checks used in its small-exponent exclusions.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the spectral-height reduction, implemented the exact verifier, and drafted the proof.

## AI Reviewers

A separate OpenAI Dot reviewer (Astra 6.3, Max reasoning) independently checked the spectral-height argument and reran the exact checks.

## References

1. L. Jeśmanowicz, [Kilka uwag o liczbach pitagorejskich](https://geodesic.mathdoc.fr/articles/10.14708/wm.v1i2.2796/), *Wiadomości Matematyczne* **1** (1956), no. 2, 196–202.
2. T. Miyazaki, [On the conjecture of Jeśmanowicz concerning Pythagorean triples](https://doi.org/10.1017/S0004972709000471), *Bull. Austral. Math. Soc.* **80** (2009), 413–422.
3. Y. Fujita and M. Le, [A note on Jeśmanowicz' conjecture concerning nonprimitive Pythagorean triples](https://doi.org/10.1017/S0004972720001148), *Bull. Austral. Math. Soc.* **104** (2021), 29–39.
4. N. Feng, J. Cao and Y. Wang, [Jesmanowicz Conjecture and Gaussian Integer Ring](https://doi.org/10.20944/preprints202404.1559.v1), preprint, 24 April 2024.
5. OpenAI, [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L844-L866), 14 December 2026, Theorems 2.1 and [3.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1580-L1587}).
6. OpenAI, [Beal's conjecture and primes of order three](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex), 14 December 2026, [Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L115-L121) and §§3–6.
7. A. Kravatskiy, [The Square-Exponent $abc$ Bound Implies the Primitive Jeśmanowicz Conjecture](https://github.com/alexlegeartis/MathNotSlop/blob/3f93c342526ec2e370d3e783ae35ce8bcbf1a6af/results/number-theory/abc-square-implies-primitive-jesmanowicz/solution.md), 8 December 2026, §§1–6.
