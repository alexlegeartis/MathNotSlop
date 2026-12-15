# Hall's inequality on the rational-isogeny locus (1971)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems  
Posted by Alexey Kravatskiy · Assisted by OpenAI Dot

Write \(k=x^3-y^2\) for positive integers \(x,y\), with \(k\ne0\), and associate the elliptic curve \(E_{x,y}:Y^2=T^3-3xT+2y\). Let \(\Delta_{\min}(E)\) denote the minimal discriminant. Hall asked in 1971 whether \(|k|\gg\sqrt{x}\) uniformly. Below we restrict to curves with a rational cyclic isogeny; we do not settle Hall's unrestricted conjecture.

**Theorem.**
1. With the effective fixed-form case of Vojta's inequality, Hall's endpoint bound holds with a computable constant on the rational cyclic-isogeny locus.
2. On the rational \(5\)- and \(25\)-isogeny loci the exact maximum of \(\sqrt{x}/|k|\) is \(\sqrt{322001299796379844}/548147655\). This statement is unconditional.
3. For rational \(13\)-isogenies the infimum exponent of \(|j(E)|\ll|\Delta_{\min}(E)|^\alpha\) is \(13/5\), using Vojta for the upper bounds. For rational \(7\)-isogenies the infimum lies in \([89607/26689,7/2]\). At level \(7\), restricting to Hall pairs with \(\gcd(x,y)=1\) gives the unconditional infimum \(7/5\), or equivalently the supremum lower-gap exponent \(5/4\).
An infimum or supremum here does not assert the corresponding inequality at equality.

## Rational cyclic isogenies

Hall's tentative constant \(1/5\) is distinct from his existential conjecture. Elkies's example \(x=5853886516781223,\ k=1641843\) already rules out that number. Danilov constructed an infinite family with gap on the scale \(\sqrt x\), so a larger exponent is impossible on the unrestricted class. The weaker statement with exponent \(1/2-\epsilon\) is the classical consequence of \(abc\); the point of the modular argument is to obtain the endpoint on a specified locus.

Pasten uses the same rational isogeny locus and cusp denominators to obtain a weaker logarithmic Faltings-height bound. For levels 7 and 13 below, additional elliptic-point factors in the modular maps give the extra powers of \(|\Delta_{\min}|\). Bennett and Yazdani use the same elliptic-point factors and additive reduction criterion to address a local Szpiro problem under a special support hypothesis. The fixed-form inequality used here supplies the global estimate on those factors.
**Link to Hall.** If \(x>0,y\in\mathbb Z,k=x^3-y^2\ne0\), put \(E_{x,y}: Y^2=T^3-3xT+2y\) (the sign on \(2y\) is immaterial for \(j\) and \(\Delta\)). The model has \(c_4=144x,\ \Delta=1728k,\ j=1728x^3/k\). Its integral model discriminant is a twelfth power multiple of \(\Delta_{\min}\), in particular \(|\Delta_{\min}|\le1728|k|\). Thus the proposition gives \(x^3\ll |k|^6\) for this locus and, for any displayed exponent \(\alpha<5\), \(x\ll |k|^{(\alpha+1)/3}\). Conversely, if the unrestricted Hall endpoint held, apply it to \(x=c_4(E)\), \(y=c_6(E)\) for a global minimal model, using \(c_4^3-c_6^2=1728\Delta_{\min}\). When \(c_4\le0\), \(j\in[0,1728]\) directly, so \(|j|\ll|\Delta_{\min}|^5\) is equivalent to the unrestricted Hall statement here.

**Modular parameter and valuations.** From any rational cyclic \(N\)-isogeny, take the unique prime-order subgroup of its cyclic kernel for any \(\ell\mid N\). Thus only prime degrees are needed. [Mazur–Goldfeld (1978), table of \(X_0(\ell)(\mathbb Q)\)](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf#page=1) and the explicit remaining rational-point classifications leave only \(\ell=2,3,5,7,13\) with infinitely many possible \(j\); for \(\ell=11,17,19,37,43,67,163\) the finite sets are known. See also [Chiloyan–Lozano-Robledo, classification of \(\mathbb Q\)-isogeny torsion graphs, Theorem 4.6](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/tlm3.12024). Twists do not change \(j\). Fix a genus-zero parameter \(t=u/v\) with \(u\ne0,v>0,\gcd(u,v)=1\) and \(U=|u|,V=v,H=\max(U,V)\). The cusp width \(\ell\) is at infinity. [Maier, J. Ramanujan Math. Soc. 24 (2009), Table 4](https://arxiv.org/pdf/math/0611041#page=12) gives
\[
 j=\frac{P_\ell(u,v)}{u v^\ell},
\]
where \(P_\ell\) is homogeneous of degree \(\ell+1\), \(P_\ell(1,0)=1\), and \(P_\ell(0,1)\ne0\). Hence \(\gcd(P_\ell(u,v),uv^\ell)\le |P_\ell(0,1)|\), since \(v\) is coprime to \(P_\ell\) and \(P_\ell(u,v)\equiv P_\ell(0,1)v^{\ell+1}\pmod{u}\). The reduced denominator of \(j\) divides \(|\Delta_{\min}|\), since \(j=c_4^3/\Delta_{\min}\). Consequently
\[
 |\Delta_{\min}|\gg U V^\ell,\qquad
 |j|\ll H^{\ell+1}/(UV^\ell)\le H^\ell.
\]
This proves the claim at \(\ell\le5\) since \(UV^\ell\ge H\); for any \(\ell\) it proves \(|j|\ll|\Delta_{\min}|\) if \(V\ge U\) (then \(|j|\ll V/U\le V\)). Work now with \(H=U\) and \(\ell=7,13\).

For \(\ell=7\), the sole exceptional uncubed \(j\)-factor is \(Q_3=u^2+13uv+49v^2\). For \(\ell=13\), it is \(Q_3=u^2+5uv+13v^2\), and the sole unsquared \(j-1728\) factor is \(Q_2=u^2+6uv+13v^2\). Both quadratics involved are positive for real \((u,v)\ne(0,0)\), and have size \(\ll H^2\). The other factors are an integral form cubed or squared respectively. Factor
\[
 Q_3=d_1d_2^2 a^3,\qquad Q_2=d b^2\ \ (\ell=13)
\]
with \(d_1,d_2\) squarefree and coprime, \(d\) squarefree. Put \(A=d_1^2d_2\); at \(\ell=7\) set \(d=1\). Excluding \(p=2,3,\ell\), any prime of either \(Q_i\) does not divide \(uv\), and at \(\ell=13\) the two \(Q_i\)'s cannot both vanish modulo \(p\) because \(Q_2-Q_3=uv\). If \(v_p(Q_3)=r\pmod3\), \(r=1,2\), then \(v_p(j)\equiv r\pmod3\) and \(j\) is integral at \(p\). From \(c_4^3=j\Delta_{\min}\), \(v_p(\Delta_{\min})\equiv-r\pmod3\). For \(p\ge5\), valuation 1 is impossible when \(j\) is integral: it forces \(v_p(c_4)>0\), hence \(v_p(c_6)>0\) by the discriminant identity, and hence \(v_p(\Delta_{\min})\ge2\). Thus \(r=1,2\) costs \(\ge2,4\) respectively. If \(v_p(Q_2)\) is odd, \(v_p(j-1728)\) is odd and \(j\) integral; \(c_6^2=(j-1728)\Delta_{\min}\) then forces \(v_p(\Delta_{\min})\) odd and at least 3. The contributions lie on mutually disjoint supports and disjoint from the cusp denominator. Omitting the finitely many forbidden primes from \(d_1,d_2,d\) loses only bounded factors as their exponents are bounded. Therefore
\[
 |\Delta_{\min}|\gg U V^\ell d_1^2d_2^4d^3 \ge U V^\ell A d^{3/2}.
\]
The cases \(j=0,1728\) are bounded already.

**Global input.** Apply the fixed-form truncated estimate \(H^{r-2-\eta}\ll_\eta\operatorname{rad}(F(u,v))\) to the squarefree form \(F=uvQ_3\), \(r=4\), or \(F=uvQ_3Q_2\), \(r=6\), respectively. Squarefreeness follows from the quadratic discriminants and distinct factors just checked. On the fixed model \(\mathbb P^1_{\mathbb Z}\) this is OpenAI [*Vojta's conjecture and strong Bombieri–Lang*, Theorem A, pinned lines 223–284](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), with \(D=(F=0)_{\rm red}\), \(A_{\rm ample}=\mathcal O(1)\), \(K_X+D=\mathcal O(r-2)\), rational points and the standard height. Its proper exceptional set on \(\mathbb P^1\) is finite, and enlarging the constant over its rational points outside \(D\) is effective by factorization. Classical \(abc\) and the known fixed squarefree binary form reduction give the same qualitative assertion (Elkies and Langevin as credited in OpenAI's abc manuscript; its stronger moving-form theorem itself does not assert effectivity). The bounds
\[
 \operatorname{rad}(Q_3)\le Q_3^{1/3} A^{1/3}\ll H^{2/3} A^{1/3},\qquad
 \operatorname{rad}(Q_2)\le Q_2^{1/2}d^{1/2}\ll H d^{1/2}
\]
yield, at \(\ell=7,\ A\gg_\eta H^{4-3\eta}/(U^3V^3)\), and at \(\ell=13,\ A d^{3/2}\gg_\eta H^{7-3\eta}/(U^3V^3)\). Combining gives, for \(H=U\),
\[
 |\Delta_{\min}|\gg_\eta U^{2-3\eta} V^{4}\quad(\ell=7),\qquad
 |\Delta_{\min}|\gg_\eta U^{5-3\eta} V^{10}\quad(\ell=13).
\]
As \(|j|\ll U^\ell\) and \(V\ge1\), choose small \(\eta\) for the stated exponents. In particular, \(\eta=1/10\) already gives both exponents strictly below 5.

## Exact maximum at levels 5 and 25

**Parametrization.** On \(X_0(5)\), for reduced \(t=u/v\) as above, write
\[
 A=u^2+10uv+5v^2,\quad B=u^2+4uv-v^2,\quad C=(u+11v)^2+4v^2.
\]
Then \(j=A^3/(uv^5)\), \(j-1728=C B^2/(uv^5)\); equivalently \(A^3-CB^2=1728uv^5\). The binary quadratic \(B\) is never zero for a nonzero rational parameter, \(C>0\), and \(A\) cannot vanish at a rational parameter. These identities follow from Maier Table 4 / Elkies (36) or direct expansion. When \(j=j(E_{x,y})\), the ratio gives \(y^2/x^3=CB^2/A^3\). With \(s=x/A\), \((y/(sB))^2=sC\), so \(s>0\) and \(A>0\). Writing \(C=d w^2\) (\(d>0\) squarefree, \(w>0\)) then gives \(s=d\lambda^2\) with \(\lambda>0\) rational, and
\[
 x=d\lambda^2 A,\qquad y=\pm d^2\lambda^3 B w,\qquad k=1728d^3\lambda^6 u v^5.
\]
Conversely an integral such pair has \(j\) equal to the noncuspidal rational point \(t\), so rational 5-isogeny: when \(j\ne0,1728\) the rational moduli point forces Galois invariance of the cyclic subgroup on any rational model, because all automorphisms are \(\pm1\); twists preserve the subgroup. The excluded \(y=0\) cases have quality at most 1.

**Denominator.** Write \(\lambda=l/b\) in lowest terms with \(l,b>0\). Integrality entails \(b^2\mid dA\) and \(b^3\mid d^2 B w\). A prime of \(b\) divides \(A\) and \(BC\): if it divides \(d\), it divides \(C\), and if it does not divide \(d\), the second condition forces it into \(B w\). The homogeneous resultants \(\operatorname{Res}(A,B)=-144\), \(\operatorname{Res}(A,C)=720\) show that only 2,3,5 are possible. These follow from \(B-A=-6v(u+v)\), \(C-A=12v(u+10v)\), and the monic dehomogenizations; if \(p\mid v\), then \(A\) is a unit. At \(p=3\), \(u^2+uv+2v^2\) is anisotropic modulo 3. At \(p=5\), \(5\mid A\) makes \(5\mid u\) and \(5\nmid v\), and then \(v_5(A)=1\); the first divisibility bounds \(v_5(b)\le1\) and requires \(5\mid d\) whenever \(5\mid b\). At \(p=2\), both \(u,v\) must be odd. Write \(t=u/v\), \(z=(t+5)/2\) in \(\mathbb Z_2\). After dividing by the relevant power of the unit \(v\), \(A=4(z^2-5)\) has valuation 2 or 4 according as \(z\) is even or odd. Also \(C=4((z+3)^2+1)\) has valuation 3 or 2 respectively, so \(v_2(w)=1\) in either case. Further \(B=(t+2)^2-5\) has valuation 2. Thus \(3v_2(b)\le2v_2(d)+2+1\le5\). We conclude \(b\mid10\).

**Quality filter.** Let \(Q=\sqrt x/|k|\), \(H=\max(|u|,v)\). Since \(\sqrt A\le4H\) and \(H/(|u|v^5)\le 1/v^4\),
\[
 Q=\frac{\sqrt A}{1728d^{5/2}\lambda^5|u|v^5}
  \le \frac{4b^5}{1728 d^{5/2} l^5 v^4}.
\]
For \(b=1,2\) this is at most \(128/1728<1\). For \(b=5\), \(d\ge5\), and it is at most \(C_*/8<1\), where \(C_*=5^{5/2}/54<11/10\). For \(b=10\), \(d\) is a multiple of 5 and this bound is \(4 C_*(5/d)^{5/2}/(l^5v^4)\), which is below 1 if \(d\ge10\), \(l\ge2\) or \(v\ge2\). Every \(Q\ge1\) consequently has \(d=5,\lambda=1/10,v=1\). Now
\[
 x=A/20,\quad y=\pm Bw/40,\quad k=27u/125,\quad
 (u+11)^2-5w^2=-4.
\]
Integrality forces \(u\) odd and divisible by 125 (use \(x=A/20\), \(k=27u/125\)). Conversely these conditions and the Pell equation suffice: \(20\mid A\); the Pell condition gives \(v_2(w)=1\), \(v_2(B)=2\), and \(125\mid C\) gives \(5\mid w\), so \(40\mid Bw\).

**Maximum.** Now \(Q=C_*\sqrt{1+10/u+5/u^2}\). For \(u<0\) it is less than \(C_*\), and for \(u>0\) it strictly decreases with \(u\). The Pell solutions have \(u+11=\pm L_n\) for odd \(n\ge1\), where \(L_0=2,L_1=1,L_{n+2}=L_{n+1}+L_n\). Indeed \((u+11+w\sqrt5)/2\) is an integer of norm \(-1\) in \(\mathbb Q(\sqrt5)\), whose unit group is \(\langle -1,(1+\sqrt5)/2\rangle\). For positive \(u\), the sign is plus. Lucas parity has period 3, hence \(u\) odd iff \(3\mid n\). Modulo 125, the residues at \(n=3,9,15,21,27,33,39,45\) are \(4,76,114,101,79,71,74,11\); this is a finite direct recurrence. The minimum eligible \(u>0\) is \(L_{45}-11=2537720625\), and \(w=F_{45}=1134903170\). It gives the displayed exact pair and \(Q>C_*>1\). Thus no quantity lower than this is asserted for arbitrary pairs outside the 5-isogeny locus.

**A lift to level \(25\).** Every pair on the rational 5-isogeny locus with \(Q\ge1\) in fact lies on the rational 25-isogeny locus. The required \(125\mid u\) makes \(5\mid w\) because \(5w^2=C\), so \(5\mid n\) by the Fibonacci recurrence mod 5 (period 20; its zeros in one period are \(0,5,10,15\)). Write \(n=5m\), \(m\) odd. The identity
\[
 L_{5m}=L_m^5+5 L_m^3+5 L_m
\]
follows by expanding the sum of the fifth powers of \(\varphi^m,(-1/\varphi)^m\), whose product is \(-1\). Use the same sign on \(L_m\) as the sign of \(u+11\) and set \(s=\pm L_m-1\). Then
\[
 u=s(s^4+5s^3+15s^2+25s+25).
\]
By [Maier Table 6, \(25\to5\)](https://arxiv.org/pdf/math/0611041#page=16) exactly this is the rational map \(X_0(25)\to X_0(5)\) remembering the same source curve; the noncuspidal lift is rational. Elkies already [notes the level-25 isogenies for Danilov's family](https://people.math.harvard.edu/~elkies/nature.html#:~:text=rational%2025%2Disogenies). Here the quality filter proves that no other rational 5-isogeny pairs meet \(Q\ge1\). In particular the displayed maximum is also the exact maximum with a rational 25-isogeny.

## Optimal exponent at level 13

We construct curves with rational \(13\)-isogenies for which no exponent below \(13/5\) can hold. The estimate in Section 1 proves every larger exponent. These curves are not required to come from coprime Hall pairs.

Use \(v=1\), and abbreviate Maier’s forms at level 13:
\[
 \begin{split}
  G(u)&=u^2+5u+13,\\
  R(u)&=u^4+7u^3+20u^2+19u+1,\\
  D(u)&=(u+3)^2+4,\qquad
  S(u)=u^6+10u^5+46u^4+108u^3+122u^2+38u-1 .
 \end{split}
\]
Exact polynomial expansion gives \(GR^3-DS^2=1728u\); and \(j=GR^3/u\) is the source-curve \(j\) on \(X_0(13)\). Start \(w=B=1\) and iterate
\[
 (w,B)\mapsto(9w+20B,4w+9B).
\]
This multiplies \(w+B\sqrt5\) by \(9+4\sqrt5\) of norm one; \(w^2-5B^2=-4\), and both positive coordinates tend to infinity. Let \(u=w-3>0\) for positive iterations. Thus \(D=5B^2\). Define
\[
 x=5GR,\quad y=25 GBS,\quad k=1728\cdot125 G^2u .
\]
All are integers, and \(x^3-y^2=125G^2(GR^3-DS^2)=k\). For large \(u\), \(x,y,k>0\). The Frey curve’s \(j=GR^3/u\) equals that of the rational noncuspidal point. Since \(j\ne0,1728\) for large \(u\), any rational model with this \(j\) is a quadratic twist of any chosen such model; \(\operatorname{Aut}(E_{\bar{\mathbb Q}})=\{\pm1\}\) fixes all cyclic subgroups, so the Galois-stable rational 13-isogeny persists. Equivalently the rational moduli point with stabilizer \(\{\pm1\}\) makes its subgroup invariant on every rational form of that \(j\). As \(u\to\infty\), \(x\sim5u^6\), \(k\sim1728\cdot125 u^5\), \(|j|\sim u^{13}\), and \(|\Delta_{\min}|\le1728|k|\ll u^5\). This proves the lower obstruction. In particular \(k/x^{5/6}\to1728\cdot5^{13/6}\) for these displayed integral models; the asymptotic constant is not an optimal Hall constant.

## Primitive Hall pairs at level 7

### Modular identities and relevant heights

In the standard \(\mathbb Q\)-coordinate \(t=u/v\) on \(X_0(7)\), let
\[
 G=u^2+13uv+49v^2,\quad R=u^2+5uv+v^2,\quad
 S=u^4+14u^3v+63u^2v^2+70uv^3-7v^4 .
\]
For a noncuspidal rational point \(u/v\) with \(u,v\ne0\),
\[
 j=\frac{G R^3}{uv^7},\qquad j-1728=\frac{S^2}{uv^7},\qquad
 G R^3-S^2=1728uv^7.
\]
These are [R. Maier, J. Ramanujan Math. Soc. 24 (2009), Table 4, printed p.12](https://arxiv.org/pdf/math/0611041#page=12); the identity may also be checked by polynomial expansion. Use the source-curve \(j\)-map. Away from \(j=0,1728\) the stabilizer of an elliptic curve over \(\overline{\mathbb Q}\) is \(\{\pm1\}\), so a rational point on \(X_0(7)\) yields a Galois-stable cyclic subgroup on every \(\mathbb Q\)-curve with that \(j\) (the rational forms are quadratic twists, which do not change invariant subgroups). Curves with bounded \(j\), including the special values, cause no height issue.

For the displayed integral model \(j(E_{x,y})=1728x^3/k\) and its discriminant is \(1728k\). Coprimality gives \(\gcd(x,k)=1\), so
\[
 |k|/1728 \le \operatorname{den}(j)=|k|/\gcd(1728,k)\le |\Delta_{\min}|\le1728|k|.
\]
For reduced \(u/v\), put \(U=|u|\), \(V=|v|\), \(H=\max(U,V)\). The numerator \(G R^3\) is monic as a polynomial in \(u\) and its value at \(u=0,v=1\) is \(49\). Hence \(\gcd(v,G R^3)=1\) and \(\gcd(u,G R^3)\mid49\), so \(\operatorname{den}(j)\ge UV^7/49\). In particular \(|k|\gg UV^7\). In the range \(U\ge V\), \(|j|\ll U^7/V^7\). In the range \(V\ge U\), \(|j|\ll V/U\le V\), while \(|k|\gg UV^7\ge V^7\), which is more than sufficient.

### Upper bound on the \(j\)-exponent

For a prime \(p\nmid42\) dividing \(G\), neither \(u\) nor \(v\) is divisible by \(p\): the constant coefficient 49 and leading coefficient 1 show this for reduced \(u,v\). Hence \(v_p(j)>0\) and \(v_p(j)\equiv v_p(G)\pmod3\). On a primitive Hall pair, \(v_p(j)>0\) forces \(p\mid x\) and \(p\nmid k\), since \(p\nmid1728\) and \(\gcd(x,k)=1\). Thus \(3\mid v_p(G)\). Write \(G=d_1d_2^2 a_0^3\) with \(d_1,d_2\) squarefree and coprime. Their prime factors lie in \(\{2,3,7\}\), so their sizes are bounded universally and \(\operatorname{rad}G\ll H^{2/3}\).

**Unconditional proof of the requisite approximation bound.** Write \(s=\sqrt{-3}\), \(\lambda=(13+3s)/2\), so \(z=u+\lambda v\) lies in the Eisenstein integer ring \(\mathcal O=\mathbb Z[(1+s)/2]\) and \(N(z)=G\). This ring is norm-Euclidean, hence factorial. If a prime ideal \(\mathfrak p\) over \(p\nmid42\) divided both \(z\) and \(\bar z\), then it would divide their difference \(3sv\); since \(3s\) is a unit modulo \(\mathfrak p\), it would divide \(v\) and then \(u\), contradicting \(\gcd(u,v)=1\). In particular a prime over \(p\nmid42\) dividing \(z\) is split, and exactly one of the two primes over \(p\) divides \(z\). Its exponent in \(z\) is therefore \(v_p(G)\), a multiple of 3. Fix generators for the prime ideals over \(2,3,7\). Factoring \(z\) gives \(z=\delta\gamma^3\) where \(\gamma\in\mathcal O\) and \(\delta\) ranges over a fixed finite set (at each exceptional prime retain the exponent mod 3, and retain one of the six units).

Write \(\gamma=a+b(1+s)/2\) with \(a,b\in\mathbb Z\), \(M=\max(|a|,|b|)\). The absolute value of \(z\) is comparable to \(\max(U,V)\), and \(|\gamma|\) is comparable to \(M\). Thus \(H\asymp M^3\), uniformly over the finite nonzero choices of \(\delta\). The coefficient \(v\) is a fixed nonzero binary cubic \(C_\delta(a,b)\) with rational coefficients: \(v=(z-\bar z)/(3s)\). Its three roots in \(\mathbb{RP}^1\) are distinct, since in the real plane \(\gamma\mapsto a+b(1+s)/2\) they correspond to the three directions \(\arg(\gamma)=-\arg(\delta)/3+k\pi/3 \pmod{\pi}\).

Away from sufficiently small neighborhoods of the roots in real projective space, \(|C_\delta(a,b)|\gg_\delta M^3\). Near any one root, choose the coordinate chart \(a/b\) or \(b/a\) with the denominator comparable to \(M\). The other two homogeneous linear factors have absolute value \(\gg_\delta M\). At a rational root the remaining factor, when nonzero, has absolute value bounded below by a positive constant because \(a,b\) are integers. At an irrational root \(\theta\), [Roth's theorem (1955)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EFB89E2873019B246F004FAA06E05A7F/S0025579300000644a.pdf/rational_approximations_to_algebraic_numbers.pdf#page=1) gives \(|r/s_0-\theta|\gg_{\theta,\rho}|s_0|^{-2-\rho}\) for a reduced rational \(r/s_0\). The reduced denominator is at most the chart denominator, so the homogeneous factor is \(\gg_{\delta,\rho}M^{-1-\rho}\). Thus \(V\gg_\rho M^{1-\rho}\) whenever \(v\ne0\). Finitely many \(\delta\)'s yield a uniform constant; \(V\gg_\eta H^{1/3-\eta}\) for each \(\eta>0\). The Roth proof does not give a computable constant.

**Effective version.** Apply the fixed-form inequality \(H^{2-\eta}\ll_\eta \operatorname{rad}(uvG)\) for each \(\eta>0\). This is the case \(X=\mathbb P^1\), \(D=\{uvG=0\}_{\rm red}\), \(K_X+D=\mathcal O(2)\), \(A=\mathcal O(1)\), rational points, in [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, 11 December 2026, Theorem A (pinned)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284). The fixed binary form has four distinct geometric roots. This supplies effective constants because the computed exceptional locus on \(\mathbb P^1\) is finite (include all its rational points off \(D\) by factoring its equations and enlarging the constant). The qualitative fixed-form inequality also follows from ordinary \(abc\) by the classical Elkies–Langevin Belyi reduction. No field discriminant or changing coefficient enters here.

For \(H=U\) this gives \(U^{2-\eta}\ll U V U^{2/3}\), so \(U^{1/3-\eta}\ll_\eta V\) and hence \(U\ll_\tau V^{3+\tau}\) for each \(\tau>0\). For \(7/5<\alpha<7\) choose \(\tau>0\) sufficiently small that \((3+\tau)(7-\alpha)\le7(1+\alpha)\); then
\[
 \frac{|j|}{|k|^\alpha}\ll
 U^{7-\alpha}V^{-7(1+\alpha)}\ll_\alpha 1.
\]
The larger \(\alpha\)'s follow trivially, as \(|k|\ge1\). From \(x^3=|j||k|/1728\) and comparing \(|k|\) to \(|\Delta_{\min}|\), this gives both upper statements with the stated epsilon loss.

### An unconditional coprime family approaching the endpoint

Let \(s=\sqrt{-3}\), \(\lambda=(13+3s)/2\), \(N(\lambda)=49\). For coprime positive integers \(a,b\) with \(a\equiv1\), \(b\equiv0\pmod{42}\), define
\[
 q=a^2+3b^2,\quad u=-98b(a^2-b^2),\quad
 v=a^3+13a^2b-9ab^2-13b^3 .
\]
Multiplication gives \(u+\lambda v=\lambda(a+bs)^3\), so \(G(u,v)=49 q^3\). Use
\[
 x=q R(u,v),\qquad y=S(u,v)/7,\qquad k=1728\, (u/49)\,v^7 .
\]
These are integers: \(49\mid u\) and \(S\equiv0\pmod7\) when \(7\mid u\). The exact identity \(x^3-y^2=(G R^3-S^2)/49=k\) follows. The rational parameter gives the asserted isogeny for all the sufficiently large parameters used below.

Check primitivity without relying on a generic specialization. At \(p=2,3,7\), the prescribed residues give \(v\equiv q\equiv1\), \(u\equiv0\), hence \(x\not\equiv0\). At every other prime, a common divisor of \(x,y\) divides \(k\), so divides \(u\) or \(v\). It cannot divide both: if \(p\mid u\), the factorization of \(u\) implies \(b=0\) or \(a=\pm b\) in the residue field. The corresponding residues of \(v\) are \(a^3,-8b^3,8b^3\), all nonzero since \(\gcd(a,b)=1\), \(p\ne2,7\). If \(p\mid u\) but not \(v\), then \(S=-7v^4\) modulo \(p\) and \(y\) is a unit; if \(p\mid v\) but not \(u\), then \(S=u^4\) modulo \(p\) and again \(y\) is a unit. Thus \(\gcd(x,y)=1\); indeed \(u,v\) are reduced by the same argument and their checked residues.

The cubic \(P(T)=T^3+13T^2-9T-13\) has a simple real root \(\theta\in(1,2)\) (derivative positive there), and is irreducible over \(\mathbb Q\) by testing \(\pm1,\pm13\). There are infinitely many reduced \(a/b\) in the prescribed primitive residue class with \(|a/b-\theta|\le C/b^2\). Here is the elementary congruence argument. For adjacent ordinary convergents \(p_n/q_n,p_{n-1}/q_{n-1}\), take the \(2\times2\) unimodular matrix with these as columns \((p_i,q_i)\). There is a residue vector \((c,d)\) modulo 42 mapping to \((1,0)\); it is primitive modulo every divisor of 42. For each of the finitely many such residue vectors fix coprime positive integer representatives \(c,d\): choose a positive \(c\) in its residue class and impose \(d\not\equiv0\) at each prime factor of \(c\) not dividing 42 by the Chinese remainder theorem; primes dividing 42 already cannot divide both. Put \((a,b)=c(p_n,q_n)+d(p_{n-1},q_{n-1})\). This preserves gcd one by unimodularity; \(b\asymp q_n\) with constants uniform in \(n\); and
\[
 |a-b\theta|\le c/q_{n+1}+d/q_n\ll 1/b.
\]
The denominators tend to infinity, ensuring infinitely many distinct pairs.

Along this family \(q\asymp b^2\), \(U\asymp b^3\) because \(\theta\ne0,\pm1\), and \(V=|b^3P(a/b)|\ll b\). Irreducibility makes \(v\ne0\); \(u\ne0\) for all sufficiently large terms. Since \(U/V\to\infty\), \(R\asymp U^2\) and \(S\sim u^4>0\), so \(x,y>0\) eventually. Consequently \(x\asymp b^8\), \(0<|k|\ll b^{10}\ll x^{5/4}\). This proves the sharp statement as a supremum (without requiring matching lower asymptotic for this particular family). Further, for each \(0<\alpha<7/5\),
\[
 \frac{|j|}{|\Delta_{\min}|^\alpha}\gg U^{7-\alpha}V^{-7(1+\alpha)}
 \gg b^{14-10\alpha}\to\infty.
\]
For intuition, the endpoint for this family would require \(V\gg b\) uniformly along the admissible approximants; for \(a/b\) near \(\theta\) this is exactly a lower bound \(|a/b-\theta|\gg b^{-2}\) on that residue class. The use of standard \(b^{-2}\) convergents for the matching upper construction does not prove that lower bound.

## An unrestricted level-7 family

The following degree-nine polynomial is not new. It is the negative of Matzat's polynomial at \(-T\), as recorded by David P. Roberts, *An ABC Construction of Number Fields* (2004), §6, Cover 9b, p. 17 of the preprint ([institutional PDF](https://files01.core.ac.uk/download/pdf/235256161.pdf#page=17); [publication record](https://digitalcommons.morris.umn.edu/mathematics/27/)). Roberts attributes the displayed cover to Bernd Heinrich Matzat, [*Konstruktive Galoistheorie*](https://link.springer.com/book/10.1007/BFb0098324), Lecture Notes in Mathematics 1284 (1987), p. 193, and uses the cover to construct number fields. The present argument uses it instead to construct elliptic curves with large \(j\) relative to discriminant.

Put \(s=\sqrt{-3}\), \(A=810648\), \(B=663552=2^{13}3^4\), and
\[
\begin{aligned}
H(T)&=T^9+108T^7-216T^6+4374T^5-13608T^4\\
    &\quad+99468T^3-215784T^2+998001T,\\
P(T)&=T^4+42T^2-72T+333,\\
D(T)&=(T^3-9T+216)^2+3(-6T^2+18T-48)^2 .
\end{aligned}
\]
The identity
\[
H(T)-A-Bs
=(T^2+2sT+15-6s)^3
 \bigl(T^3-6sT^2+(-9+18s)T+216-48s\bigr)
\]
holds by expansion in \(\mathbb Q(s)[T]\). The quadratic has norm \(P\); the cubic has norm \(D\). Multiplying by the conjugate gives
\[
(H(T)-A)^2+3B^2=P(T)^3D(T).
\]

For integers \(T\to+\infty\), use \(u=3(H(T)-A)-13B\), \(v=2B\), so that \(U=|u|\asymp T^9\) while \(v\ne0\) is fixed. Define
\[
G=u^2+13uv+49v^2,\quad R=u^2+5uv+v^2,\quad
S=u^4+14u^3v+63u^2v^2+70uv^3-7v^4.
\]
Because \(G=(u+13v/2)^2+(27/4)v^2\), we have \(G=9P(T)^3D(T)\). Set
\[
d=9D(T),\qquad x=dP(T)R,\qquad y=dS.
\]
These are integral. For sufficiently large \(T\), both \(x,y>0\); indeed \(R\sim u^2\), \(S\sim u^4\). The identity \(GR^3-S^2=1728uv^7\) gives
\[
0<k=x^3-y^2=1728d^2uv^7\asymp T^{21}.
\]
The curve \(E_{x,y}:Y^2=X^3-3xX+2y\) therefore has discriminant \(1728k\) on that integral model. Its \(j=GR^3/(uv^7)\asymp T^{63}\) is the source \(j\)-map at \(t=u/v\) on \(X_0(7)\) by Maier's [Table 4](https://arxiv.org/pdf/math/0611041#page=12). No coprimality of the displayed \(u,v\) is needed because all identities are homogeneous and \(t\) is rational. Away from \(j=0,1728\), the automorphisms are \(\pm1\); quadratic twisting preserves Galois-stable cyclic subgroups and hence this curve admits the rational \(7\)-isogeny.

Finally, \(|\Delta_{\min}|\le 1728|k|\ll T^{21}\). Thus for \(0\le\alpha<3\),
\[
\frac{|j|}{|\Delta_{\min}|^{\alpha}}\gg_\alpha T^{63-21\alpha}\to\infty.
\]
The negative \(\alpha\)'s follow from \(|\Delta_{\min}|\ge1\). To get infinitely many distinct isomorphism classes it suffices that \(j\to+\infty\). The construction also supplies direct nonprimitive Hall pairs on this isogeny locus with \(x\asymp T^{28}\), \(|k|\asymp x^{3/4}\); compare, but do not confuse, the primitive bound in Section 4.


### Hermite composition improves the obstruction

The same norm identity can be composed with a polynomial that fixes the six roots of \(D\) and has contact order three at each. The polynomial \(D\) is squarefree. By the Chinese remainder theorem over the splitting field there is a unique polynomial \(F\) of degree at most 17 with
\[
F(T)\equiv r \pmod{(T-r)^3}
\]
at each root \(r\) of \(D\). The conditions are invariant under Galois conjugation, so \(F\in\mathbb Q[T]\). In particular \(D(F)=D^3 E\) for a rational polynomial \(E\).

For an exact computation, take \(F=T+D A_1+D^2 A_2\) with \(\deg A_1,\deg A_2<6\). In \(\mathbb Q[T]/(D)\) the requirements are
\[
 A_1=-(D')^{-1},\qquad
 A_2=-\bigl(D''A_1+2D'A_1'\bigr)(2(D')^2)^{-1}.
\]
The supplied checker verifies \(\deg F=17\) and \(\deg E=84\) by rational polynomial division, as well as the two vanishing derivatives. The composed norm identity is
\[
 (H(F)-A)^2+3B^2=\bigl(P(F)D\bigr)^3E.
\]
Use \(u=3L(H(F)-A)-13LB\) and \(v=2LB\) for a fixed integer \(L\). The leading degrees are \(153\) for \(u\), \(74\) for \(P(F)D\), and \(84\) for \(E\). Choose a fixed integer \(J_0\) clearing the denominators of \(P(F)D\), put \(a=J_0P(F)D\), and choose \(L\) divisible by \(J_0^3\) and by every coefficient denominator of \(E\) and \(H(F)\). Then \(u,v,a\) and \(d=9L^2E/J_0^3\) are integral at every integer \(T\), and \(G=a^3d\). As before \(x=adR\), \(y=dS\) give \(k=1728d^2uv^7\). Along large positive integer \(T\) we obtain \(j\asymp T^{1071}\) and \(|\Delta_{\min}|\ll T^{321}\). Hence no \(\alpha<357/107\) gives a uniform upper bound at level 7 on all curves.


The checker also verifies that \(E\) is squarefree, by reduction modulo five with its degree preserved. Apply the same Hermite construction to all 84 roots of \(E\): a polynomial \(F_2\in\mathbb Q[T]\) satisfies \(E(F_2)=E^3 E_2\) and has degree \(m\le251\). The degree \(m\) is at least 84 because \(F_2-T\) is a nonzero multiple of \(E\). Replacing \(T\) by \(F_2(T)\) in the composed norm identity supplies the additional cube \(E^3\) and leaves a residual polynomial of degree \(84m-252\). Clear fixed denominators as before. The degrees give
\[
 |j|\asymp T^{1071m},\qquad
 |\Delta_{\min}|\ll T^{321m-504}.
\]
The ratio \(1071m/(321m-504)\) decreases with \(m\). Its value at 251 is \(89607/26689>3.3574\), so no smaller exponent can hold uniformly on the unrestricted rational \(7\)-isogeny locus. This conclusion only needs the degree bound on \(F_2\), not an expanded degree-251 polynomial.

## References and scope

- M. Hall Jr., [*The Diophantine Equation \(x^3-y^2=k\)*](https://www.chilton-computing.org.uk/acl/pdfs/computers_in_number_theory.pdf#page=178), in *Computers in Number Theory* (1971), 173–198; the question is on p. 175.
- L. V. Danilov, [*The Diophantine equation \(x^3-y^2=k\) and Hall's conjecture*](https://doi.org/10.1007/BF01140190), Math. Notes 32 (1982), 617–618. N. D. Elkies, [*Rational points near curves and small nonzero \(\lvert x^3-y^2\rvert\) via lattice reduction*](https://arxiv.org/abs/math/0005139), ANTS IV (2000), §4.1. The pair attaining our level-5 maximum is in [Elkies's table](https://people.math.harvard.edu/~elkies/hall.html), and Elkies already notes the [level-25 isogenies](https://people.math.harvard.edu/~elkies/nature.html) for the Danilov family.
- H. Pasten, [2014 thesis](https://qspace.library.queensu.ca/bitstreams/db563ae1-dac0-45e4-8945-d9715cccbb15/download#page=111), §5.5, Proposition 96 and Theorem 98: the same locus and cusp estimates, with a weaker Faltings-height slope.
- M. A. Bennett and S. Yazdani, [*A Local Version of Szpiro's Conjecture*](https://personal.math.ubc.ca/~bennett/BeYa.pdf#page=9), Canad. J. Math. 64 (2012), §3 and Lemmas 3.3–3.4. J. Molnar and J. Voight, [*Counting elliptic curves over the rationals with a 7-isogeny*](https://arxiv.org/abs/2212.11354), §2.3, use the same Eisenstein quadratic in twist-minimality counts.
- R. S. Maier, [*On rationally parametrized modular equations*](https://arxiv.org/abs/math/0611041), J. Ramanujan Math. Soc. 24 (2009), Tables 4 and 6. For cusp formulas, use the source \(j\)-map and the coordinate with the wide cusp at infinity.
- B. H. Matzat, [*Konstruktive Galoistheorie*](https://link.springer.com/book/10.1007/BFb0098324), LNM 1284 (1987), p. 193; also D. P. Roberts, [*An ABC Construction of Number Fields*](https://files01.core.ac.uk/download/pdf/235256161.pdf#page=17), §6, Cover 9b. The degree-nine polynomial used at level 7 is Matzat's, not a new polynomial.
- OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L284), 11 December 2026, pinned Theorem A. Only its fixed rational binary-form case is used.

The level-5 maximum is not a maximum over all rational isogenies. For instance, the known pair \((x,y,k)=(8158,736844,-24)\) has \(j=-39091613782464\), the level-13 value \(j_{13}(-13)\), and \(\sqrt{x}/|k|>3.76\). The coprimality restriction in the sharp level-7 result cannot be omitted.


## AI disclosure

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the proofs and manuscript. **AI review:** An independent OpenAI Dot review checked the level-7 and level-13 valuation estimates, the exact level-5 maximum, and the polynomial and Pell identities.
