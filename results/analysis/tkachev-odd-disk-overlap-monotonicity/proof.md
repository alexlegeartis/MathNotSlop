# Monotonicity of the critical disk overlap for odd regular polygons (2006)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2452

Alexey Kravatskiy

Research led by OpenAI Dot

First published 30 December 2026; revised 2 January 2027

## Abstract

The critical overlap ratios of Tkachev's positive-definite regular disk collections increase strictly along the odd orders $3,5,7,\ldots$. We rescale the equation for the least Jacobi zero, derive a weighted moment inequality from two virial identities, and compare successive zeros by a Wronskian. A finite polynomial certificate handles the initial orders. The even-order assertion, starting at order four, already follows from Castillo and Rafaeli's angular comparison; we include the implication for completeness.

Tkachev [7] ([p. 1910](https://users.mai.liu.se/vlatk48/papers/3004.pdf#page=4)) observed numerically that the odd and even subsequences of the critical overlap ratios increase, starting respectively at $3$ and $4$ (also [arXiv v1, p. 3](https://arxiv.org/pdf/0709.4460v1#page=3), posted in September 2007 after the 2006 journal publication). Let the centres $a_i=\exp(2\pi\mathrm{i}\,i/n)$, indexed by $i=0,\ldots,n-1$, be the vertices of a regular $n$-gon in the unit circle. The Hermitian matrix of the collection of congruent radius-$r$ disks is

$$
Q_{ij}(r)=-\prod_{l=0}^{n-1}\big((a_i-a_l)\overline{(a_j-a_l)}-r^2\big).
$$

The collection is positive when this matrix is positive definite, in the convention

$$
\sum_{i,j}Q_{ij}\xi_i\overline{\xi_j}>0\qquad(\xi\ne0).
$$

Let $\rho_n$ be the supremum of $R>0$ such that all $0<r<R$ give positive collections, and put $\beta_n=\rho_n/\sin(\pi/n)$. These are the definitions of [7, (1.1), (2.1)–(2.2)].

## Theorem 1

For every integer $m\ge2$, the critical overlap ratios satisfy $\beta_{2m-1}<\beta_{2m+1}$.

The even assertion $\beta_{2m}<\beta_{2m+2}$ for $m\ge2$ already follows from Castillo and Rafaeli [1]; we give its transfer below, not as a new result. Tkachev's limit $j_{1,1}/\pi$ and bound $\beta_n>1$ are likewise known.

## Proof

### Jacobi reduction.

Tkachev's Theorem 2.1, equation (4.20), and the proof on printed p. 1926 of [7] identify $2\rho_n^2-1$ as the smallest zero other than $-1$ of $P_m^{(b,-1)}$, for $n=2m+b\ge4$, $b\in\{0,1\}$. In particular $\rho_n>0$; his value for $n=3$ is $1$. Corollary 7.2 also gives $\beta_n>1$ for $n\ge2$. These are established inputs. Use his reflection (6.1) and alternation (7.5) on pp. 1926 and 1929, respectively:

$$
\begin{split}
 P_m^{(b,-1)}(z)&=(-1)^m P_m^{(-1,b)}(-z),\\
 mP_m^{(-1,b)}(x)&=\frac{(m+b)(x-1)}2 P_{m-1}^{(1,b)}(x).
\end{split}
$$

On setting $y=(1+z)/2$, the original polynomial is therefore a nonzero constant times $yP_{m-1}^{(1,b)}(1-2y)$. Here $m\ge2$. We use the correctly indexed central polynomial from (4.20), not the inconsistent intermediate odd indexing later in section 6 of the source.

With $k=m-1$ define the normalized shifted Jacobi polynomial

$$
\begin{gathered}
 F_{k,b}(y)=\sum_{r=0}^k c_r y^r,\qquad c_0=1,\\
 c_{r+1}=-c_r\frac{(k-r)(k+b+2+r)}{(r+1)(r+2)}\quad(0\le r<k).
\end{gathered}
$$

By the explicit finite representation [4] ([formula 18.5.7](https://dlmf.nist.gov/18.5.E7)), this equals $P_k^{(1,b)}(1-2y)/(k+1)$. For the coefficient verification, put $(q)_r=\prod_{j=0}^{r-1}(q+j)$ and write the coefficient of $y^r$ in the Jacobi polynomial as $A_r/[r!(k-r)!]$, where

$$
A_r=(k+b+2)_r(r+2)_{k-r}(-1)^r.
$$

Then $A_0=(2)_k=(k+1)k!$, and for $r<k$,

$$
(r+2)A_{r+1}=-(k+b+2+r)A_r.
$$

The coefficient recurrence and the factorial identities give exactly the same relation for $(k+1)c_r r!(k-r)!$, with the same initial value. Hence these quantities agree term by term, proving the normalization. Jacobi zeros are in the open interval $(-1,1)$ for parameters $(1,b)$ (both greater than $-1$) [4] ([section 18.2(vi)](https://dlmf.nist.gov/18.2.vi) and [18.16(ii)](https://dlmf.nist.gov/18.16.E1)). Thus $\rho_n^2$ is the first positive zero of $F_{k,b}$ and lies strictly between $0$ and $1$. No zero ordering is being assumed for odd $n$.

The recurrence gives, coefficient by coefficient (writing $F=F_{k,b}$),

$$
y(1-y)F''+(2-(b+3)y)F'+k(k+b+2)F=0.
$$

Indeed, the coefficient of $y^r$ is

$$
(r+1)(r+2)c_{r+1}+[k(k+b+2)-r(r+b+2)]c_r.
$$

It vanishes by the recurrence, including $r=k$ and all later indices where coefficients are zero.

### Regular equation under the sine scaling.

For odd $n=2k+3$, $k\ge1$, put $t=\pi/n$, $a=\sin^2 t$ and $H=\pi^2(\sin t/t)^2=n^2a$, $c=H-a$. Set $S=\beta_n$ and

$$
v(s)=(1-as^2)F_{k,1}(as^2).
$$

The interval $[0,S]$ has $aS^2=\rho_n^2<1$, $v(0)=1$ and $v(S)=0$. Interior values are positive since $F(0)=1$ and $F$ has no earlier positive zero. Substituting $G(y)=(1-y)F_{k,1}(y)$ into the polynomial equation gives

$$
y(1-y)G''+2(1-y)G'+(k(k+3)+2)G=0.
$$

With $v(s)=G(as^2)$ this yields

$$
s v''+3v'+sVv=0,\qquad V(s)=\frac{c}{1-as^2}.
\tag{1}
$$

Here $c=4a(k+1)(k+2)=a((2k+3)^2-1)>0$. The solution $v$ is a polynomial; no choice or differentiation of a continuous-in-parameter first-root branch is needed.

For a solution with these properties and $a\ge0$, $V>0$ on $[0,S]$. Since $(s^3v')'=-s^3Vv<0$ on $(0,S)$ and $s^3v'=0$ at $s=0$, we have $v'(s)<0$ for $0<s\le S$.

### A weighted moment inequality.

Define

$$
J_1=s^4(v')^2+2s^3vv'+s^4Vv^2,\qquad J_3=s^6((v')^2+Vv^2).
$$

Direct differentiation using (1) gives

$$
J_1'=s^3(2V+sV')v^2,\qquad J_3'=s^5(6V+sV')v^2.
$$

For the rational potential, $2V+sV'=2c/(1-as^2)^2$ and $V'\ge0$. Write

$$
w(s)=\frac{s^3v(s)^2}{(1-as^2)^2}.
$$

Both endpoint expressions vanish at zero, and at $S$ their only terms are $S^4v'(S)^2$ and $S^6v'(S)^2$. All integrands are continuous on $[0,S]$, and $6V+sV'\le3(2V+sV')$. Integrating gives

$$
2c\int_0^S w(s)\,ds=S^4v'(S)^2,\qquad
 S^6v'(S)^2\le6c\int_0^S s^2w(s)\,ds.
$$

Therefore

$$
\int_0^S s^2w(s)\,ds\ge\frac{S^2}{3}\int_0^S w(s)\,ds.
\tag{2}
$$

The mass is strictly positive by interior positivity. This direct virial argument replaces the limiting Bessel and Chebyshev moment computation of the earlier proof.

### Scalar bounds and a lower bound for $S$.

For $0<t\le\pi/20$, $a=\sin^2t<1/40$ and

$$
H_0=\frac{2798929}{288000}\le H(t)<10.
$$

This follows from $49/5<\pi^2<10$ and $t-t^3/6\le\sin t\le t$, since $t^2<1/40$. For $0<u<t\le\pi/20$, write $b=\sin^2u$, $d=H(u)-b$. We have $b<a$, $H(t)\le H(u)$, and

$$
0\le H(u)-H(t)\le\frac{800}{237}(a-b).
\tag{3}
$$

Differentiate $H$ as a function of $t$. Its derivative is $-2\sin(t)\pi^2(\sin t-t\cos t)/t^3$; the bracket is nonnegative, at most $t^3/3$, by differentiating it (derivative $x\sin x$, $0\le x\sin x\le x^2$). Since $\cos t\ge79/80$ and $\pi^2<10$, the derivative of $H(t)+(800/237)\sin^2t$ is nonnegative. Monotonicity proves (3).

It follows that $c<d$ and $K=ad-bc>0$, with

$$
D:=\frac{d-c}{K}\le\frac{1+800/237}{H_0}<\frac{49}{108}.
\tag{4}
$$

Indeed $K=aH(u)-bH(t)\ge H_0(a-b)$, whereas $d-c\le(1+800/237)(a-b)$.

For any solution as above with $a<1/40$ and $c<10$ we show $S>7/6$. Let $C=(114/35)^2$ and define the explicit polynomial

$$
B(s)=\sum_{r=0}^5\frac{(-Cs^2/4)^r}{r!(r+1)!}.
$$

It is positive on $[0,7/6]$: put $z=(s/(7/6))^2\in[0,1]$, so $Cs^2/4=(361/100)z$. In the Bernstein basis $\binom5i z^i(1-z)^{5-i}$ its six coefficients are

$$
\begin{gathered}
 1,\quad \frac{639}{1000},\quad \frac{463921}{1200000},\\
 \frac{302589719}{1440000000},\quad \frac{42583746347}{480000000000},\quad
 \frac{5335536865199}{864000000000000},
\end{gathered}
$$

all positive. The basis sums to one. The polynomial residual is exactly

$$
sB''+3B'+sCB=-\frac{C^6}{88473600}s^{11}<0\qquad(s>0).
$$

On $[0,7/6]$, whenever within the solution's interval, $V\le10/(1-49/1440)<C$. If $S\le7/6$, the Wronskian $M=s^3(v'B-vB')$ satisfies

$$
M'=-s^2v(sB''+3B'+sVB)>0\qquad(0<s<S),
$$

since the displayed residual is negative and $V<C$, $B>0$. But $M(0)=0$ and $M(S)=S^3v'(S)B(S)<0$, a contradiction. Thus $S>7/6$. No quoted Bessel-zero estimate is needed.

### Direct comparison of successive zeros.

Take consecutive odd $n,n+2$ with $n\ge21$. Let $v,X$ be the solution and first zero at $t=\pi/n$, and $z,Y$ those at $u=\pi/(n+2)$, with potentials $c/(1-as^2)$ and $d/(1-bs^2)$. Suppose $X\ge Y$. On $[0,Y]$ both denominators are positive, since $aX^2<1$ and $bY^2<1$. Put $W=s^3(v'z-vz')$ and apply (1) twice. Then

$$
W'(s)=\frac{K(D-s^2)s^3v(s)z(s)}{(1-as^2)(1-bs^2)},\qquad K=ad-bc>0,\quad D=(d-c)/K.
$$

By (4) and the preceding lower bound, $0<D<49/108<Y^2/3$. Put $r=\sqrt D$, so $0<r<Y$. Now $W(0)=0$ and $W(Y)=-Y^3v(Y)z'(Y)\ge0$ because $v(Y)\ge0$ and $z'(Y)<0$. Its derivative is nonnegative before $r$ and nonpositive after $r$. Hence $W\ge0$ everywhere on $[0,Y]$. It follows that $v/z$ is nondecreasing on $(0,Y)$, as its derivative is $W/(s^3z^2)$. Also $(1-bs^2)/(1-as^2)$ is positive and nondecreasing there ($a>b\ge0$). Consequently

$$
R(s)=\frac{v(s)}{z(s)}\frac{1-bs^2}{1-as^2}
$$

is positive and nondecreasing on $(0,Y)$. There is no need to integrate $R$ alone or assume that it is bounded at $Y$.

Write $w(s)=s^3z(s)^2/(1-bs^2)^2$. On $(0,Y)$ the sign of $s^2-D$ changes at $r$, so monotonicity of $R$ implies

$$
\begin{split}
 (s^2-D)\frac{s^3v(s)z(s)}{(1-as^2)(1-bs^2)}
 &=(s^2-D)R(s)w(s)\\
 &\ge R(r)(s^2-D)w(s).
\end{split}
$$

The products on the outer sides extend continuously to the endpoints. Integrating the right side is strictly positive by (2), $Y^2/3>D$, $R(r)>0$ and the positive mass of $w$. Thus integration of $W'$ gives $W(Y)-W(0)<0$, contradicting $W(Y)\ge0$. This proves $X<Y$ for all successive odd $n\ge21$.

### Exact initial comparisons.

For $k=1,\ldots,9$ ($n=2k+3$), use the rational root brackets with denominator $10^9$ from the earlier proof:

$$
\begin{array}{c|rr}
 n & 10^9 L & 10^9 U\\\hline
 5 &499999999&500000001\\
 7 &276393202&276393203\\
 9 &172673164&172673165\\
 11&117472338&117472339\\
 13&84888051&84888052\\
 15&64129925&64129926\\
 17&50121002&50121003\\
 19&40233045&40233046\\
 21&32999284&32999285
\end{array}
$$

We check them differently from the earlier Sturm sequences. For each row, $F_{k,1}(Lz)$, $0\le z\le1$, is expressed as a positive constant $\varepsilon=10^{-12}$ plus a nonnegative linear combination of $z^i(1-z)^{k-i}$, $i=0,\ldots,k$. In fact, the rational Bernstein coefficients are

$$
B_i=\sum_{j=0}^i c_jL^j\frac{\binom{i}{j}}{\binom{k}{j}};
$$

the coefficients of that combination are $\binom ki(B_i-\varepsilon)$. Every $B_i>\varepsilon$ for the rows above, and $F_{k,1}(U)<0$, by exact substitution of the coefficient recurrence. Therefore $F$ is positive throughout $[0,L]$, and its first positive root lies in $(L,U)$ by the intermediate value theorem.

For $t=\pi/n$ use rational bounds $l=3.141592/n<t<h=3.141593/n$. The elementary cubic lower and quintic upper bounds for sine give

$$
l-h^3/6\le\sin t\le h-l^3/6+h^5/120.
$$

The quintic upper bound follows by two derivative comparisons from the cubic lower bound. For all nine rows the lower bound is positive. Thus $\beta_n^2$ lies strictly between

$$
\frac{L}{(h-l^3/6+h^5/120)^2}\qquad\text{and}\qquad
 \frac{U}{(l-h^3/6)^2}.
$$

Exact rational multiplication gives the upper bound of each row through $n=19$ strictly below the lower bound of the succeeding one. For $n=3$, $\rho_3=1$ and $\sin^2(\pi/3)=3/4$. The $n=5$ lower root bound yields $\beta_5>\beta_3$, since $\sin(\pi/5)<3/5$ and $\rho_5^2>499999999/10^9$. This establishes all initial steps and finishes the odd assertion.

∎

## Earlier even-order implication

For $n=2m\ge4$ put $k=m-1$. Let $\theta_k=2\arcsin(\rho_n)$ be the smallest positive angular zero of $P_k^{(1,0)}(\cos\theta)$. Its spectral scale $k+1=n/2$ gives $\lambda_n=n\arcsin\rho_n$. Thus

$$
\beta_n=\frac{\sin(\lambda_n/n)}{\sin(\pi/n)},\qquad
 \pi<\lambda_n,\quad 0<\lambda_n/n<\pi/2.
$$

The strict lower bound on $\lambda_n$ follows from Tkachev's $\beta_n>1$. Castillo and Rafaeli [1, Corollary 2.5, p. 9] give $\lambda_{n+2}\ge\lambda_n$ because $(\alpha,b)=(1,0)$ lies in $D_{\uparrow}$ (p. 6). For fixed $\lambda>\pi$, the function $x\mapsto\sin(\lambda x)/\sin(\pi x)$ strictly decreases where $0<x$ and $\lambda x<\pi/2$. Its derivative has numerator

$$
N(x)=\lambda\cos(\lambda x)\sin(\pi x)-\pi\cos(\pi x)\sin(\lambda x),
$$

with $N(0)=0$ and $N'(x)=(\pi^2-\lambda^2)\sin(\lambda x)\sin(\pi x)<0$. Increasing $n$ strictly increases the ratio at fixed $\lambda$, and increasing $\lambda$ cannot decrease it when its numerator's argument remains below $\pi/2$. This gives the even assertion as a consequence of the earlier result, starting at $n=4$ and not $n=2$. For the odd parameters $(1,1)$, Castillo and Rafaeli's spectral angular ordering is instead decreasing ($D_{\downarrow}$); it does not determine the required sine ratio comparison.

## Related work

Gautschi and Leopardi [2, sections 2.1 and 3.1] discuss inequalities for the differently scaled Jacobi polynomials and their largest zeros. Leopardi [3] studies related monotonicities in connection with positive quadrature on the sphere. Schubr [6] proves outward movement of first zeros and normalized polynomial monotonicity on the unshifted angular scale in a parameter region; his other result [5] concerns normalized polynomials on the adjacent-parameter line at $\cos(t/n)$. These are related angular orderings, not the sine-rescaled odd disk-overlap comparison. We make no firstness claim. The scope is the original symmetric regular disk collections, not arbitrary disk configurations or positivity at zero radius.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d250a8ef6d2ddd4bf5771396b9ff79b98715d8f2/results/analysis/tkachev-odd-disk-overlap-monotonicity/lean) uses the actual regular unit-circle centres, polarized matrix, positivity and supremum radius. It verifies the finite Jacobi coefficient normalization, root bridge, polynomial differential equation, virial identities and moment, finite polynomial lower-bound test, Wronskian comparison, exact rational Bernstein identities, root and sine inequalities and both parity conclusions. Three established input groups are explicit (grade B): Tkachev's original radius characterization, $\rho_3=1$, positive radii and $\beta_n>1$ [7, Theorem 2.1, (4.20), proof p. 1926 and Corollary 7.2]; reflection (6.1), deflation (7.5) and the classical Jacobi zero location [7, 4]; and, only for the already-known even implication, Castillo and Rafaeli's spectral ordering for $(1,0)$ [1, Corollary 2.5]. The finite coefficient normalization and the odd comparison are proved, not additional inputs. The certificate uses exact rational polynomial arithmetic, not an external numerical premise. All 25 accepted modules independently replayed successfully; the 181 audited declarations use only standard Lean axioms (two use none).

## AI Usage

OpenAI Dot developed the odd first-zero comparison, rational certificates and Lean formalization. The revision replaces the parameter derivative and Bessel moment argument by the two virial identities and discrete Wronskian comparison.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, verified the primary source and the even-order antecedent, checked the exact finite inequalities independently and replayed all accepted Lean modules. This is AI review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/tkachev-odd-disk-overlap-monotonicity/note.pdf) used a continuously varied Jacobi equation and Bessel-based moment comparison, with Sturm certificates. The revision gives a direct polynomial equation, virial identities, discrete comparison and positive Bernstein certificates. The odd scope and credit for the prior even result are unchanged.

## References

[1] Kenier Castillo and Fernando R. Rafaeli. Affine scaling of Jacobi zeros: sharp orderings beyond Gautschi's conjectures, 2026.
[arXiv:2608.08258v1](https://arxiv.org/abs/2608.08258v1)

[2] Walter Gautschi and Paul Leopardi. Conjectured inequalities for Jacobi polynomials and their largest zeros. *Numerical Algorithms*, 45:217–230, 2007.
[doi:10.1007/s11075-007-9067-5](https://doi.org/10.1007/s11075-007-9067-5)

[3] Paul Leopardi. Positive weight quadrature on the sphere and monotonicities of Jacobi polynomials. *Numerical Algorithms*, 45:75–87, 2007.
[doi:10.1007/s11075-007-9073-7](https://doi.org/10.1007/s11075-007-9073-7)

[4] NIST Digital Library of Mathematical Functions. [Chapter 18: Orthogonal polynomials](https://dlmf.nist.gov/18). National Institute of Standards and Technology.

[5] Scott Schubr. Gautschi–Leopardi Conjecture 2: scaled Jacobi polynomials on the adjacent-parameter line. Luminary Research Archive, edition 1, 2026.
[doi:10.5281/zenodo.25039598](https://doi.org/10.5281/zenodo.25039598)

[6] Scott Schubr. Leopardi's Conjecture 5.2: scaled Jacobi polynomials increase with the degree up to the first zero. Luminary Research Archive, edition 1, 2026.
[doi:10.5281/zenodo.25032299](https://doi.org/10.5281/zenodo.25032299)

[7] Vladimir Tkachev. Positive definite collections of disks. *Indiana University Mathematics Journal*, 55(6):1907–1934, 2006.
[doi:10.1512/iumj.2006.55.3004](https://doi.org/10.1512/iumj.2006.55.3004)  [arXiv:0709.4460v1](https://arxiv.org/abs/0709.4460v1)
