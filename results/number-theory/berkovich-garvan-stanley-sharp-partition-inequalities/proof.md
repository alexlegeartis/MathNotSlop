# Alternative proof

[Vincent Zhu, *Strict bounds for the even and odd values of the Stanley partition difference*, Theorem 1](https://github.com/vzhu08/math-results/blob/b682b2cd11581fbffe1eb2231ad304099668a8a7/results/stanley-partition-bounds/paper.tex) (26 December 2026) proves both exact Berkovich–Garvan inequalities in the stated ranges, before this note's recorded derivation and first public release (27 December 2026). His argument uses the same generating products and Gaussian shifts, regularized vertical Fourier inversion, and exact initial-range checks. The following alternative evaluates the principal term by Hankel contour deformation and uses a different explicit error estimate and finite check. No priority or independent novelty is claimed.

## 1. Exact transformation
For complex z with Re z>0 put E(z)=prod_{j≥1}(1−e^(−jz)). Let A=13π²/48, a=(r−4)/8, B_r=13/24−4a², C_r=1/(4√(2π)cos(πa)). Then B_1=−1/48, B_3=23/48. Jacobi triple product gives
$$
 \Theta_r(z)=\sum_{m\in\mathbb Z}(-1)^m e^{-z(4m^2+(r-4)m)}
 =(e^{-rz},e^{-(8-r)z},e^{-8z};e^{-8z})_\infty.
$$
Using E(2z)/E(8z) for the residue classes 2,4,6, this implies exactly
$$
 F_r(e^{-z})=\frac{E(8z)^2}{E(z)E(2z)\Theta_r(z)}.
$$
The usual Gaussian Poisson formula, applicable for Re z>0 by analytic continuation from positive real z, gives
$$
 \Theta_r(z)=e^{4a^2z}\frac{\sqrt\pi}{2\sqrt z}\sum_{k\in\mathbb Z}
 e^{-\pi^2(k-1/2)^2/(4z)}e^{2\pi i(k-1/2)a}.
$$
The sign in the phase can equally be reversed since the paired terms yield cosines. Set u=exp(−π²/(2z)). The leading k=0,1 pair is
$$
 \sqrt{\pi/z}\cos(\pi a)e^{4a^2z-\pi^2/(16z)}.
$$
The ratio of remaining paired terms to this leading pair has absolute value at most
$$
 \frac1{\cos(\pi a)}\sum_{j\ge1}|u|^{j(j+1)/2}\le 3|u|/(1-|u|),
$$
since cos(3π/8)>1/3. Use the standard product inversion
$$
 E(z)=\sqrt{2\pi/z}\,e^{-\pi^2/(6z)+z/24}E(4\pi^2/z).
$$
For completeness, this may be obtained without a modular-form theorem: differentiate the shifted Jacobi triple product at its zero to get the odd theta derivative proportional to E(z)^3 times its simple exponential factor; apply Gaussian Poisson to the odd theta and its derivative, compare constants on the positive real axis, and take positive cube root there, then extend analytically. Equivalently quote the classical Jacobi imaginary transformation in product form.

The three E correction factors in F are E(8z) mapped to P(u)^2, E(2z) to P(u^4), and E(z) to P(u^8), where P(u)=prod(1−u^j). For ρ=|u|≤10^−6, |log P(u^k)|≤ρ^k/(1−ρ^k)^2. Together with the theta remainder, straightforward bounds give
$$
 F_r(e^{-z})= C_r\sqrt z\,e^{A/z+B_rz}(1+R_r(z)),\quad |R_r(z)|\le20\rho
$$
whenever ρ≤10^−6. For example, |log(P(u)^2/(P(u^4)P(u^8)))|≤4ρ, so its deviation from 1 ≤5ρ; inverse theta normalized denominator has deviation ≤4ρ; product then ≤10ρ, safely ≤20ρ. Constants A,B,C follow by direct combination; 13π²/48 and B above are important for opposite signs.

## 2. Cauchy coefficient extraction and explicit error
Write N=n+B_r, t=√(A/N), and L_r(N)=C_r√A/(2√π N) exp(2A/t). For n≥7000, 0<t≤1/50. Cauchy integral on z=t+iy, −π≤y≤π gives coefficient
$$
 f_r(n)=\frac1{2\pi i}\int_{t-i\pi}^{t+i\pi} F_r(e^{-z}) e^{nz}\,dz.
$$
On |y|≤t, Re(1/z)≥1/(2t), ρ≤e^{−π²/(4t)}<10^−6, |sqrt z|≤2√t, Re(A/z+Nz)≤2A/t. Thus replacing F by C√z exp(A/z+Bz) on this segment makes absolute error ≤20 C t^(3/2) exp(2A/t−π²/(4t)) (using length/2π and the deliberately loose constant).

On t≤|y|≤π, the ordinary partition factor alone yields exponential decay. Its log absolute ratio at e^{−z} to e^{−t} is
$$
 -\sum_{j,k\ge1}e^{-tkj}(1-\cos(kjy))/k
 \le -\sum_{j\ge1}e^{-tj}(1-\cos(jy)).
$$
Other five reciprocal products separately have absolute ratio at most 1. With s=e^(−t), the final sum equals
$$
 \frac{s(1+s)(1-\cos y)}{(1-s)((1-s)^2+2s(1-\cos y))}.
$$
It is increasing in 1−cos y, hence min at y=t. Use s≥0.9, 1−s≤t, 0.49 t²≤1−cos t≤t²/2, yielding ≥0.4/t. At positive real t, the transform above gives F_r(e^−t)≤2 C √t exp(A/t+B_rt). Minor integral absolute error ≤2 C√t exp(2A/t−0.4/t).

To replace the resulting central vertical segment by a Hankel-type contour, extend each endpoint horizontally to Re z→−∞ along Im z=±t. Both half-lines lie off the branch cut; use the principal square root. On x∈[0,t], Re(A/(x±it)+N(x±it))≤3A/(2t), |sqrt z|≤2√t. On x≤0, Re(A/z)≤0 and |sqrt z|≤√t+√|x|, so integral along a negative half-line ≤√t/N+Γ(3/2)/N^(3/2)≤2√t/N. The resulting total two-tail error after multiplication by C/(2π) is bounded by
$$
 2C t^{3/2} e^{3A/(2t)}+ 2C\sqrt t/N.
$$
Let M_r(N) be the integral along the whole extended contour with C√z exp(A/z+Nz), oriented from lower-left infinity around the right to upper-left infinity. Combining the three errors and dividing by L_r(N) gives the bound
$$
 \frac{|f_r(n)-M_r(N)|}{L_r(N)}
 \le 40\sqrt{\pi A}, t^{-1/2} e^{-\pi^2/(4t)}
 +4\sqrt{\pi A},t^{-3/2}e^{-0.4/t}
 +4\sqrt{\pi A},t^{-1/2} e^{-A/(2t)}
 +4\sqrt{\pi/A},\sqrt t\,e^{-2A/t}
 <t/100.
$$
The last strict inequality follows, for example, by dividing each summand by t; every expression t^{−p}e^{−c/t} involved is increasing for t≤.02, since c>p t, so bound at t=.02. A∈(2.67,2.68), π∈(3.14,3.142). The second term divided by t is at most 12*50^(5/2)*e^−20 <0.001 and the other terms are <0.000001 each (e^−π²/(.08), e^−A/.04, e^−2A/.02). This is much stronger than required.

## 3. Evaluate the principal integral without an asymptotic theorem
On the extended contour, |z|≥t. Expand e^(A/z) termwise; absolute uniform convergence against integrable e^(Nx)|z|^(1/2) on negative tails permits integration. The elementary Hankel integral of z^(1/2−j)e^(Nz) is N^(j−3/2)/Γ(j−1/2). One can prove the j=0 and j=1 cases directly by squeezing the contour onto the negative real axis, whose two branch values have difference determined by sin(π/2); both powers are locally integrable at 0. For higher j use integration by parts on the fixed nonsingular contour: integral of derivative along it vanishes at the two infinite endpoints, and the Gamma recurrence follows. Using Γ(1/2)=√π and Γ(−1/2)=−2√π, summing the resulting power series is elementary, with hyperbolic functions:
$$
 M_r(N)= C_r (A/N)^{3/4} \sqrt{2/(\pi X)}\left(\sinh X-\frac{\cosh X}{X}\right),\quad X=2\sqrt{AN}=2A/t.
$$
Indeed the series equals (A/N)^(3/4) times sum (X/2)^(2j−3/2)/(j!Γ(j−1/2)), using the displayed inverse powers; the half-integer series sums to the expression above by comparing powers. This gives
$$
 M_r(N)=L_r(N)\left[1-\frac{t}{2A}-e^{-4A/t}\left(1+\frac{t}{2A}\right)\right].
$$
The factor C√A/(2√π) equals exactly √(13/6)/(32 sin(rπ/8)), giving the two benchmark quantities L_r(n). In r=3, sin(3π/8)=cos(π/8).

## 4. Signs for every n≥7000
For r=1, B<0. L_r(x) is strictly increasing for x>1/A, since derivative of log L is √(A/x)−1/x. Thus L_r(N)<L_r(n). Main factor ≤1−t/(2A), and total error relative to L_r(N) <t/100, so f_r(n)<L_r(N)<L_r(n).

For r=3, B=23/48. The logarithm of L_r(N)/L_r(n) equals
$$
 \frac{2\sqrt A B}{\sqrt N+\sqrt n}-\log(1+B/n)
 \ge Bt-B/n\ge Bt-2Bt^2/A>0.47t,
$$
because n=N−B≥N/2, A>2.67 and t≤.02. On the other hand t/(2A)+e^(-4A/t)(1+t/(2A))<0.19t, hence despite the t/100 relative error f_r(n)>(1−.20t)L_r(N). Therefore f_r(n)/L_r(n)>(1−.20t)(1+.47t)>1. All constants are strict.

## 5. Exact finite check
Initialize $a_0=1$ and $a_m=0$ for $1\le m\le7000$. For each $j=1,\ldots,7000$, update $a_m\leftarrow a_m+a_{m-j}$ for ascending $m=j,\ldots,7000$. Perform this update sequence once, and twice in total if $j\bmod8\in\{r,2,4,6,8-r\}$. This is truncated multiplication by $(1-q^j)^{-1}$ with the required multiplicity, so $a_m=f_r(m)$. All comparisons are exact. Fixed-point scale Q=10^50; every positive multiplication is rounded outwards by integer floor/ceiling; square-root bounds use integer square roots. Bound pi by Machin π=16 arctan(1/5)−4 arctan(1/239), with obvious alternating rational remainders after 42 and 16 terms respectively. Bound sine/cosine by half-angle radicals. Exponential is computed by the Taylor polynomial through degree 50 at x/512<1, with residual <3/51!<1/Q, then nine outward-rounded squarings. Explicit coefficient comparison is exact integer n f_r(n) Q against lower bound of n L_r(n) Q for upper, upper bound for lower. The comparison margins are strictly positive.

Exact checks (all comparisons, no failures):
- r=1 n=1…7000: min relative diagnostic margin 0.004057854930164462, final coefficient 115 decimal digits.
- r=3 n=2…7000: min relative diagnostic margin 0.0056489452577392464, final coefficient 114 digits.
