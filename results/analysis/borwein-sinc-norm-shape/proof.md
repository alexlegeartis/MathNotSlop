#### Original question.

Borwein, Borwein and Leonard (Borwein, Borwein, and Leonard 2010), in their [March 2009 preprint, p. 3](https://carmamaths.org/resources/db90/pdfs/db90-133.00.pdf#page=3), Figure 2 and the following conjecture, ask whether $$I(p)=\sqrt p\int_0^\infty\left|\frac{\sin x}{x}\right|^p\,dx$$ is increasing above the global minimum near $3.36$ and concave above an inflection point near $4.469$. Their conjecture and the exact printed values are linked in the accompanying README.

#### Theorem.

There are unique $p_{\min}\in(429/128,431/128)$ and $p_{\mathrm{inf}}\in(571/128,573/128)$ such that $I$ strictly decreases on $(1,p_{\min})$ and strictly increases on $(p_{\min},\infty)$. Moreover $I''>0$ on $[2,p_{\mathrm{inf}})$ and $I''<0$ on $(p_{\mathrm{inf}},\infty)$.

#### Small exponents.

Write $s=-\log|\sin x/x|$, $M_j(p)=\int_0^\infty s^j e^{-ps}dx$ and $J_j=I^{(j)}/\sqrt p$. The ratio $M_1/M_0$ decreases with $p$, by the variance identity. At $p=2$, this ratio is $1-\gamma>2/5$: the Fourier transform of $\operatorname{sinc}^2$ is triangular and vanishes at all frequencies $2k$, $k\ge1$, so the Abel-smoothed Fourier series of $\log(2|\sin x|)$ integrates to zero against it. Logarithmic differentiation at $t=0$ of $$\int_0^\infty x^{t-2}\sin^2 x\,dx
 =\frac{\pi 2^{-t}}{2\Gamma(2-t)\cos(\pi t/2)}$$ gives the claimed ratio. Abel convergence under the integral follows by domination for $r\in[1/2,1)$ by a constant plus $|\log|\sin x||$. On $[0,\pi/2]$, use $\operatorname{sinc}x\ge1-x^2/6$ and Bernoulli’s inequality; on $[\pi/2,\pi]$ use $\operatorname{sinc}x\ge 2(\pi-x)/\pi^2$; on the middle half of every subsequent lobe, use $|\sin x|\ge 2^{-1/2}$. These give $$M_0(5/4)\ge \pi/2-5\pi^3/576+(2/9+2^{1/8})\pi^{-1/4}
 >(\pi/2)e^{3/8}.$$ Convexity of $\log M_0$ gives $M_1(5/4)/M_0(5/4)>1/2$. Hence $J_1<0$ for $1<p\le2$.

#### Large exponents.

On $(0,\pi)$ put $S(x)=-\log(\sin x/x)$, let $x(s)=S^{-1}(s)$, and let $h(s)=x(s)/\sqrt s$. The first lobe contributes $I_0(p)=\int_0^\infty e^{-u}\sqrt u\,h(u/p)\,du$. The Euler product gives $S(x)=\sum_{n\ge1}c_nx^{2n}$, $c_n>0$, $c_1=1/6,c_2=1/180$. Put $A=xS'/S$ and $B=xS''/S'$. Then $A>2$, and $B\ge A-1$ by nonnegativity of the variance of the powers with weights $c_nx^{2n}/S$. Differentiating gives $$-h'=\frac{h(A-2)}{2As},\qquad
 (sh)''\le-\frac{x}{4s^{3/2}}\left(1-\frac4{A^2}\right).$$ For $1\le u\le2,\ p\ge12$, one has $x(u/p)<1$, $S'\le x/2$, and $x^2/6\le S\le x^2/5$, by the Euler series and product. Thus $A\le3$, $h\ge\sqrt5$, and $A-2\ge x^4/(90S)\ge5s/18$. It follows that $-h'>1/10$ and $-(sh)''>3/50$ there. Integrating just this $u$-interval gives $I_0'>1/(80p^2)$ and $-I_0''>3/(400p^3)$. Differentiation is legitimate by analytic inversion of $S(\sqrt y)$ at zero and of $\sin x/x$ at $\pi$. On all later lobes $|\operatorname{sinc}x|\le1/4$. For $j=1,2$, the absolute normalized derivative factor is bounded by $s^j$ when $p\ge12$. The maximum of $s^je^{-(p-2)s}$ over $s\ge\log4$ is at the left endpoint. Thus the absolute tail derivative is bounded by $(2/3)\sqrt p\,4^{2-p}$, smaller than both first-lobe bounds from $p=12$ onward.

#### Compact certificate.

The accompanying verifier encloses the finite lobe integrals by midpoint sums, using half the mesh size times total variation as the error bound. The phase $s$ is monotone in the first lobe and has at most two monotone pieces in every later lobe; $s^m e^{-ps}$ has at most one turning point, giving the stated variation enclosure. Omitted tails have the appropriate sign for lower bounds on $J_2$ and upper bounds on $J_3$; for the upper bound on $J_2$ the verifier integrates $x^{-p}(\log x)^2$ on the tail. It bounds parameter variation on each dyadic cell by differentiating the following finite-lobe expressions: $$J_2=M_2-M_1/p-M_0/(4p^2),\qquad
 J_3=-M_3+3M_2/(2p)+3M_1/(4p^2)+3M_0/(8p^3).$$ Elementary Taylor enclosures for sine, logarithm and exponential, with binary64 rounding allowances, are detailed below. The verifier closes 39 cells for $I''>0$ on $[2,33/8]$, 16 cells for $I'''<0$ on $[33/8,39/8]$, and 135 cells for $I''<0$ on $[39/8,12]$. A separate endpoint pass certifies the two root brackets.

#### Conclusion.

These signs show that $I''$ has exactly one zero on $[2,\infty)$, changing from positive to negative. Strict concavity after that zero and the finite limit $\sqrt{3\pi/2}$ force $I'>0$ there. The strict positive curvature back to $2$, and $I'<0$ below $2$, give the unique global minimum.

# Related Work

Bailey and Borwein (Bailey and Borwein 2010) numerically estimated the two locations to high precision, and explicitly left the global sign assertion unresolved. Kerman, Ol’hava and Spektor (Kerman, Oľhava, and Spektor 2015) obtained the asymptotic expansion, which yields eventual signs but does not settle the finite exponent range.

# AI Usage

OpenAI Dot developed the first-lobe Euler-product estimates, the low-exponent moment bounds and the midpoint certificate with explicit rounding allowances. The verifier is part of the proof.

# AI Reviewers

A separate OpenAI Dot research agent checked the analytic inequalities, the IEEE binary64 enclosure, the primary wording and numerical antecedents, and independently replayed both certificates.





Bailey, David H., and Jonathan M. Borwein. 2010. “Experimental Computation with Oscillatory Integrals.” In *Tapas in Experimental Mathematics*, 517:25–40. Contemporary Mathematics.





Borwein, David, Jonathan M. Borwein, and Isaac E. Leonard. 2010. “$L^p$ Norms and the Sinc Function.” *American Mathematical Monthly* 117 (6): 528–39. <https://doi.org/10.4169/000298910X492817>.





Kerman, Ron, Rastislav Oľhava, and Susanna Spektor. 2015. “An Asymptotically Sharp Form of Ball’s Integral Inequality.” *Proceedings of the American Mathematical Society* 143 (9): 3839–46. <https://arxiv.org/abs/1708.08099>.






# Additional details of the certificate

## Enclosures used by the verifier

For k≥1 and the phase t in (0,1), s(t)=log(π(k+t)/sin(πt)) has derivative strictly increasing, because the second derivative is π²csc²(πt)−1/(k+t)²>0. Hence each phase has at most two monotone pieces. On the first lobe s is increasing by the positive Euler expansion. The function g_m(s)=s^m exp(−ps) increases up to m/p then decreases, or just decreases if m=0. Its variation on each phase k≥1 is at most four times its maximum over s≥log(kπ), and on the first lobe at most twice its maximum (once for m=0). For interval width h, the midpoint error is bounded by h/2 times interval variation: split the cell at its midpoint and bound the error on each half by h/2 times variation there. Summing gives the displayed h·tv/2.

For p≥2 the integrand of J₂=I″/√p is nonnegative on x≥π, using s≥log4. Therefore in mode 0 discarding the tail is safe. Similarly the J₃=I‴/√p integrand is negative there for p≥33/8; divide its cubic by s³ and use s≥log4. Mode 1 discards the negative tail. In mode 2, the integrand is at most s² exp(−ps)≤(log x)² x^(−p) for x≥8π, since s≥log x>2/p. Integrating gives the bound $X^{1-a}[(\log X)^2+2\log X/(a-1)+2/(a-1)^2]/(a-1)$ at $a$, with $X=8\pi$.

For a p-cell [a,b] and p midpoint, (truncated) M_m at any parameter in that cell is bounded by H_m: on s≤20 multiply the midpoint positive integrand by exp(20(p−a)); on s>20 its integrand is at most 20^m exp(−20a) throughout the finite x-domain because a≥2, m≤4. Differentiate finite J₂ and J₃ and take the triangle bound using H and a; the exact derivative bounds are
$$B_2=H_3+H_2/a+5H_1/(4a^2)+H_0/(2a^3),\quad B_3=H_4+3H_3/(2a)+9H_2/(4a^2)+15H_1/(8a^3)+9H_0/(8a^4).$$
For each cell take $p=(a+b)/2$, $d=(b-a)/2$; use $K=4$ lobes in the first two tests and $K=8$ in the third. Enclose truncated moments by midpoint sums on $N=8192$ equal subdivisions per lobe, with endpoints $L_j,U_j$ given by subtracting or adding half the mesh times the variation bound and $10^{-7}$. Take $H_j=(U_j e^{20(p-a)}+K\pi 20^j e^{-20a})(1+10^{-9})+10^{-7}$. The three acceptance margins, on their respective ranges, are
$$\begin{aligned}
&L_2-U_1/p-U_0/(4p^2)-d B_2(1+10^{-9})-10^{-7},\\
&L_3-3U_2/(2p)-3U_1/(4p^2)-3U_0/(8p^3)-d B_3(1+10^{-9})-10^{-7},\\
&-U_2+L_1/p+L_0/(4p^2)-dB_2(1+10^{-9})\\
&\hspace{12mm}-\frac{X^{1-a}}{a-1}\left((\log X)^2+\frac{2\log X}{a-1}+\frac2{(a-1)^2}\right)(1+10^{-9})-10^{-7}.
\end{aligned}$$
Bisect any cell whose margin is not strictly positive, at its dyadic midpoint; starting from $[2,33/8]$, $[33/8,39/8]$, $[39/8,12]$, this produces respectively 39, 16 and 135 accepted leaves with no unresolved cells (depth at most 15).

## Binary64 rounding allowances

The transcendental bounds use only the displayed finite series. Dyadic phase ratios and every p-cell endpoint/midpoint are exact. IEEE 754 binary64 unit roundoff is 2⁻⁵³; every nonzero value used is normal apart from possible unused 2⁻¹⁰²³ in the lookup table. The π and log2 literal errors are <3·10⁻¹⁶ and <10⁻¹⁶ respectively, for example from rational Machin and atanh series.

The sin(y)/y Horner polynomial has argument y²≤(π/2)² and 13 terms; alternating truncation <(π/2)^26/27!<2·10⁻²³. Absolute computed error <10⁻¹³: the absolute sum of terms is sinh(y)/y<1.5, with <50 arithmetic levels along any coefficient-evaluation path, and argument perturbation <5·10⁻¹⁵ (the derivative of this absolute-coefficient sum in y² is <1). True sin(y)/y≥2/π, so relative error in the positive sinc ratio is <2·10⁻¹³.

Write the logarithm argument uniquely as $2^e v$ with integer $e$ and $1\le v<2$; z=(mantissa−1)/(mantissa+1) is in [0,1/3]. The odd atanh series tail after degree 35 is <2(1/3)^37/[37(1−1/9)]<2·10⁻¹⁹. Coefficient/operation perturbation is <10⁻¹³ since the series has positive terms and bounded sum, and |exponent|≤34 by the input bounds. In combination with the sinc ratio error, each sampled s has absolute error <10⁻¹¹. The same 10⁻¹¹ reduction is used conservatively on log(kπ).

The binary range reduction for exp(−v), v≤240, uses integer q only as a decomposition: whether q is an adjacent integer to the exact floor from division near a boundary has no effect on the identity exp(−v)=2^(−q) exp(q log2−v). The polynomial argument has absolute value <0.7; the reduction error is <10⁻¹², the Taylor tail after degree 16 is <2·10⁻¹⁷, and absolute Horner error is <10⁻¹³ by absolute term sum <3 and <60 arithmetic levels. Since the exponential of the reduced argument exceeds 0.49, its relative error is <10⁻¹¹, including binary scaling. The raw exponential argument evaluation p·s adds at most 3·10⁻¹⁴ arithmetic error for s≤20; s uncertainty is handled separately.

For g_m(s) and 0≤m≤4, p∈[2,12], its value is at most 1 (j^j/(2e)^j≤1 for j≤4), and |g_m′|≤16 by splitting the two monomials. Each evaluated summand then has absolute error <2·10⁻¹⁰ including uncertainty in s. Multiplying by total integration length <26 bounds sampled-value error by 5.2·10⁻⁹. Summing 65536 nonnegative terms causes accumulated integral error at most 26 γ₆₅₅₃₆<2·10⁻¹⁰, using γ_n=n·2⁻⁵³/(1−n·2⁻⁵³). Evaluation of TV maxima has error <10⁻⁷ even before multiplying by h/2 (use the same derivative bound and <8 terms counted four times); all the preceding errors fit in the additive 10⁻⁷ moment pad. Multiplicative 1+10⁻⁹ in H, derivative products, and tail dominates relative roundoff, while final 10⁻⁷ additive tests dominate rounding of the small final signed sums. The p-cell factors remain finite even for initial coarse cells; no reliance on unverified transcendental evaluations.

## Optional root isolation (also replayed)

For the root brackets use $N=16384$ subdivisions per lobe and $K=48$ lobes for $J_1$, $K=24$ for $J_2$. With $X=K\pi$, $g=\log X$, and $u=p-1$, put
$$T_1=\frac{X^{-u}}u(g+1/u),\qquad T_2=\frac{X^{-u}}u(g^2+2g/u+2/u^2).$$
The normalized first derivative is enclosed between $L_0/(2p)-U_1-T_1(1+10^{-9})-10^{-7}$ and $U_0/(2p)-L_1+10^{-7}$; the second between $L_2-U_1/p-U_0/(4p^2)-10^{-7}$ and $U_2-L_1/p-L_0/(4p^2)+T_2(1+10^{-9})+10^{-7}$. These follow from the negative first-derivative tail and nonnegative second-derivative tail, bounded in absolute value by the integrals of $(\log x)x^{-p}$ and $(\log x)^2x^{-p}$ respectively. On the enlarged mesh $NK\le786432$ and total length is less than 151; integral sampling-value error is less than $3.1\cdot10^{-8}$ and summation error less than $1.4\cdot10^{-8}$, still inside the $10^{-7}$ pad. Remaining estimates are unchanged.

Actual enclosure receipts at exact endpoints: J₁(429/128)≤−0.00017061847; J₁(431/128)≥0.00000932516; J₂(571/128)≥0.00001659648; J₂(573/128)≤−0.00000780693. Thus the unique global minimum lies in (3.3515625,3.3671875), and the unique inflection on [2,∞) lies in (4.4609375,4.4765625).
