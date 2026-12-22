# Original question

Kim (Kim 2010, 357, §3) asks:

> Which intervals $\mathcal J\subseteq\mathbb R_+^0$ and operator monotone functions $f$ have the property that $T\otimes S$ is $f$-hyponormal if and only if $T$ and $S$ are $f$-hyponormal? *[Kim, §3, p. 357](https://koreascience.or.kr/article/JAKO201007633730063.pdf#page=7) (Kim 2010)*

Both factors are nonzero. The source’s preceding prose places the spectrum of $|T|$ in $\mathcal J$, but the displayed definition evaluates $f$ on the squared operators. We use the defining inequality $f(T^*T)\ge f(TT^*)$, and hence require that both squared absolute values have spectra in the interval $J\subseteq[0,\infty)$ on which $f$ is operator-monotone. Functional calculus is continuous, with finite continuous extensions at any included endpoints. We test every pair for which all three calculi are defined. If every pair of admissible factors is required to have an admissible product, the additional condition is $JJ\subseteq J$, as positive scalar tests show.

# Classification

Suppose some $x,c,xc$ belong to the interior of $J$. The functions satisfying the equivalence are the constants and $$M(x^p)\quad(0<p\le1),\qquad M(\log x),\qquad
 M(\tan(\kappa\log x))\quad(\kappa>0)$$ on its interior. Here $M$ is real fractional-linear with positive determinant, and the composed function has no poles on the interior of $J$. The tangent phase can be shifted by a fractional-linear change of chart. For nondegenerate multiplicatively closed intervals the logarithmic interval has infinite length, so the tangent family is absent.

If there is no interior triple and $J$ is not a singleton, the assertion is vacuous or involves only scalar multiples of unitaries; every continuous operator-monotone function then works. Indeed, $J$ cannot contain $0$ or straddle $1$, and its log interval $I$ lies on one side of zero. If $I$ is positive, absence of an interior triple means $2\inf I\ge\sup I$; if negative it means $2\sup I\le\inf I$. Only equality with included endpoints allows a product, and then both spectra are forced to be singleton at the extremal endpoint. Singleton $J$ also gives the equivalence.

# Scalar reduction

Write $A\ge_f B$ for $f(A)\ge f(B)$. The tensor property implies, for every positive $c\in J$, $$A\ge_f B \quad\Longleftrightarrow\quad cA\ge_f cB                         \tag{1}$$ for finite positive matrices when all four spectra are in $J$. On $\ell^2(\mathbb Z;\mathbb C^m)$ take the bilateral shift with weights $B^{1/2}$ at $j\le0$ and $A^{1/2}$ at $j\ge1$. Its two squared absolute values agree block by block except at $j=1$, where they are $A,B$. Tensor with $\sqrt c I$ to obtain (1).

Conversely, assume (1) holds for bounded positive operators on Hilbert spaces under the same spectral restrictions. Put $A=T^*T,\ B=TT^*,\ C=S^*S,\ D=SS^*$. From $A\ge_f B$ and $C\ge_f D$, spectral resolution in $C$, then in $B$, gives $A\otimes C\ge_f B\otimes C\ge_f B\otimes D$. The mixed spectra are admissible because the two squared absolute values of any operator share their nonzero spectrum; a zero coordinate, when present, is also admissible and yields equality under zero dilation.

If $A\otimes C\ge_f B\otimes D$, set $d=\|D\|=\|C\|>0$. Since $C\le dI$, operator monotonicity gives $f(A\otimes dI)\ge f(B\otimes D)$. Compress to unit vectors in the second factor whose $D$-spectral measures concentrate at $d$, for example vectors in its spectral projections for $[d-1/n,d]$. The compressed right-hand side converges in operator norm to $f(dB)$ by uniform continuity on the compact joint spectrum, while the left-hand side is always $f(dA)$. Thus $dA\ge_f dB$, and (1) gives $A\ge_f B$. Interchanging the factors proves the other comparison.

# Rigidity

A nonconstant operator-monotone function is real analytic with positive derivative in the interior, by Löwner’s theorem. For $c$ in the interior of $J$, the map $g_c(f(x))=f(cx)$ on an open overlap and its inverse are matrix monotone by (1). The two-by-two Löwner determinant applied in both directions forces $$g_c'(u)g_c'(v)
 =\left(\frac{g_c(u)-g_c(v)}{u-v}\right)^2 .$$ Expanding at $v=u$ gives $Sg_c=0$, where $Sh=h'''/h'-(3/2)(h''/h')^2$; thus $g_c$ is fractional-linear. Choose one interior triple $x_0,c_0,c_0x_0$. For $c$ near $c_0$, the composition $g_{c_0}^{-1}\circ g_c$ acts near $f(x_0)$ by multiplication of $x$ by $c/c_0$ in the input. The Schwarzian chain rule for $F(t)=f(e^t)$ gives $SF(t+s)=SF(t)$ locally for all small $s$. Analyticity makes the Schwarzian constant on the logarithmic interval.

The solutions with $F'>0$ are fractional-linear transforms of $e^{pt}$, $t$, and $\tan(\kappa t)$, according as the constant is negative, zero, or positive. To see this, match the value and two derivatives at one point by a fractional-linear transform of the appropriate model, and apply uniqueness to $F'''=(SF)F'+\tfrac32(F'')^2/F'$. In the power case $p>1$ is impossible: the Pick extension agrees with the meromorphic function $M(z^p)$ on the upper half-plane by analytic continuation, and $\operatorname{Im}(z^p)<0$ somewhere in that half-plane if $p>1$. An increasing real fractional-linear map preserves that sign, contradicting the Pick property.

For each family, dilation on an overlap acts by a real increasing fractional-linear map of the values of $f$. Such maps and their inverses preserve operator order on pole-free intervals, by the inverse-order inequality for definite operators (or by positive affine scaling). This gives (1) on Hilbert spaces, including continuous endpoints. The models are Pick functions: in the trigonometric case $\operatorname{Im}\log z>0$ and $\tan$ maps the upper half-plane into itself. Thus the relevant real pole-free branches are operator-monotone.

# Related Work

Duggal (Duggal 2000) treats powers. Tanahashi and Chô (Tanahashi and Chô 2004), as well as Kim (Kim 2005), treat log-hyponormality. The classification gives necessity and includes the tangent-log family on restricted intervals.

# AI Usage

OpenAI Dot developed the bilateral step-shift test, the approximate-eigenvector tensor comparison, and the Schwarzian classification. No computer certificate was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the continuous-calculus proof and the source scope.





Duggal, B. P. 2000. “Tensor Products of Operators—Strong Stability and $p$-Hyponormality.” *Glasgow Mathematical Journal* 42: 371–81. <https://doi.org/10.1017/S0017089500030068>.





Kim, In Hyoun. 2005. “Tensor Products of Log-Hyponormal Operators.” *Bulletin of the Korean Mathematical Society* 42 (2): 269–77.





———. 2010. “Weyl’s Theorem and Tensor Product for Operators Satisfying $T^{*k}|T^2|T^k\ge T^{*k}|T|^2T^k$.” *Journal of the Korean Mathematical Society* 47 (2): 351–61. <https://doi.org/10.4134/JKMS.2010.47.2.351>.





Tanahashi, Kōtarō, and Muneo Chô. 2004. “Tensor Products of Log-Hyponormal and of Class $A(s,t)$ Operators.” *Glasgow Mathematical Journal* 46: 91–95. <https://doi.org/10.1017/S0017089503001563>.




