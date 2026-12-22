# Original question

For a holomorphic self-map $\varphi$ of the unit disc $\mathbb D$, let $C_\varphi f=f\circ\varphi$ on $H^2(\mathbb D)$. An algebra is *strongly compact* if its unit ball is relatively compact in the strong operator topology. After classifying the singly generated algebras for linear-fractional symbols with a boundary fixed point, Shapiro left one commutant case open:

> Under the hypotheses of Theorem 4.1.3 ($\varphi$ hyperbolic with attractive fixed point on $\partial U$ and repulsive one in $U_e$), is $\operatorname{com}(C_\varphi)$ strongly compact? *Shapiro (2012), Question 4.1.4, p. 866. (Shapiro 2012)*

This is Question 4.1.4 in (Shapiro 2012, 866); $U_e$ is the exterior of the closed unit disc on the Riemann sphere. Shapiro later conjectured a negative answer for $\varphi(z)=(1+z)/2$ (Shapiro 2018, sec. 5).



**Theorem 1**. *If $\varphi$ satisfies the hypotheses of Shapiro’s Question 4.1.4, then the unit ball of $\operatorname{com}(C_\varphi)$ is not relatively compact in the strong operator topology.*





*Proof.* A disc automorphism can send the exterior fixed point to infinity, and a subsequent rotation can send the boundary fixed point to $1$. The conjugated map fixes both infinity and $1$, so has the form $\varphi_r(z)=rz+1-r$. The self-map condition gives $|r|+|1-r|\leq1$, hence $r\in[0,1]$; nonconstancy and the stated hyperbolic hypothesis give $0<r<1$. Conformal conjugacy by a disc automorphism induces a bounded invertible similarity on the Hardy-space operators. Such a similarity preserves strong compactness of the commutant, because it and its inverse preserve boundedness and are continuous in the strong operator topology. Thus it suffices to treat $\varphi_r$.

Let $\tau(z)=(1+z)/(1-z)$ take $\mathbb D$ onto the right half-plane $\mathbb C_+$. The Hardy-space unitary is $$(Jf)(w)=\frac{\sqrt2}{w+1}\,f(\tau^{-1}(w)),$$ using boundary measures $d\theta/(2\pi)$ and $dy/(2\pi)$, respectively. The boundary change of variables has Jacobian $2/(1+y^2)$; equivalently this is the usual Hardy conformal transfer. Since $\tau\varphi_r\tau^{-1}(w)=(w+1-r)/r$, direct substitution gives $$(JC_{\varphi_r}J^{-1}H)(w)=\frac1r H\!\left(\frac{w+1-r}{r}\right).$$ The Hardy Paley–Wiener theorem identifies $H^2(\mathbb C_+)$ unitarily with $L^2(0,\infty)$ by the Laplace transform $\mathcal LF(w)=\int_0^\infty e^{-wx}F(x)\,dx$. Changing the integration variable gives $$\bigl(\mathcal L^{-1}JC_{\varphi_r}J^{-1}\mathcal LF\bigr)(x)
  =e^{-(1-r)x}F(rx)=: (T_rF)(x).$$

Put $a=\log(1/r)>0$. For each $j\in\mathbb Z$, multiplication by $m_j(x)=\exp(2\pi i j\log x/a)$ is unitary and commutes with $T_r$, since $m_j(rx)=m_j(x)$. Take $$F_0(x)=a^{-1/2}x^{-1/2}\mathbf 1_{[1,r^{-1})}(x).$$ Then $\langle m_jF_0,m_kF_0\rangle=\int_0^1e^{2\pi i(j-k)s}\,ds=\delta_{jk}$ by $s=\log x/a$. Evaluation at $F_0$ is continuous in the strong operator topology, but the images $m_jF_0$ do not form a relatively compact set. Thus the commutant unit ball is not relatively compact in that topology. ◻



# Related Work

The multipliers here act on the Laplace variable, unlike the analytic multipliers on $H^2(\mathbb D)$ considered immediately after Question 4.1.4 in (Shapiro 2012). In fact the model commutant contains all multiplication operators given by bounded measurable functions on the fundamental interval $[1,r^{-1})$, extended multiplicatively periodically. Minimality and the double commutant property, studied by Lacruz and coauthors (Lacruz et al. 2018, 2019), ask about equality of different algebras, not compactness of the commutant’s unit ball. Recent work on local spectral subspaces of subordinated composition semigroups (Gallardo-Gutiérrez and González-Doña 2025) and essential spectra of Hardy-space composition operators (Gallardo-Gutiérrez and Lindström 2026) also concerns different properties. Shapiro’s positive result for the singly generated algebra for this class remains unchanged.

# AI Usage

OpenAI Dot derived the half-line dilation model and the commuting unitary multipliers giving an orthonormal orbit. No computational proof was used.

# AI Reviewers

An independent AI reviewer checked the source question, the normal form and weighted dilation, and the resulting failure of strong compactness.





Gallardo-Gutiérrez, Eva A., and F. Javier González-Doña. 2025. “Local Spectral Theory for Subordinated Operators: The Cesàro Operator and Beyond.” <https://arxiv.org/abs/2508.04376>.





Gallardo-Gutiérrez, Eva A., and Mikael Lindström. 2026. “Spectrum and Essential Spectrum of Composition Operators on Hardy Spaces.” <https://arxiv.org/abs/2612.03377>.





Lacruz, Miguel, Fernando León-Saavedra, Sran Petrović, and Luis Rodríguez-Piazza. 2018. “Composition Operators with a Minimal Commutant.” *Advances in Mathematics* 328: 890–927. <https://doi.org/10.1016/j.aim.2018.02.012>.





———. 2019. “The Double Commutant Property for Composition Operators.” *Collectanea Mathematica* 70: 501–32. <https://doi.org/10.1007/s13348-019-00244-7>.





Shapiro, Joel H. 2012. “Strongly Compact Algebras Associated with Composition Operators.” *New York Journal of Mathematics* 18: 849–75. <https://nyjm.albany.edu/j/2012/18-43v.pdf>.





———. 2018. “Some Algebras of Composition Operators.” <https://www.joelshapiro.org/Pubvit/Downloads/CompOpAlgs/compopalgs.pdf>.




