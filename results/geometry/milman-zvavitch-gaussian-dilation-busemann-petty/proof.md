# Question and result

In [the 2008 Dilation Problem](https://www.math.kent.edu/~zvavitch/zvavitch_sections_translations_dilates.pdf#page=2), posed by Milman and stated by Zvavitch (Zvavitch 2008), the hypothesis is that $rP$ has no larger Gaussian section than $rQ$ in any corresponding central hyperplane, for every $r>0$. Does it follow that $P$ has no larger Gaussian measure than $Q$? Zvavitch proved a negative answer for $n\ge7$ and explicitly left dimensions five and six. The ordinary Gaussian section comparison already gives an affirmative answer for $n\le4$ (Zvavitch 2004). Lafi and Zvavitch (Lafi and Zvavitch 2025, Question 3) again left the rotation-invariant log-concave problem open in dimensions five and six.



**Theorem 1**. *Let $n\ge5$, and let $\varphi:[0,\infty)\to(0,\infty)$ be continuous and nonincreasing. In each Euclidean subspace use the density $x\mapsto\varphi(|x|)$ with respect to its Lebesgue measure, denoted by $\mu$ in the ambient space and $\mu_{u^\perp}$ in $u^\perp$. There are smooth strongly convex origin-symmetric bodies $P,Q$ with $$\mu_{u^\perp}(rP\cap u^\perp)\le\mu_{u^\perp}(rQ\cap u^\perp)
      \quad(u\in S^{n-1},\,r>0),
      \qquad \mu(P)>\mu(Q).$$ Consequently the Gaussian dilation comparison holds exactly in dimensions at most four.*



# Three latitudes on a cylinder

Set $\alpha=(n-4)/2>0$ and choose $x_1=1/4,x_2=1/2,x_3=3/4$; write $z_i=\sqrt{x_i}$. For an even axial function $w(v)=w_0(|v_n|)$, the unnormalized Funk transform in direction $u$, with $s=1-u_n^2>0$, is a positive constant times $$s^{-\alpha-1/2}\int_0^1 w_0(z)(s-z^2)_+^\alpha\,dz.             \tag{1}$$ Indeed $v_n$ on the equator is $\sqrt s$ times a unit-sphere coordinate in $u^\perp$, where its coordinate density is proportional to $(1-y^2)^\alpha$.

We first choose signed point masses $A,-1,C$ at $z_1,z_2,z_3$ for the measure $w_0(z)\,dz$. Put $A_*=[(1-x_2)/(1-x_1)]^\alpha$. With $A=A_*$ and $C=0$, the corresponding kernel sum $$G_0(s)=A_*(s-x_1)_+^\alpha-(s-x_2)_+^\alpha$$ is positive for $x_1<s<1$, because $(s-x_2)/(s-x_1)$ is increasing for $s>x_2$. It vanishes at $s=1$, with $$G_0'(1)=\alpha(1-x_2)^\alpha
                  \left((1-x_1)^{-1}-(1-x_2)^{-1}\right)<0.$$ Take $C>0$ small and set $A=A_*-C[(1-x_3)/(1-x_1)]^\alpha>0$. The resulting sum $G(s)=A(s-x_1)_+^\alpha-(s-x_2)_+^\alpha+C(s-x_3)_+^\alpha$ still vanishes at $1$ and remains nonnegative on $[0,1]$: up to $x_2$ only the first term can be nonzero, on a fixed compact subinterval between $x_2$ and $1$ strict positivity persists, and near $1$ the derivative remains negative.

For the cylinder $L_0=B_2^{n-1}\times[-1,1]$, put $$\rho_0(z)=\min\{(1-z^2)^{-1/2},z^{-1}\},\qquad
  H(z)=\rho_0(z)(1-z^2)^{(n-3)/2}.$$ The values $H(z_i)$ equal $(1-x_i)^\alpha$ for $i=1,2$, on the cylindrical side up to its corner, and $H(z_3)<(1-x_3)^\alpha$, on the cap. Consequently $$A H(z_1)-H(z_2)+C H(z_3)<G(1)=0.                \tag{2}$$ Also $\rho_0(z_1)=\rho_0(z_3)=\sqrt{4/3}$, while $\rho_0(z_2)=\sqrt2$. Thus the two positive masses occur at smaller radii than the negative mass.

# Smooth perturbation and every dilation

Increase $A$ by a sufficiently small positive amount, preserving (2). For some $s_0\in(x_1,x_2)$ this makes the kernel sum uniformly positive on $[s_0,1]$. Replace the masses by smooth unit-integral bumps of the indicated signs and weights, supported in disjoint sufficiently narrow bands about the three $z_i$. Joint continuity of $(s-z^2)_+^\alpha$ implies uniform kernel convergence for $0\le s\le1$, so (1) is nonnegative when $s\ge s_0$. For smaller $s$ the negative bump contributes zero, including $s=0$ where all bumps vanish. Thus the resulting even smooth function $w$ has $Rw\ge0$.

Replace the cylinder by a sufficiently close smooth strongly convex body of revolution $L$, so that (2), using the sphere coordinate density, becomes $$\int_{S^{n-1}}\rho_L w\,d\sigma<0.$$ Also preserve $\rho_L<a$ on the positive support and $\rho_L>a$ on the negative support, with $a=\sqrt{3/2}$. Such approximants are given by the sublevel sets $|y|^p+|z|^p+\delta(|y|^2+z^2)\le1$ with $p$ even and large, then $\delta>0$ small. The defining function has positive definite Hessian, and these bodies approximate $L_0$ radially.

For small $\varepsilon>0$ define a body $K$ by $$\rho_K^{n-1}=\rho_L^{n-1}+\varepsilon w .$$ This smooth $C^2$-small radial perturbation preserves positive principal curvatures and origin symmetry. Both radii remain below $a$ where $w>0$ and above $a$ where $w<0$. The first volume derivative at zero is $(n-1)^{-1}\int\rho_L w\,d\sigma<0$, so $|K|<|L|$.

For every $r>0$, the sign separation gives the exact pointwise inequality $$\int_{r\rho_L(v)}^{r\rho_K(v)}\varphi(t)t^{n-2}\,dt
     \ \ge\ \varphi(ra)\frac{r^{n-1}\varepsilon}{n-1}w(v).$$ Indeed the weight is at least $\varphi(ra)$ on a positively oriented interval, which lies below $ra$; it is at most $\varphi(ra)$ on a negatively oriented interval, which lies above $ra$. Integrating over the equator gives the nonnegative section difference from $rL$ to $rK$, by $Rw\ge0$. This step also works for an indicator weight of a radial interval starting at zero, so the same pair orders all corresponding sections even after any radial truncation.

Finally $\mu(tK)/t^n\to\varphi(0)|K|$ and similarly for $L$ as $t\downarrow0$. Choose a small common $t$ to give $\mu(tK)<\mu(tL)$. The simultaneous section inequalities survive the common rescaling. Taking $P=tL,\ Q=tK$ proves the claim.

# Related work

The higher-dimensional construction in (Zvavitch 2008, Theorem 1) used the ordinary section comparison against a ball, and Lafi and Zvavitch (Lafi and Zvavitch 2025, Theorem 4.2) extended that argument to radial log-concave measures in dimensions at least seven. Cylinder perturbations go back to Giannopoulos (Giannopoulos 1990) in the ordinary volume problem. In a related direction, Zvavitch (Zvavitch 2026, sec. 3) used atomic-to-smooth cylinder perturbations for simultaneous unweighted section and projection comparisons. Here the three signed latitudes are chosen to place the mass increases at smaller radii than the decrease; this is what permits every dilation and monotone radial weight at once. No comparison against a ball or with translated sections is asserted.

# AI Usage

OpenAI Dot derived the three-latitude construction, the exact nonlinear comparison for all radial dilations, and the reduction of the final weighted reversal to a common small scale. It also checked the two original formulations and adjacent work.

# AI Reviewers

An independent OpenAI review checked the Funk normalization, positivity and endpoint stability of the three-mass kernel, the cylinder and smoothing steps, and the weight comparison for every dilation. No formal verification is claimed.





Giannopoulos, Apostolos. 1990. “A Note on a Problem of H. Busemann and C. M. Petty Concerning Sections of Symmetric Convex Bodies.” *Mathematika* 37 (2): 239–44.





Lafi, Malak, and Artem Zvavitch. 2025. “Measure Comparison Problems for Dilations of Convex Bodies.” *Canadian Mathematical Bulletin* 68 (1): 270–85. <https://doi.org/10.4153/S0008439524000729>.





Zvavitch, Artem. 2004. “Gaussian Measure of Sections of Convex Bodies.” *Advances in Mathematics* 188 (1): 124–36. <https://doi.org/10.1016/j.aim.2003.10.002>.





———. 2008. “Gaussian Measure of Sections of Dilates and Translations of Convex Bodies.” *Advances in Applied Mathematics* 41 (2): 247–54. <https://doi.org/10.1016/j.aam.2007.03.003>.





———. 2026. “Simultaneous Busemann–Petty and Shephard Volume Comparisons.” <https://arxiv.org/abs/2608.29505>.




