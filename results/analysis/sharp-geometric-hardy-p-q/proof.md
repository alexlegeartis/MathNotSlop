> Paraphrased original question: Find the optimal constant in inequality (27) of the 2023 source for 0\<p\<q, for its balanced power weights (28). The $\beta_i$=1 specialization is Open Question 1 in the 2022 source.

> Source: [original question](https://files.ele-math.com/articles/mia-26-54.pdf#page=13).


# Sharp constant

Write $d$ for the dimension, $0<p<q<\infty$, $r=q/p>1$, $a=1/(r-1)$, $\beta_i>0$, $\gamma_i,\eta_i>-1$, and $D=\prod_i(0,b_i)$ with $0<b_i\le\infty$. Suppose the source balance holds: $$\frac{1+\eta_i}{q}=\frac{1+\gamma_i}{p}.$$ Define $G_\beta f(x)=\exp(\mathbb E\log f(x_1e^{-S_1},\ldots,x_de^{-S_d}))$, with independent $S_i$ of exponential rate $\beta_i$. The sharp constant $C$ in $$\left(\int_D (G_\beta f)^q\prod_i x_i^{\eta_i}\,dx\right)^{1/q}
 \le C\left(\int_D f^p\prod_i x_i^{\gamma_i}\,dx\right)^{1/p}$$ is $$\boxed{C=\exp\left(\sum_i\frac{1+\gamma_i}{p\beta_i}\right)
 J_r^{d/q}\prod_i\beta_i^{1/p-1/q}},\qquad
 J_r=e^{-r}(r-1)^{r-2}\Gamma(a)^{1-r}.$$ We work under the balance specified in the original question. No necessity of this balance is asserted on finite rectangles: increasing an output weight exponent from its balanced value is bounded there by simple comparison.

# One-dimensional calibration

For $K_\beta g(t)=\int_0^\infty \beta e^{-\beta s}g(t-s)\,ds$ we prove $\int_\mathbb R e^{r K_1\log h}\,dt\le J_r(\int h)^r$ with equality for an explicit positive density. Normalize $\int h=1$ and first assume $h$ is bounded below by a positive multiple of a Gaussian. Then $y=K_1\log h$ is finite and locally absolutely continuous with $y'=\log h-y$ almost everywhere. Jensen gives $e^y\le K_1 h$, which is bounded and tends to zero at both ends (the exponential kernel is bounded and its translate tends to zero at both ends, so split the source integral into compact mass and arbitrarily small $L^1$ tail). Thus $y\to-\infty$ and a maximum $m$ is attained at $t_0$.

For $v\le m$, the equation $$e^u(1-u)=e^{(r-1)(v-m)}$$ has branches $u_+(v)\in[0,1)$ and $u_-(v)\le0$, coalescing at $v=m$, as follows by differentiating $e^u(1-u)$. The tangent inequality for the exponential gives $$e^w\ge e^{(r-1)(v-m)}+e^{u_\pm(v)}w$$ for every real $w$. Put $v=y$, $w=y'$. Since $h=e^{y+y'}$, use the plus branch on $t<t_0$ and minus on $t>t_0$. Integrate on finite intervals, using the absolutely continuous chain rule for the primitive of $e^v e^{u_\pm(v)}$. The endpoint limits are valid since $e^{u_\pm}\le e$. With $z=e^m$ this yields $$1\ge z^{-(r-1)}\int e^{ry}\,dt+c_r z,\quad
 c_r=\int_{-\infty}^0e^v(e^{U_+(v)}-e^{U_-(v)})\,dv>0,$$ where $U_\pm$ solve the same branch equation with $m=0$. Hence $$\int e^{ry}\,dt\le z^{r-1}(1-c_rz)\le
 \frac1r\left(\frac{r-1}{rc_r}\right)^{r-1}.$$ No monotonicity of $y$ was assumed. For general positive integrable $h$, add $\delta$ times a Gaussian, apply the homogeneous estimate and let $\delta\downarrow0$ using Fatou. The logarithmic averages converge (possibly to $-\infty$) by monotone convergence after subtracting their integrable positive parts.

For $B>0$ put $$h_*(t)=A\exp(t-Be^{(r-1)t}),\qquad
 A=(r-1)B^a/\Gamma(a).$$ Gamma integration normalizes this to total mass one. Direct convolution gives $$y_*=\log A+t-1-(B/r)e^{(r-1)t},\qquad
 u=y_*'=1-\frac{B}{r}(r-1)e^{(r-1)t}.$$ Here $u$ decreases from $1$ to $-\infty$, passing through zero at the maximum $m_*$. The identity $(r-1)(y_*-m_*)=\log(1-u)+u$ shows equality in both branch tangents. Moreover $$\int e^{r y_*}=A^r e^{-r}B^{-ra}\Gamma(ra)/(r-1)=J_r,
 \qquad
 z_*=e^{m_*}=A\left(\frac{r}{B(r-1)}\right)^a e^{-ra}.$$ Since $ra=a+1$, $J_r/z_*^{r-1}=1/r$, so equality in the integrated bound gives $c_rz_*=(r-1)/r$. This is precisely the maximizing value of $z$. The sharp norm constant for $K_\beta$ is $J_r\beta^{r-1}$ by scaling $h_\beta(t)=\beta h(\beta t)$.

# Products and weights

Let $M_i h=\exp(K_{\beta_i}\log h)$ act in coordinate $i$ only. For a positive function $h(x,s)$ with $H(s)=\int h(x,s)\,dx$, Jensen applied to $h/H$ under the exponential probability kernel gives $$\int M_i h(x,t)\,dx \le M_iH(t).$$ Indeed $\int\exp(\mathbb E\log(h/H))\,dx\le\int\mathbb E(h/H)\,dx=1$. Tonelli and positive approximations handle exceptional sections and extended logarithms. Applying the one-dimensional estimate successively and moving geometric means through integration by this inequality gives $$\int_{\mathbb R^d}(M_1\cdots M_d h)^r\le
 J_r^d\prod_i\beta_i^{r-1}(\int_{\mathbb R^d}h)^r.$$ Products of scaled $h_*$ attain equality. Now substitute $x_i=e^{t_i}$ and $h(t)=f(e^t)^p\exp(\sum_i(1+\gamma_i)t_i)$. Using $\mathbb ES_i=1/\beta_i$ and balance cancels the output linear exponent, leaving the stated $C$. On truncated log boxes extend $h$ outside by arbitrarily small integrable positive tails; the past-only kernel leaves all interior outputs unchanged. Translate the product extremizer far left in every finite coordinate and restrict to the box; the numerator and denominator ratios converge to the whole-space equality. This proves sharpness for every permitted endpoint.

# Related Work: the classical Bliss inequality

The one-dimensional sharp constant can also be recovered from the classical arithmetic Bliss inequality (Bliss 1930), rather than a new arithmetic Hardy theorem. For $P>1$, $Q=rP$, $P'=P/(P-1)$, and $\mu=aQ$, the sharp $L^P(dt)\to L^Q(dt)$ norm $D_{P,Q}$ of $K_1$ satisfies $$D_{P,Q}^{Q}=\left(\frac{P-1}{P}\right)^{Q/P'+1}\frac{P'}{Q}
 \left(\frac{(r-1)\Gamma(\mu)}{\Gamma(a)\Gamma(\mu-a)}\right)^{r-1}.$$ This follows from the Bliss integral formula after logarithmic/radial variables; $\Gamma(\mu)/\Gamma(\mu-a)\sim\mu^a$ gives $D_{P,rP}^{rP}\to J_r$. Applying the arithmetic bound to $h^{1/P}$ and taking the geometric mean limit gives the same upper estimate by Fatou, while $h_*$ gives the lower. The calibration proof above is independent of that sharp arithmetic formula. The 2022 and 2023 geometric questions, and the 2024 thesis discussion, explicitly concern the non-diagonal geometric sharp constant; the arithmetic result is classical.

# Ball means on homogeneous groups

The same one-dimensional constant also sharpens Example 3.3 of Ruzhansky--Yimer (Ruzhansky and Yimer 2025). For a homogeneous group let $v=|B(0,|x|)|$. Polar Haar integration disintegrates as $dv$ times normalized angular measure. Replacing $f$ by its angular geometric mean $F(v)$ leaves output ball geometric means unchanged and does not increase the input $p$th-power norm by Jensen. The radial operator is exactly the one-dimensional $G_\beta$, and radial extremizers give equality. Thus the same formula with $d=1$, $\gamma=b$ applies for balanced volume weights $v^a,v^b$, even real weight exponents on the whole group. This consequence is not counted as an additional posed question.

# AI Usage {#ai-usage .unnumbered}

Mathematical research led by OpenAI Dot; no human or Lean certification claimed. Independent AI mathematical review and independent alternative Bliss-limit derivation completed. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent root and sibling mathematical audit PASS; all original hypotheses, global tangent bound, extremizer and tensorization checked. Full main README, LTS solved corpus, Eve, Evidence Press, ProbXiv and modern literature checked; 2025 homogeneous-group result only sharp diagonal constants. Classical Bliss theorem credited. No absolute novelty guarantee.


# References

Bliss, Gilbert Ames. 1930. "An integral inequality." *Journal of the London Mathematical Society* s1-5 (1): 40--46. <https://doi.org/10.1112/jlms/s1-5.1.40>.

Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.

Ruzhansky, Michael, and Markos Fisseha Yimer. 2025. "Levin--Cochran--Lee inequalities and best constants on homogeneous groups." <https://arxiv.org/abs/2501.04433>.
