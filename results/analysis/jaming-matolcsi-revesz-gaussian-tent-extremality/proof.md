# Proof

# Statement

Write $\gamma_a(x)=e^{-\pi a x^2}$, $a>0$, and consider $$K=\mathop{\ast}_{j=1}^m(\mathbf1_{[-b_j/2,b_j/2]}\ast\mathbf1_{[-b_j/2,b_j/2]}),
 \qquad b_j>0,\quad m\ge1.$$ Let $\mathcal C$ be the cone of continuous nonnegative positive definite functions on $\mathbb R$ (necessarily even).

::: theorem
For all $a,b>0$, $F=K\ast\gamma_a$ is extreme in $\mathcal C$, but $h=\gamma_b F$ is not.
:::

Question 3 of [@jmr] is the case $m=b_1=a=b=1$.

# Convolution is extreme

Use the Fourier convention $\widehat F(z)=\int F(t)e^{-2\pi izt}dt$. Put $R=\sum b_j$. The nonnegative $K$ has support $[-R,R]$ and is positive on its interior. Directly $$\widehat F(z)=a^{-1/2}e^{-\pi z^2/a}
       \prod_{j=1}^m\left(\frac{\sin(\pi b_jz)}{\pi z}\right)^2 .$$ The formula shows $F\in\mathcal C$. For $G,F-G\in\mathcal C$, $0\le G\le F$ gives Gaussian tail control and an entire $\widehat G$; positivity gives $0\le\widehat G\le\widehat F$ on the real line. At a real zero of $\widehat F$ of multiplicity $2k$, the real-axis inequality forces a zero of at least order $2k$ of $\widehat G$. All zeros of $\widehat F$ are real. Hence $H=\widehat G/\widehat F$ is entire and $0\le H\le1$ on the real line.

For $z=x+iy$, positivity and the compact support of $K$ imply $$|\widehat G(z)|\le \int F(t)e^{2\pi yt}dt
 \le C e^{\pi y^2/a+2\pi R|y|}.$$ On $|y|\ge\eta>0$ the lower bound $|\sin(\pi b_jz)|\ge c_\eta e^{\pi b_j|y|}$ gives $|H(z)|\le C(1+|z|)^{2m}e^{\pi x^2/a}$. Inside the strip use vertical lines of bounded spacing uniformly separated from the finitely many lattices $b_j^{-1}\mathbb Z$. These exist by bounding the combined measure of small lattice neighborhoods in each fixed-length interval by less than half its length. The same bound holds on these lines with adjusted constant. Apply the maximum principle to rectangles between neighboring lines and horizontal sides $y=\pm\eta$. Thus globally $$|H(z)|\le C(1+|z|)^{2m}\exp(C'(1+x^2)).$$

In the upper right quadrant set $J(z)=H(z)/(1+z)^{2m}$. Then $|J(z)|\le C_1e^{C_2x^2}$ and $|J(x)|\le1$ on the nonnegative real axis. For each $\epsilon>0$ choose small $\delta\in(0,\pi/4)$ such that $C_2\sin^2\delta\le\epsilon\sin(2\delta)$, with $\delta\to0$ as $\epsilon\downarrow0$. On the sector $0\le\arg z\le\pi/2-\delta$, $J(z)e^{i\epsilon z^2}$ has boundary bound $\max(1,C_1)$ and order at most two, strictly subcritical. Phragmén--Lindelöf gives the same interior bound. Sending $\epsilon\downarrow0$ bounds $J$ in the quadrant (and on its imaginary boundary by continuity). Since $H$ is even and of real type, the polynomial growth bound extends to all quadrants. Thus $H$ is a polynomial, constant because bounded on the real axis. Fourier injectivity proves extremality.

# Product is not extreme

For $h=\gamma_bF$, completing the square gives a positive constant $c$ with $$\widehat h(\xi)=c e^{-\pi\xi^2/(a+b)}
 \int e^{-\pi(a+b)(u-a\xi/(a+b))^2/(ab)}
 \prod_{j=1}^m\left(\frac{\sin(\pi b_ju)}{\pi u}\right)^2du .$$ In every fixed-length interval around $a\xi/(a+b)$, a subset of uniformly positive measure stays a fixed distance from all zero lattices, by the preceding counting argument. On that set the Gaussian integrand factor is bounded below, and the squared product is bounded below by a constant times $(1+|\xi|)^{-2m}$. Hence $$\widehat h(\xi)\ge c_1(1+|\xi|)^{-2m}e^{-\pi\xi^2/(a+b)} .$$ For any $0<r<R$, integrating the physical convolution over a compact subinterval of $(r,R)$ where $K>0$ gives $h(x)\ge c_2 e^{-\pi(a+b)x^2+2\pi ar|x|}$, using evenness for negative $x$.

Choose an even nonnegative nonzero smooth bump $\psi$ supported in $[-s,s]$ with $0<s<ar/(a+b)$, and let $P=\psi\ast\gamma_{a+b}$. The physical bound $|P(x)|\le C e^{-\pi(a+b)x^2+2\pi(a+b)s|x|}$ shows $P/h$ is bounded and tends to zero at infinity. Further, $\widehat P=c_3 e^{-\pi\xi^2/(a+b)}\widehat\psi(\xi)$, so rapid Fourier decay of $\psi$ and the lower bound for $\widehat h$ imply $|\widehat P|/\widehat h$ is bounded. Therefore $h\pm\epsilon P$ and their Fourier transforms are nonnegative for sufficiently small $\epsilon>0$, and they are in $\mathcal C$ by Bochner's theorem. Their nontrivial average is $h$, but $P$ is not proportional to $h$. It is not extreme.

#### Scope and prior.

Individual tent and Gaussian extremality are prior. This answers both parts of Question 3, not Borisov's broader classification of strictly positive extrema.

#### AI Usage.

OpenAI Dot derived the entire quotient analysis and Fourier-dominated perturbation.

#### AI Reviewers.

Independent review checked the original question and entire proof.
