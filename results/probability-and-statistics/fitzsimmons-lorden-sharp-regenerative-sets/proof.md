# Sharpness of Lorden's Inequality for Regenerative Sets (2022)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Original question and scope

P. J. Fitzsimmons, [Monotonicity properties of regenerative sets and Lorden's inequality](https://doi.org/10.1007/978-981-19-4672-1_7), in *Dirichlet Forms and Related Topics*, Springer Proceedings in Mathematics & Statistics 394 (2022), pp. 109–117, asks after Corollary (30), printed p.116 / [author manuscript p.7](https://escholarship.org/content/qt683955tm/qt683955tm_noSplash_8f60a24ffeab0bc704d86008b9b961d9.pdf?t=sql9qx#page=7), whether the factor two can be improved in general. The paper's p.2 explicitly restricts the continuous setting to light and unstable regenerative sets (zero Lebesgue measure, points accumulating at zero); discrete renewal processes are excluded. The relevant factor two is stated in the Proposition on p.5. We answer this uniform-constant question in the strict continuous class.

Let $S=(S_s)_{s\ge0}$ be a strictly increasing driftless non-killed subordinator. Its closed range is $M=\overline{\{S_s:s\ge0\}}$, and $D_t=\inf\{u>t:u\in M\}$, $R_t=D_t-t$. Put $\mu=\int x\,\nu(dx)$, $v=\int x^2\,\nu(dx)$ for its Lévy measure $\nu$. For finite positive $\mu,v$, the limiting residual distribution has density $\nu((x,\infty))/\mu$ and mean $v/(2\mu)$, source Eq.24 by [Bertoin, van Harn and Steutel (1999)](https://doi.org/10.1016/S0167-7152(99)00043-7). The source Proposition proves $\mathbb E R_t\le2\mathbb E R_\infty$ for all $t>0$.

## Theorem
The factor two is optimal even for light, unstable regenerative sets whose underlying subordinator has a smooth positive Lévy density and all positive integer Lévy moments finite.

## Proof
For $0<\varepsilon<1/4$, take a smooth nonnegative probability density $b_\varepsilon$ supported on $[1,1+\varepsilon]$, and a rate-one compound Poisson process $C_s$ with jump sizes $J_\varepsilon$ of this law. Independently take a gamma subordinator $G_s$ of rate one and shape $\varepsilon s$ at time $s$; thus $\mathbb E G_s=\varepsilon s$. The sum $S_s=C_s+G_s$ has Lévy density


$$
b_\varepsilon(x)+\varepsilon e^{-x}/x,\qquad x>0.
$$


It is smooth and strictly positive, has infinite mass but finite $\int(1\wedge x)\nu(dx)$, and $S$ has zero drift, no killing. For each integer $k\ge1$ the gamma component contributes $\varepsilon\Gamma(k)$ to the kth Lévy moment. In particular


$$
\mu_\varepsilon=\mathbb E J_\varepsilon+\varepsilon,
 \qquad v_\varepsilon=\mathbb E J_\varepsilon^2+\varepsilon.
$$


Both tend to one.

Every gamma increment with rational endpoints and positive duration is positive almost surely; taking their joint event and using monotonicity proves strict increase at all real times. The compound Poisson component tends to infinity. By the standard regenerative range correspondence [Bertoin (1999), Theorem 2.1](https://doi.org/10.1007/978-3-540-48115-7_1), its closed range $M$ is regenerative. Its disjoint open jump gaps before any positive time $s$ have total length $\sum_{u\le s}\Delta S_u=S_s$, since the drift is zero. Thus their complement in $[0,S_s]$, which contains the closed range there, is null. Taking $s\to\infty$ through integers shows that $M$ is light. Each value $S_s$ is approached by distinct later values by strict increase and right continuity, so the closure is perfect (an isolated point of the closure would itself have to be a range value). In particular it accumulates at zero and is unstable. The independent gamma component has a density at each positive time, so the increment laws are nonarithmetic. Any normalization of the local time multiplies $\nu$ by a positive constant without affecting $v/\mu$.

Let $T$ be the first jump of the compound Poisson component, exponential of mean one and independent of $G$. Then $\mathbb E G_T=\varepsilon\mathbb E T=\varepsilon$. At the level $t_\varepsilon=\sqrt{\varepsilon}$,


$$
\mathbb P(G_T<t_\varepsilon)\ge1-\sqrt{\varepsilon}.
$$


On this event $S_{T-}\le G_T<t_\varepsilon<1\le S_T$, and before $T$ the process equals the gamma component. Thus $t_\varepsilon$ lies in a genuine open gap of $M$ and $D_{t_\varepsilon}=S_T$, so $R_{t_\varepsilon}\ge1-\sqrt{\varepsilon}$. On the complementary event the residual is nonnegative. It follows that


$$
\mathbb E R_{t_\varepsilon}\ge(1-\sqrt{\varepsilon})^2,\qquad
 \frac{\mathbb E R_{t_\varepsilon}}{\mathbb E R_\infty}
 \ge \frac{2\mu_\varepsilon}{v_\varepsilon}(1-\sqrt{\varepsilon})^2\to2.
$$


The source upper bound proves equality of the supremum of this ratio over the class and levels with two. Spatial dilation can send $t_\varepsilon$ to any fixed positive level and preserves the ratio. No attainment for an individual fixed law is asserted.

## Relation to prior work

The discrete upper bound of [Lorden (1970)](https://doi.org/10.1214/aoms/1177697092) and alternative proof of [Carlsson–Nerman (1986)](https://doi.org/10.2307/1427260) are classical; discrete sharpness by increments supported near one is elementary and not claimed here. The present construction places that first-jump mechanism in the continuous infinite-activity class. The limiting residual law itself is due to Bertoin–van Harn–Steutel. [Frenk (2024), Theorem 3.2 Eq.47](https://doi.org/10.22059/aie.2024.373015.1891) gives the upper-bound extension for increasing Lévy processes. [Foucart–Yuan (2025)](https://doi.org/10.3150/24-BEJ1770), [arXiv:2302.03082v5 p.7](https://arxiv.org/pdf/2302.03082v5#page=7), cites Fitzsimmons on infinitely divisible regenerative-set intersections, a separate topic. The paper's §4 questions are not claimed. Source indexed author text and published locator verified, direct original binary unavailable.

## AI Usage
OpenAI Dot developed the construction and proof, searched related literature and prepared this note.

## AI Reviewers
Two separate OpenAI Dot researchers independently checked the original question, mathematical proof and available related literature; the second review was blind to the first. No human or Lean review is claimed.
