# Limit expansiveness and shadowing do not imply topological stability (2025)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

There is a bi-asymptotically expansive homeomorphism of a compact metric space with the two-sided shadowing property that is not topologically stable. This refutes Nguyen's Question 1.2 about the weaker hypothesis of limit expansiveness. The construction uses two symbolic cores and wandering layers with a compact open projection whose circle fibers have different winding degrees. Uniform openness gives individual shadows, but certain arbitrarily small perturbations force any close semiconjugacy to lift a degree-one map through the degree-two circle covering.

## Original question

Let $(X,d)$ be compact metric and $F:X\to X$ a homeomorphism. Shadowing means that for every $\epsilon>0$ some $\delta>0$ ensures that every sequence $(x_i)_{i\in\mathbb Z}$ with $d(Fx_i,x_{i+1})<\delta$ is traced by a point $x$ with $d(F^ix,x_i)<\epsilon$ for all $i$. Topological stability asks that for every $\epsilon>0$ some $\delta>0$ ensures that each homeomorphism $G$ with $\sup_xd(Gx,Fx)<\delta$ admits a continuous $H:X\to X$ with $FH=HG$ and $\sup_xd(Hx,x)<\epsilon$. Walters' theorem establishes stability under expansivity and shadowing ([Walters (1978)](https://doi.org/10.1007/BFb0101795)).

Nguyen ([Nguyen (2025)](https://www.sciencedirect.com/science/article/abs/pii/S0022247X25001167)) obtains stability on the nonwandering set of a limit expansive homeomorphism with shadowing, and asks about the entire space.

> Suppose a homeomorphism f is limit expansive and has the shadowing property. Is f topologically stable?
>
> — [Nguyen, Question 1.2, Introduction (2025)](https://www.sciencedirect.com/science/article/abs/pii/S0022247X25001167)

The original publisher-indexed introduction explicitly describes limit expansiveness as weaker than bi-asymptotic expansiveness. Although its displayed Definition 1.1 is unavailable, the exact condition is corroborated by Prajapati and Das ([Prajapati–Das (2026)](https://arxiv.org/abs/2612.42010v1)), p. 2, citing Nguyen: orbits uniformly close for all integer times must be asymptotic in both directions. We prove the stronger condition, with the asymptotic conclusion separately for each half-orbit.

## Result and proof

**Theorem.** There is a homeomorphism $F$ of a compact metric space $(X,d)$ with shadowing and a constant $c>0$ such that
$$
\begin{aligned}
d(F^i x,F^i x')\le c\quad(\forall i\ge0)
&\implies d(F^i x,F^i x')\to0 &&(i\to+\infty),\\
d(F^i x,F^i x')\le c\quad(\forall i\le0)
&\implies d(F^i x,F^i x')\to0 &&(i\to-\infty).
\end{aligned}
$$
Nevertheless there are homeomorphisms $G_m\to F$ uniformly, with $G_m^{-1}\to F^{-1}$ uniformly, and a fixed $\epsilon_0>0$ such that no continuous $H:X\to X$ with $FH=HG_m$ satisfies $\sup_{x\in X}d(Hx,x)\le\epsilon_0$.

### A compact open projection with varying circle degrees

Let $Y=\{0,1\}^{\mathbb Z}$, $(Sy)_j=y_{j+1}$, and
$$
d_Y(y,y')=\sum_{j\in\mathbb Z}2^{-|j|-2}|y_j-y_j'|.
$$
A disagreement at coordinate zero costs $1/4$. Put $\mathbb T=\{u\in\mathbb C:|u|=1\}$, and norm $\mathbb C^2$ by $\|(u,v)\|=\max(|u|,|v|)$. For $m\ge1$ define the pairwise disjoint clopen cylinders $D_m$ and their clopen halves
$$
\begin{aligned}
D_m&=\{y:y_1=\cdots=y_{2m}=0,\ y_{2m+1}=1\},\\
P_m&=D_m\cap\{y:y_{2m+2}=0\},\\
Q_m&=D_m\cap\{y:y_{2m+2}=1\},\qquad e_m=(m+1)^{-1}.
\end{aligned}
$$
Define circles of points of norm 1 by
$$
C_y=
\begin{cases}
\{(u,e_m u):u\in\mathbb T\},&y\in P_m,\\
\{(u^2,e_m u):u\in\mathbb T\},&y\in Q_m,\\
\{(u,0):u\in\mathbb T\},&y\notin\bigcup_m D_m.
\end{cases}
$$
Each parameterization is an embedding (on $D_m$ the second component recovers $u$). The family $C_y$ is Hausdorff-continuous. It is locally constant on each $P_m,Q_m$; a sequence converging outside $\bigcup_mD_m$ can enter the $D_m$ only with indices tending to infinity. Both circles for index $m$ have Hausdorff distance at most $e_m$ from $\mathbb T\times\{0\}$, since their first-coordinate projections are onto $\mathbb T$.

Set $K=\{(y,z):y\in Y,\ z\in C_y\}$ with the product maximum metric $d_K$. It is closed in the compact product of $Y$ and the closed unit polydisc. Its projection $p:K\to Y$ is surjective and open: a product neighborhood of $(y,z)$ meets all sufficiently nearby fibers by Hausdorff continuity. In particular, for every $a>0$ there is $b>0$ such that if $d_Y(p(k),y')<b$, there exists $k'\in p^{-1}(y')$ with $d_K(k,k')<a$. Otherwise, by compactness, counterexamples $k_j\to k$ and $y'_j\to p(k)$ have lifts in the $a/2$-ball about $k$ for large $j$, by openness, contradicting the original failure.

Let $\tau_m:Y\to Y$ flip bit $2m+2$ on $D_m$ and act identically elsewhere. This involution lifts to a homeomorphic involution $T_m:K\to K$: send $(y,(u,e_m u))$ on $P_m$ to $(\tau_m y,(u^2,e_m u))$, act by the inverse rule on $Q_m$, and act identically elsewhere. The three domains are clopen and the second component recovers $u$.

### The phase space and bi-asymptotic expansiveness

For $n\in\mathbb Z$ put $r_n=n/(1+|n|)$ and $a_n=(1+|n|)^{-1}$, and define
$$
\begin{aligned}
\Phi_n(y,z)&=(r_n,S^n y,a_n z),\\
X&=\bigcup_{n\in\mathbb Z}\Phi_n(K)
  \ \cup\ (\{-1,1\}\times Y\times\{0\}).
\end{aligned}
$$
The metric on $X$ is
$$
d((r,b,w),(r',b',w'))=\max(|r-r'|,d_Y(b,b'),\|w-w'\|).
$$
Each layer $L_n=\Phi_n(K)$ is clopen because the distinct heights $r_n$ are isolated in $R=\{r_n:n\in\mathbb Z\}\cup\{-1,1\}$; each $\Phi_n$ is a homeomorphism onto $L_n$. Call the two remaining copies of $Y$ the cores. Compactness follows by taking a subsequence in one layer or core, or with layer index tending to an infinity: in the latter case the heights approach the corresponding endpoint, third coordinates tend uniformly to zero, and middle coordinates have a limit subsequence in $Y$.

Define
$$
F\Phi_n(k)=\Phi_{n+1}(k),\qquad
F(\pm1,b,0)=(\pm1,Sb,0).
$$
The inverse has the corresponding $n-1,S^{-1}$ rules. Both maps are continuous on clopen layers and at the cores, since $r_{n\pm1}$ approaches the corresponding endpoint, $a_{n\pm1}\to0$ and the middle coordinate is transformed by $S$ or $S^{-1}$. Thus $F$ is a homeomorphism.

Write $b:X\to Y$ for the middle-coordinate projection, which is 1-Lipschitz and satisfies $bF=Sb$. If $d(F^ix,F^ix')\le1/8$ for all $i\ge0$, the zero symbols of $S^ib(x)$ and $S^ib(x')$ agree for all these $i$. Thus their original nonnegative coordinates agree. Under forward shifts, remaining disagreements move to coordinates less than $-i$ and their total metric weight tends to zero. The heights converge to the same endpoint (distinct endpoints would give distance tending to 2), and third coordinates converge to zero. Hence the full distance tends to zero. The inverse argument uses agreement at nonpositive coordinates, proving bi-asymptotic expansiveness with $c=1/8$.

Every $L_n$ is wandering since $F^i(L_n)=L_{n+i}$ for $i\ne0$. All points in both cores are nonwandering because periodic sequences are dense in the full shift. Thus the nonwandering set $\Omega(F)$ is exactly the two cores and the restriction to it is expansive.

### Shadowing

First, given $\eta>0$, choose $J$ with $\sum_{|j|>J}2^{-|j|-2}<\eta$. In a $\delta$-pseudo-orbit $(b_i)$ of $S$ with $\delta<2^{-J-2}$, $(b_{i+1})_j=(b_i)_{j+1}$ for $|j|\le J$. Defining $y_i=(b_i)_0$ for every $i\in\mathbb Z$, repeated use of these identities forwards and backwards gives $(b_i)_j=y_{i+j}$ for $|j|\le J$. Thus $d_Y(S^iy,b_i)<\eta$ for every $i$.

Given $\epsilon>0$ (reduce to $\epsilon<1/8$), choose $M\ge1$ with $2/(M+1)<\epsilon/3$. For $|n|>M$, the heights of $L_n$ are within $\epsilon/3$ of the corresponding endpoint and third coordinates have norm less than $\epsilon/3$. Two points in the same tail region, including its core, are therefore within $\epsilon$ whenever their middle coordinates are within $\epsilon$.

Partition $R$ into the singleton heights $r_{-M},\ldots,r_M$ and the two clopen tail sets
$$
\begin{aligned}
R_-&=\{-1\}\cup\{r_n:n\le-M-1\},\\
R_+&=\{1\}\cup\{r_n:n\ge M+1\}.
\end{aligned}
$$
Take $\delta$ smaller than the minimum mutual distance between these finitely many partition pieces. As $F$ advances each height one step and fixes the endpoints, a $\delta$-pseudo-orbit can pass only from $R_-$ into itself or height $r_{-M}$, then through the central heights in order, and from height $r_M$ into $R_+$, where it stays. A bi-infinite pseudo-orbit without a central level lies wholly in one tail; one with a central level passes every central level exactly once, in consecutive order, with negative tail before and positive tail after.

Choose $\rho>0$ such that $d_K(k,k')<\rho$ implies $d(\Phi_n(k),\Phi_n(k'))<\epsilon$ for all $|n|\le M$, using uniform continuity of the finitely many charts. Put $a=\rho/3$. Apply the uniform lifting property at radius $a$ to choose $b_0>0$. Choose $\eta<\min(b_0,\epsilon)$ and reduce $\delta$ to give the shift shadowing estimate at tolerance $\eta$. Shrink $\delta$ further so that for $-M\le n<M$,
$$
d(\Phi_{n+1}(k),\Phi_{n+1}(k'))<\delta
\;\Longrightarrow\;
d_K(k,k')<\frac{a}{2M+1}.
$$
This uses uniform continuity of the finitely many inverse charts.

Consider a two-sided $\delta$-pseudo-orbit $(x_i)$ of $F$. Its projection $(b(x_i))$ is a $\delta$-pseudo-orbit of $S$, so take $y$ with $d_Y(S^iy,b(x_i))<\eta$ for all $i$. If $(x_i)$ stays in one tail of sign $s$, the core point $(s,y,0)$ shadows it to accuracy $\epsilon$.

Otherwise let $i_0$ be the unique time in $L_0$. Write $x_{i_0+n}=\Phi_n(k_n)$ for $|n|\le M$. Consecutive parameters satisfy the inverse-chart estimate by the pseudo-orbit inequality; telescoping gives $d_K(k_n,k_0)<a$. Since $b(x_{i_0})=p(k_0)$ and $d_Y(S^{i_0}y,p(k_0))<\eta<b_0$, the uniform lifting property supplies $k$ with $p(k)=S^{i_0}y$ and $d_K(k,k_0)<a$. Thus $d_K(k,k_n)<2a<\rho$.

The point $x=F^{-i_0}\Phi_0(k)$ has orbit value $\Phi_n(k)$ at time $i_0+n$, within $\epsilon$ of $x_{i_0+n}$ for $|n|\le M$. At every remaining time $i$, both orbit points are in the same one of the tails and the middle coordinate of $F^ix$ is $S^iy$, within $\eta<\epsilon$ of $b(x_i)$. Thus $x$ traces the whole pseudo-orbit. The proof covers $\le\delta$ by choosing $\delta$ strictly below every bound. Forward shadowing follows by extending a forward pseudo-orbit backwards with the exact past of its first point.

### Small perturbations and the degree obstruction

Define $G_m$ by changing only the transition out of $L_m$:
$$
G_m\Phi_m(k)=\Phi_{m+1}(T_mk);
$$
elsewhere set $G_m=F$. The layer is clopen and $T_m$ is a homeomorphic involution, so $G_m$ is a homeomorphism, with inverse changed only on $L_{m+1}$. At any point of $L_m$, the two images under $G_m,F$ have equal heights, middle coordinates differing at most in bit $2m+2-(m+1)=m+1$, and third-coordinate distance at most $2a_{m+1}$. Therefore
$$
\sup_{x\in X}d(G_mx,Fx)\le
\max(2^{-m-3},2a_{m+1})\longrightarrow0.
$$
For the inverse maps the changed layer is $L_{m+1}$, the differing bit is $m+2$ and the third-coordinate distance is at most $2a_m$. Thus the inverses also converge uniformly.

Fix $\epsilon_0=1/8$ and suppose a continuous $H$ satisfies $FH=HG_m$ and $\sup_x d(Hx,x)\le\epsilon_0$. Choose $y^0\in P_m$ and $y^1=\tau_m y^0\in Q_m$. The circle
$$
A=\{\Phi_0(y^0,(u,e_m u)):u\in\mathbb T\}
$$
is mapped into $L_0$ because height $r_0=0$ has distance at least $1/2$ from every other height. For $x\in A$ write $H(x)=\Phi_0(y',z')$.

The relation implies $F^iH(x)=HG_m^i(x)$ for every integer $i$, also negative integers because $F,G_m$ are invertible. Hence $b(F^iH(x))$ and $b(G_m^i(x))$ have the same zero symbol ($\epsilon_0<1/4$). At time $i$ the $G_m$-orbit through $A$ has layer index $i$ and parameter $y^0$ for $i\le m$, $y^1$ for $i\ge m+1$. Its middle-coordinate zero symbol is $y^1_i$ in both cases, since the two parameters differ only in bit $2m+2>m$. On the other hand, the zero symbol of $b(F^iH(x))$ is $y'_i$. It follows that $y'=y^1$ for every $x\in A$, so $H(A)$ lies in the prescribed circle
$$
B=\{\Phi_0(y^1,(v^2,e_m v)):v\in\mathbb T\}.
$$
Using the parameterization of $A$ by $u$ and recovering $v$ on $B$ from its second complex component yields a continuous $h:\mathbb T\to\mathbb T$ with
$$
H(\Phi_0(y^0,(u,e_m u)))=
\Phi_0(y^1,(h(u)^2,e_mh(u))).
$$
Since $a_0=1$, the closeness condition gives $|h(u)^2-u|\le\epsilon_0<2$ for all $u$. The map $u\mapsto h(u)^2$ is homotopic to the identity by normalized straight-line interpolation of the two unit vectors, which are never antipodal. It has degree 1. But it is also the composite of $h$ with the degree-2 circle covering, and therefore has degree $2\deg(h)$, an even integer. Contradiction. The fixed $\epsilon_0$ and arbitrarily small perturbations $G_m$ prove failure of topological stability.

## Related Work

Walters' theorem ([Walters (1978)](https://doi.org/10.1007/BFb0101795)) requires expansivity. Lee, Morales and Villavicencio ([Lee–Morales–Villavicencio (2022)](https://doi.org/10.1016/j.jmaa.2021.125729)) introduced asymptotic and bi-asymptotic expansivity; Rego ([Rego (2025)](https://doi.org/10.1016/j.jmaa.2024.128879)), Introduction and Section 2, uses the one-sided formula and its inverse-map counterpart and proves limit-shadowing results. Le, Lee and Nguyen ([Le–Lee–Nguyen (2020)](https://apcz.umk.pl/TMNA/article/view/TMNA.2019.119)) consider mild expansivity and mild topological stability. Yano's circle counterexample to stability under mere shadowing ([Yano (1980)](https://doi.org/10.1017/S0027763000018997)), Theorem 2, has arbitrarily close distinct fixed points (see the formula reproduced in ([Dong–Kim–Yin (2018)](https://www.acadsol.eu/dsa/articles/27/1/10.pdf)), PDF p. 7), so it fails limit expansiveness. The odometer examples of Kawaguchi ([Kawaguchi (2019)](https://arxiv.org/abs/1805.10098v1)), Corollary 1.1, likewise fail limit expansivity.

Artigue, Carvalho, Cordeiro and Vieitez ([Artigue–Carvalho–Cordeiro–Vieitez (2020)](https://arxiv.org/abs/1902.07578v1)), Proposition 4.2 (arXiv p. 13), establish asymptotic behavior in local stable and unstable sets when the nonwandering set is expansive. Their Theorem 4.1 (pp. 13–14) gives $L$-shadowing from expansive nonwandering set and shadowing; the proof of Theorem 4.3 (p. 14) uses uniform lifting for open projections of compact spaces. Neither bi-asymptotic expansivity nor open lifting is claimed as new here. Our additional step is varying the circle projection degree and forcing an impossible continuous lift by a small perturbation. Artigue ([Artigue (2025)](https://arxiv.org/abs/2504.00171v1)), Section 6.2, Proposition 6.11, obtains stability from a continuous shift-invariant shadowing map, a coherent choice stronger than individual shadowing.

Nguyen's Theorem 1.3 concerns stability on the nonwandering set, Theorems 1.4 and 1.5 the circle and linear operators. Our example is compatible with all three. Subsequent work by Dong, Lee and Morales ([Dong–Lee–Morales (2026)](https://doi.org/10.1007/s12346-026-01604-y)), 2026, proves $L$-shadowing and improves the nonwandering spectral decomposition according to its accessible primary abstract; these conclusions differ from global stability (and $L$-shadowing follows here from ([Artigue–Carvalho–Cordeiro–Vieitez (2020)](https://arxiv.org/abs/1902.07578v1)), Theorem 4.1). Related $L$-shadowing and induced hyperspace dynamics are studied by Antunes, Carvalho and Cordeiro ([Antunes–Carvalho–Cordeiro (2026)](https://arxiv.org/abs/2512.08677v2)), Proposition 3.7 and Remark 3.11 in the December 2026 revision. The recent results of Dragičević and Pituk ([Dragičević–Pituk (2026)](https://arxiv.org/abs/2610.08426v2)) and Le and Vu ([Le–Vu (2026)](https://doi.org/10.1515/jaa-2025-0072)) concern linear systems. The 2026 monograph ([Lee–Morales–Nguyen (2026)](https://doi.org/10.1007/978-981-95-6390-6_4)), Chapter 4, covers measures according to its primary abstract.

The exact original question and the stated implication from bi-asymptotic expansivity are available in Nguyen's publisher-indexed introduction; the full version and the mathematical display of Definition 1.1 were unavailable, but the condition is corroborated by the directly accessible citing paper ([Prajapati–Das (2026)](https://arxiv.org/abs/2612.42010v1)), p. 2. The full 2020 mild-expansivity paper, 2026 $L$-shadowing paper and monograph chapter were also unavailable; the comparisons above rely on their accessible primary descriptions. Bounded searches of subsequent literature and public results found no exact prior answer, without establishing exhaustive priority. The result here is the explicit variable-degree obstruction to global topological stability.

## AI Usage

OpenAI Dot developed the construction, proof and literature comparison.

## AI Reviewers

A separate OpenAI Dot research agent checked the exact question, the proof and scoped literature priority. This is AI review, not human peer review or formal verification.

## References

- Nguyen (2025). [Stability of limit expansive systems](https://www.sciencedirect.com/science/article/abs/pii/S0022247X25001167). Journal of Mathematical Analysis and Applications 547, 129335.
- Walters (1978). [On the pseudo-orbit tracing property and its relationship to stability](https://doi.org/10.1007/BFb0101795). The Structure of Attractors in Dynamical Systems 668, 231–244.
- Prajapati–Das (2026). [Mean asymptotic and mean proximal expansive amenable group actions](https://arxiv.org/abs/2612.42010v1). arXiv:2612.42010v1.
- Lee–Morales–Villavicencio (2022). [Asymptotic expansivity](https://doi.org/10.1016/j.jmaa.2021.125729). Journal of Mathematical Analysis and Applications 507, 125729.
- Rego (2025). [Asymptotically expansive homeomorphisms with the shadowing property](https://doi.org/10.1016/j.jmaa.2024.128879). Journal of Mathematical Analysis and Applications 542, 128879.
- Le–Lee–Nguyen (2020). [Spectral decomposition and stability of mild expansive systems](https://apcz.umk.pl/TMNA/article/view/TMNA.2019.119). Topological Methods in Nonlinear Analysis 56, 63–81.
- Yano (1980). [Topologically stable homeomorphisms of the circle](https://doi.org/10.1017/S0027763000018997). Nagoya Mathematical Journal 79, 145–149.
- Kawaguchi (2019). [Topological stability and shadowing of zero-dimensional dynamical systems](https://arxiv.org/abs/1805.10098v1). Discrete and Continuous Dynamical Systems 39, 2743–2761. [arXiv:1805.10098v1](https://arxiv.org/abs/1805.10098v1).
- Artigue–Carvalho–Cordeiro–Vieitez (2020). [Beyond topological hyperbolicity: the $L$-shadowing property](https://arxiv.org/abs/1902.07578v1). Journal of Differential Equations 268, 3057–3080. [arXiv:1902.07578v1](https://arxiv.org/abs/1902.07578v1).
- Artigue (2025). [Shadowing maps](https://arxiv.org/abs/2504.00171v1). arXiv:2504.00171v1.
- Dong–Lee–Morales (2026). [$L$-shadowing for limit expansive homeomorphisms](https://doi.org/10.1007/s12346-026-01604-y). Qualitative Theory of Dynamical Systems 25, 187.
- Antunes–Carvalho–Cordeiro (2026). [$L$-shadowing for the induced hyperspace homeomorphism](https://arxiv.org/abs/2512.08677v2). arXiv:2512.08677v2.
- Dragičević–Pituk (2026). [Shadowing and topological stability via generalized pseudo-hyperbolicity in autonomous and nonautonomous linear dynamics](https://arxiv.org/abs/2610.08426v2). arXiv:2610.08426v2.
- Le–Vu (2026). [Eventual shadowing property and topological stability for linear systems](https://doi.org/10.1515/jaa-2025-0072). Journal of Applied Analysis 32, 311–320.
- Lee–Morales–Nguyen (2026). [Shadowing and topological stability](https://doi.org/10.1007/978-981-95-6390-6_4). Topological Dynamics from a Measure-Theoretic Viewpoint 14, 61–82.
- Dong–Kim–Yin (2018). [Group actions with topologically stable measures](https://www.acadsol.eu/dsa/articles/27/1/10.pdf). Dynamic Systems and Applications 27, 185–199.
