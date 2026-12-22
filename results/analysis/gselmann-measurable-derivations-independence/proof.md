#### Original question.

Gselmann (Gselmann 2016, Open Problem 3.2, p. 9) asks whether, for fixed positive $n$, the Lebesgue measurability of every additive difference and of the map $\alpha\mapsto\delta_\alpha^{n+1}f(1)$ implies the following:

> Is it true that there exists a derivation $d:\mathbb R\to\mathbb R$ of order $n$ and a measurable function $\gamma:\mathbb R\to\mathbb R$ so that $f(x)=d(x)+\gamma(x)$ for all $x\in\mathbb R$? *Gselmann, Open Problem 3.2, p. 9 (2016)*

Here $\Delta_h f(x)=f(x+h)-f(x)$ and $\delta_\alpha f(x)=f(\alpha x)-\alpha f(x)$. An order-$n$ derivation in the source is additive, vanishes at $1$, and has all $(n+1)$-fold mixed $\delta$ applications equal to zero; it need not have exact order $n$.

#### A counterexample under CH.

Let $(t_\xi)_{\xi<\omega_1}$ enumerate a transcendence basis of $\mathbb R/\mathbb Q$. Let $K_\xi$ be the subfield of all real numbers algebraic over $\mathbb Q(t_\eta:\eta<\xi)$. Every $K_\xi$ is countable for $\xi<\omega_1$, the union is $\mathbb R$, and at every limit ordinal the field is the union of the earlier fields, since any equation uses only finitely many basis elements. The layers $K_{\xi+1}\setminus K_\xi$ partition $\mathbb R\setminus K_0$.

On $K_{\xi+1}$ let $D_\xi$ be the unique derivation extending formal differentiation in $t_\xi$ on $K_\xi(t_\xi)$, zero on $K_\xi$. This extension exists by separability in characteristic zero. Define $$f(x)=
 \begin{cases}
 0,&x\in K_0,\\
 D_\xi(x),&x\in K_{\xi+1}\setminus K_\xi.
 \end{cases}$$ The function is odd and does not vanish on any layer: if $x$ is in the $\xi$th layer and $D_\xi(x)=0$, then $x$ is transcendental over $K_\xi$, and $t_\xi$ is algebraic over $K_\xi(x)$ because the transcendence degree is one. The derivation would vanish on $K_\xi(x)$ and hence on $t_\xi$, a contradiction.

For fixed $h\in K_\beta$ and $x\notin K_\beta$, both $x$ and $x+h$ are in the same layer with index $\xi\ge\beta$; consequently $\Delta_h f(x)=D_\xi(h)=0$. This makes every increment Borel. For $\alpha$ in the $\xi$th layer all its positive integer powers stay in that layer: if $\alpha^j\in K_\xi$, transitivity of algebraicity would put $\alpha$ in $K_\xi$. Since $f(1)=D_\xi(1)=0$, the expansion $$\tag{1}
 \delta_\alpha^m f(1)=
 \sum_{j=0}^m \binom mj(-\alpha)^{m-j} f(\alpha^j)$$ agrees with that for $D_\xi$. For $m\ge2$ it vanishes by the derivation rule $\delta_\alpha D_\xi(x)=D_\xi(\alpha)x$. It also vanishes for $\alpha\in K_0$, including $\alpha=0$, since the relevant powers are in $K_0$.

Suppose $f=a+\gamma$ with $a$ additive and $\gamma$ Lebesgue measurable. For each fixed $h$, $\gamma(x+h)-\gamma(x)=-a(h)$ holds a.e. Translations of a finite measurable function are continuous in measure on bounded intervals, by truncation and the $L^1$ translation theorem. Hence $a(h)\to0$ as $h\to0$, and $a$ is linear. So $f$ would be measurable. Fubini, followed by the change of variables $(x,h)\mapsto(x,x+h)$, then shows $f(x)=f(y)$ for a.e. pair $(x,y)$, because $\Delta_h f=0$ a.e. for each $h$. Thus $f$ is constant a.e.; oddness forces the constant to be zero, contradicting nonvanishing off countable $K_0$. This rules out even an additive summand plus a Lebesgue measurable remainder.

#### An affirmative model.

Laczkovich (Laczkovich 1998/1999, Theorem 8, p. 674) proves that in a random-real model the Lebesgue measurable functions have the difference property: any $f$ with all its additive increments Lebesgue measurable is the sum of an additive $a$ and a Lebesgue measurable $\gamma_0$. A positive integer power map is a local $C^1$ diffeomorphism off zero, and hence pulls back null sets to null sets. Formula (1) therefore makes $\alpha\mapsto\delta_\alpha^{n+1}\gamma_0(1)$ Lebesgue measurable. Subtract it from the diagonal for $f$. Gselmann’s Theorem 2.1 applies to the resulting measurable diagonal for $a$, giving $a=d+a(1)x$ with $d$ an order-$n$ derivation. Absorb the linear term in the measurable remainder. This argument asserts Lebesgue measurability, not a Borel decomposition in the random-real model.

CH is relatively consistent with ZFC, and Laczkovich’s theorem supplies the other relative consistency statement. Thus, assuming consistency of ZFC, no proof or refutation of Gselmann’s assertion is possible in ZFC, for any fixed positive $n$.

# Related Work

Gselmann already discusses a CH obstruction to the ordinary measurable difference property, without a multiplicative-diagonal constraint. The construction above enforces that constraint for all positive orders simultaneously. The affirmative direction combines the earlier random-real theorem with Gselmann’s characterization of additive functions. A targeted search including 2025–26 did not locate the same resolution.

# AI Usage

An OpenAI research agent constructed the layerwise derivation, verified the measurable obstructions, and identified the affirmative consistency argument.

# AI Reviewers

A separate OpenAI research agent checked the original definitions, both consistency directions and the prior-work distinctions.





Gselmann, Eszter. 2016. “Approximate Derivations of Order n.” <https://arxiv.org/abs/1612.01365v1>.





Laczkovich, Miklós. 1998/1999. “Two Constructions of Sierpiński and Some Cardinal Invariants of Ideals.” *Real Analysis Exchange* 24 (2): 663–76. <https://projecteuclid.org/journals/real-analysis-exchange/volume-24/issue-2/Two-Constructions-of-Sierpi%C5%84ski-and-Some-Cardinal-Invariants-of-Ideals/rae/1285689143.pdf>.




