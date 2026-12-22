#### Original question.

Pițul (P. A. Piţul 2007, sec. 10, Problem 3, p. 131) asks:

> If $f$ is a convex function, then the sequence $(\bar R_n f)_{n\ge1}$ is decreasing. *Pițul, Problem 3, p. 131 (2007)*

We use the common sampling convention of her Section 2.2.2: $w_j=\varphi(j/(n-1))$ for $n\ge2$ and a common positive function $\varphi$. This does not mean that the denominator polynomial is kept fixed as $n$ changes.

#### A conditional expectation formula.

Fix $0<x<1$. Start with independent $X\sim\operatorname{Bernoulli}(x)$ and $Y\sim\operatorname{Binomial}(n-1,x)$. Multiply each joint mass by $w_Y/Q(x)$, where $Q(x)=\mathbb E[w_Y]$ in the starting law. In the new law $X$ is still independent of $Y$ and has the same distribution. For $T=X+Y$ the probability of $T=i$ is the $i$th degree-elevated Bernstein mass of $Q$, divided by $Q(x)$; explicitly, for $0<i<n$ it is $$\binom ni x^i(1-x)^{n-i}\frac{i w_{i-1}+(n-i)w_i}{nQ(x)}.$$ At either endpoint use the single nonzero term. From the same binomial identities, the new conditional mean is $$\mathbb E[X\mid T=i]=\frac{i w_{i-1}}{i w_{i-1}+(n-i)w_i}$$ in the interior, and $0,1$ at the endpoints. These are precisely Pițul’s nodes and masses, so $$\tag{1}
  \bar R_n f(x)=\mathbb E\big[f(\mathbb E[X\mid T])\big].$$ The interior node odds are $i w_{i-1}/((n-i)w_i)$, strictly increasing in $i$ for log-concave sampled weights: both factors are nondecreasing, and $i/(n-i)$ is strictly increasing.

#### Counterexample in the smallest possible degrees.

Take $\varphi(t)=4^t8^{4t(1-t)}$, $x=1/2$ and $f(t)=t^2$. The weights are $(1,4)$ at degree two and $(1,16,4)$ at degree three, so the denominators have exact degrees one and two. The function $\varphi$ is positive, analytic and strictly log-concave on the real line. The tilted mass vectors of $Y$ are $(1,4)/5$ and $(1,32,4)/37$. In the two cases, respectively, formula (1) gives $$\bar R_2 f(1/2)=\frac{1/5+4}{10}=\frac{21}{50},
 \qquad
 \bar R_3 f(1/2)=\frac{1/33+1024/36+4}{74}
 =\frac{3215}{7326}>\frac{21}{50}.$$ Indeed each displayed summand is the squared unnormalized joint mass of $(X=1,T=i)$ divided by the unnormalized mass of $T=i$, before multiplying by the common normalization. No earlier adjacent reversal is possible: degree one is the endpoint chord and every modified operator is positive and reproduces linears.

There is also no uniform starting degree for monotonicity over these weights. Fix an even $n\ge2$ and let $\varphi_K(t)=\exp(-K(t-1/2)^2)$. At $x=1/2$, the tilted $Y$ at order $n$ tends, as $K\to\infty$, to the uniform law on its two consecutive central indices. Thus the conditional means of $X$ tend to $0,1/2,1$ with masses $1/4,1/2,1/4$. At order $n+1$ the tilted $Y$ tends to a point mass, so the limiting observation $T$ reveals $X$. Consequently the two quadratic outputs tend to $3/8$ and $1/2$, respectively. These limits follow by writing the expectation as $\sum_i a_i^2/b_i$, with $a_i=\Pr(X=1,T=i)\le b_i=\Pr(T=i)$; the terms extend continuously by zero at $b_i=0$. Some finite $K$ gives a reversal at the chosen $n$. The weight may depend on $n$.

#### A fixed denominator gives the reverse conclusion.

Start with positive weights of a single polynomial $Q$ in Bernstein degree $k-1$, and use its degree-elevated weights for all orders $n\ge k$. For fixed $x$, start with independent Bernoulli$(x)$ variables $X,Y_1,Y_2,\ldots$ and use a single tilt by $w_{\sum_{j=1}^{k-1}Y_j}/Q(x)$. For order $n$, conditioning the weight on $\sum_{j=1}^{n-1}Y_j$ gives exactly the elevated coefficient: given total $i$, the first $k-1$ trials have the corresponding hypergeometric distribution, whose weights are the Bernstein product coefficients of $Q\cdot1$. Thus (1) applies to $T_n=X+\sum_{j=1}^{n-1}Y_j$. Because $T_{n+1}=T_n+Y_n$ adds independent noise under the tilted law, $$\mathbb E[X\mid T_{n+1}]
 =\mathbb E[\mathbb E[X\mid T_n]\mid T_{n+1}].$$ Conditional Jensen proves $\bar R_{n+1}f(x)\le \bar R_nf(x)$ for every convex $f$. If the starting nodes are strictly increasing, elevation preserves their order: elevate the Bernstein coefficients of both $Q$ and $xQ$. Each new interior node is then a strict convex combination of the two neighboring old nodes. The inequality for the displayed formula itself requires only positive weights. Endpoints are reproduced in both regimes.

# Related Work

Pițul and Sablonnière (P. Piţul and Sablonnière 2009) developed the rational operators and proved their shape-preserving properties. Render (Render 2014) studied convergence and estimates in terms of consecutive node gaps. These properties do not assert monotonicity across sampled degrees. The 2009 abstract confirms the shape-preserving claims; we did not verify the full text. Render’s preprint does not state a decreasing-in-degree theorem. A targeted search including 2025–26 literature did not locate the same counterexample.

# AI Usage

An OpenAI research agent derived the conditional expectation representation, produced the sampled counterexamples and established the fixed-denominator comparison.

# AI Reviewers

A separate OpenAI research agent checked the original conventions and source, the exact-degree example, the late reversal and the fixed-denominator proof.





Piţul, Paula Anamaria. 2007. “Evaluation of the Approximation Order by Positive Linear Operators.” PhD thesis, University of Duisburg-Essen. <https://duepublico2.uni-due.de/servlets/MCRFileNodeServlet/duepublico_derivate_00019478/Pitul_Paula_Diss.pdf>.





Piţul, Paula, and Paul Sablonnière. 2009. “A Family of Univariate Rational Bernstein Operators.” *Journal of Approximation Theory* 160 (1–2): 39–55. <https://doi.org/10.1016/j.jat.2007.11.005>.





Render, Hermann. 2014. “Convergence of Rational Bernstein Operators.” *Applied Mathematics and Computation* 232: 1076–89. <https://hdl.handle.net/10197/5478>.




