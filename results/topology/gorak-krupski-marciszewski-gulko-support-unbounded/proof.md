# Unbounded Gul’ko supports over a convergent sequence (2017)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

**Abstract.** We construct a uniform homeomorphism of the pointwise function space $C_p(\mathbb R)$ for which the union of the Gul'ko supports over a compact convergent sequence is not functionally bounded. Both the homeomorphism and its inverse are Lipschitz with constant two in the extended supremum distance. This answers Questions 3.6 and 3.7 of Górak, Krupski and Marciszewski (2017) negatively.

## The questions
For a Tychonoff space $X$, write $C_p(X)$ for the space of continuous real-valued functions on $X$, with the pointwise topology and its additive uniformity. For a uniformly continuous surjection $\phi:C_p(X)\to C_p(Y)$, Gul'ko's support $K_\phi(y)$ of $y\in Y$ is the minimal finite subset $S\subset X$ for which
$$
 a_\phi(y,S)=\sup\{|\phi(f)(y)-\phi(g)(y)|: f,g\in C_p(X),\
 |f(x)-g(x)|<1\ \text{for all }x\in S\}
$$
is finite [@gulko1992; @gkm2017]. A subset of $X$ is functionally bounded if every continuous real-valued function on $X$ is bounded on that subset.

Questions 3.6 and 3.7 of Górak, Krupski and Marciszewski [@gkm2017, pp. 9–10] ask whether $\bigcup_{y\in A} K_\phi(y)$ must be functionally bounded when $A\subset Y$ is functionally bounded or, in particular, when $A$ is a convergent sequence. For usual supports of linear continuous surjections a corresponding positive boundedness theorem is known, as the authors explain in Section 3 with reference to Arkhangel'skiĭ [@arkhangelskii1982]. We show that the nonlinear case differs even when $X=Y=\mathbb R$.

**Theorem.**
There is a uniform homeomorphism $T:C_p(\mathbb R)\to C_p(\mathbb R)$ and a compact convergent-sequence set $A\subset\mathbb R$ such that $\bigcup_{y\in A}K_T(y)$ is not functionally bounded. Both $T$ and its inverse have Lipschitz constant at most two for the extended supremum distance.


## Construction and uniform continuity
Set $a_n=2^{-n}$, $r_n=a_n/8$, $c=2$, and $d_n=n+3$, for $n\ge1$. Define the triangular continuous functions
$$
 \beta_n(x)=\max\{0,1-|x-a_n|/r_n\}.
$$
Their supports are the pairwise disjoint intervals $[7a_n/8,9a_n/8]$, all contained in $(0,1)$. Also $\beta_n(a_n)=1$ and every $\beta_n$ vanishes at $0,c,d_1,d_2,\ldots$.

For $f\in C_p(\mathbb R)$ put
$$
 \lambda_n(f)=\min\{(f(c)-n)_+,|f(d_n)|\},
 \qquad t_+=\max\{t,0\},
$$
and define
$$
 (Tf)(x)=f(x)+\sum_{n\ge1}\beta_n(x)\lambda_n(f).
$$
Since $\lambda_n(f)=0$ whenever $n\ge f(c)$, the sum is finite for each input function. Thus $Tf$ is continuous everywhere, including at the accumulation point $0$ of the supports.

The map $T$ fixes the values at $c$ and every $d_n$, so $\lambda_n(Tf)=\lambda_n(f)$. Consequently
$$
 (Sg)(x)=g(x)-\sum_{n\ge1}\beta_n(x)\lambda_n(g)
$$
defines a two-sided inverse $S=T^{-1}$, by the same finiteness argument and the same fixed coordinate property.

Positive part and absolute value are 1-Lipschitz, as is the minimum of two coordinates in the maximum metric. Hence
$$
 |\lambda_n(f)-\lambda_n(g)|
 \le \max\{|f(c)-g(c)|,\ |f(d_n)-g(d_n)|\}.
$$
At a point $x$ where $\beta_n(x)>0$, disjointness gives
$$
 |Tf(x)-Tg(x)|\le |f(x)-g(x)|+
 \max\{|f(c)-g(c)|,\ |f(d_n)-g(d_n)|\}.
$$
The same estimate holds for $S$, and both differences equal $|f(x)-g(x)|$ outside the open supports. Given finitely many output coordinates and $\varepsilon>0$, augment that finite set by $c$ and the $d_n$ corresponding to supports met by the output coordinates. Input differences less than $\varepsilon/2$ on this augmented finite set give output differences less than $\varepsilon$ on the original set. This proves uniform continuity of both maps for the pointwise uniformity.

Taking the supremum also gives the stated extended-distance bound. Both maps fix zero, so they preserve the bounded subspace $C_p^*(\mathbb R)$, and on this normed space their restrictions satisfy the 2-good condition of [@gkm2017, Definition 2.3]: every $g$ has a preimage of supremum norm at most $2\|g\|_\infty$.

## Exact supports
At $a_n$ the formula is
$$
 (Tf)(a_n)=f(a_n)+\min\{(f(c)-n)_+,|f(d_n)|\}.
$$
The preceding Lipschitz estimate shows that the triple $\{a_n,c,d_n\}$ has finite $a_T(a_n,\cdot)$. To prove it is exactly $K_T(a_n)$, let $E\subset\mathbb R$ be any finite set which omits at least one of the triple. For $R>0$, specify two functions $f,g$ that agree on $E$ and at the two remaining points of the triple, as follows:

- If $a_n\notin E$, let $f(a_n)=R,\ g(a_n)=0$, with both functions zero at $c,d_n$.
- If $d_n\notin E$, let $f(d_n)=R,\ g(d_n)=0$, with common value $n+R$ at $c$ and zero at $a_n$.
- If $c\notin E$, let $f(c)=n+R,\ g(c)=0$, with common value $R$ at $d_n$ and zero at $a_n$.

In each case set common zero values at any other points of $E$. All prescriptions are consistent because the only point of disagreement is absent from $E$. They extend to bounded continuous functions by piecewise-linear interpolation and constant extension past the extreme prescribed points. In each case the output difference at $a_n$ equals $R$, while the two functions agree on $E$. Since $R$ is arbitrary, $a_T(a_n,E)=\infty$. Thus
$$
 K_T(a_n)=\{a_n,c,d_n\}.
$$
Similarly $K_T(0)=\{0\}$, as $Tf(0)=f(0)$.

The set $A=\{0\}\cup\{a_n:n\ge1\}$ is compact, and therefore functionally bounded. Yet its support union contains every $d_n=n+3$, on which the identity function is unbounded. The same conclusion holds if the limit $0$ is omitted from $A$. This proves the theorem and gives a negative answer to both linked questions. ∎

## Related results
The support and its minimality are due to Gul'ko [@gulko1992]. The positive linear result attributed to Arkhangel'skiĭ in [@gkm2017, Section 3] concerns linear maps, whereas the control coordinate $c$ in the present map activates arbitrarily remote dependencies only when its input value is large enough. This makes the correction finite for each function even though each remote coordinate is indispensable for some pair of inputs.

The recent bounded-uniform-map notion of Krupski and Valov [@krupski-valov2026] asks for a common bound on the quantities $a_\phi(y,S)$ with suitable finite $S$, not functional boundedness of the union of supports. Our estimates give this common bound of two for both maps. Their pseudocompactness theorem for bounded pointwise function spaces and the dimensional transfer results of Eysen and Valov [@eysen-valov2024] concern different assertions. In particular, a finite-fiber argument for equal supports over a convergent sequence does not imply boundedness of a union of varying supports. Ametova and Lazarev [@ametova-lazarev2022] study finite supports of a different, nonuniform homeomorphism. The present construction addresses the exact original linked questions.

## AI Usage
The mathematical construction and initial proof were developed by OpenAI Dot.
## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, the complete proof, and relevant prior work. No formal verification or human review is claimed.

## References
