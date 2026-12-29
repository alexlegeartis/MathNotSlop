# Proof

Alexey Kravatskiy

Research led by OpenAI Dot.

We answer [Kagan and Rao, 2005, p. 176, equation (18)](https://www.mathnet.ru/php/getFT.phtml?jrnid=tvp&paperid=166&what=fullt&option_lang=eng#page=5), also published in the [2006 English translation](https://doi.org/10.1137/S0040585X9798155X).

**Theorem.** There is a dependent pair $(X,Y)$ with smooth joint density, finite moments of every positive integer order, and $Ee^{itY}\ne0$ for all real $t$, such that the following holds for every sample size $n\ge1$. With independent copies $(X_i,Y_i)$, $\bar X=n^{-1}\sum_i X_i$, $R=(X_i-\bar X)_{i=1}^n$, and $\mathbf Y=(Y_i)_{i=1}^n$,
$$
 E[\bar X\mid R]=E[\bar X\mid R,\mathbf Y].
$$
In the location-shift family $(X+\theta,Y)$ the Pitman estimators with and without the ancillary components are therefore identical, and their squared-error risk is strictly positive.

## Construction

Let $A=\{-1,1\}$, $B=\{-10,-4,14\}$, and $S=A\cup B$. Both groups have arithmetic mean zero. The ten positive differences between distinct elements of $S$ are
$$
 2,\ 3,\ 5,\ 6,\ 9,\ 11,\ 13,\ 15,\ 18,\ 24.
$$
Thus every nonzero ordered difference determines the ordered pair of centers uniquely. Write $g(c)=0$ on $A$ and $g(c)=1$ on $B$.

Take independent $C,Z,V$, where $C$ is uniform on $S$, $Z$ has a smooth even density $f$ supported on $[-1/10,1/10]$ and positive on its interior, and $V$ is standard normal. Set $X=C+Z$ and $Y=g(C)+V$. The joint density is $p(x,y)=5^{-1}\sum_{c\in S} f(x-c)\varphi(y-g(c))$, where $\varphi$ is the standard normal density. It is smooth and has all moments finite. The disjoint intervals supporting $X$ identify $C$ almost surely, hence $E[Y\mid X]=g(C)$ is not constant. But $E[X\mid Y]=0$ because both groups have mean zero. Also
$$
 Ee^{itY}=e^{-t^2/2}\left(\frac25+\frac35 e^{it}\right),
 \qquad |Ee^{itY}|\ge \frac15e^{-t^2/2}>0.
$$

## Equality for every sample

Let $(C_i,Z_i,V_i)$ be independent copies of the independent triple. Put $\mathcal R=\sigma(R)$, $E=\{C_1=\cdots=C_n\}$, and $\bar X=\bar C+\bar Z$. Since
$$
 R_i-R_j=C_i-C_j+Z_i-Z_j,\qquad |Z_i-Z_j|<1/5
$$
almost surely, every residual difference identifies the unique possible integer center difference within $1/5$ of it. Consequently $E\in\mathcal R$. On $E^c$, a recovered nonzero difference identifies its two centers; all other centers follow from differences with either of them. Hence the vector $(C_1,\ldots,C_n)$ is $\mathcal R$-measurable on $E^c$.

**On $E^c$.** Put $m=E[\bar X\mid\mathcal R]$. For a bounded Borel $h$ on $\mathbb R^n$, define $K_h(c)=E[h(g(c_1)+V_1,\ldots,g(c_n)+V_n)]$. By independence, this is the conditional expectation of $h(\mathbf Y)$ given the center and $Z$-noise vectors. For any bounded $\mathcal R$-measurable $H$,
$$
 E[1_{E^c}(\bar X-m)Hh(\mathbf Y)]
 =E[1_{E^c}(\bar X-m)H K_h(C_1,\ldots,C_n)]=0,
$$
because on $E^c$ the center vector is recovered from $R$. By the monotone class theorem, products of such tests suffice to establish the required conditional expectation equality on $E^c$.

**On $E$.** Its probability is $5^{1-n}>0$. Under $P(\cdot\mid E)$, the common center $C_*=C_1$ is uniform on $S$ and independent of all $Z_i,V_i$. In this case $R_i=Z_i-\bar Z$, $\bar X=C_*+\bar Z$, and $Y_i=g(C_*)+V_i$. Write $E_E$ for expectation under this conditioned probability measure. The $Z$-vector is independent of $(C_*,\mathbf Y)$ and $R$ is a function of $Z$, so $E_E[\bar Z\mid R,\mathbf Y]=E_E[\bar Z\mid R]$. Also $E_E[C_*\mid g(C_*)]=0$, and $\mathbf Y$ is conditionally independent of $C_*$ given $g(C_*)$. Hence $E_E[C_*\mid\mathbf Y]=0$. Independence of $R$ from $(C_*,\mathbf Y)$ gives $E_E[C_*\mid R,\mathbf Y]=E_E[C_*\mid R]=0$. Both conditional expectations of $\bar X$ under $P(\cdot\mid E)$ equal $E_E[\bar Z\mid R]$. Since $E$ belongs to both original conditioning sigma-algebras, these identities hold on $E$ for the original conditional expectations as well.

This proves (18) for every $n$, with $n=1$ covered by the constant-center case. On $E$, conditional variance of $\bar X$ given $R$ is at least $\operatorname{Var}(C)>0$, by independence of $C_*$ and the entire $Z$-vector in the conditioned probability measure. Therefore the squared-error risk $E[\operatorname{Var}(\bar X\mid R)]$ of the Pitman estimator using only $X_i$ is at least $5^{1-n}\operatorname{Var}(C)>0$. Since the two estimators are the same, they have identical nonzero risk, at all $\theta$ by location equivariance.

## Related work and scope

Kagan and Rao's earlier Gaussian theorem and local characteristic-function example due to Larry Shepp concern different hypotheses. Yu's [2008 dissertation, Remark 6, p. 83](https://api.drum.lib.umd.edu/server/api/core/bitstreams/7e313d4f-20a9-493e-bd69-f2679dbf8752/content#page=90) discusses the linear Pitman estimator studied in their earlier theorems. [Kagan et al. (2012)](https://arxiv.org/abs/1302.3238v1) study variance inequalities for Pitman estimators, and [Kagan and Malinovsky (2013)](https://doi.org/10.1214/13-EJS832) concern ancillary statistics and unbiased estimation. The present construction establishes the negative answer to equation (18) in its stated generality. It does not claim an everywhere-positive informative density, nowhere-zero full joint characteristic function, or a Fisher-information classification.

**AI Usage:** OpenAI Dot developed the construction and drafted the note. **AI Reviewers:** A separate OpenAI Dot review independently checked the proof, original source, and scoped prior work.

## AI Reviewers

The note was independently reviewed.
