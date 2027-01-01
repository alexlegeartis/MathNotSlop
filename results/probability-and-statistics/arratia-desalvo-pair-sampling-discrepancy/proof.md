# Sharp discrepancies between methods of sampling matching pairs (2012)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 27 December 2026; revised 1 January 2027.

**Abstract.** We prove the first four conjectures of Arratia and DeSalvo (2012) on discrepancies between methods of sampling matching pairs. Concentrating one group of colors and equalizing its complement gives the unique finite-alphabet extremizer. A moment inequality proves strict scalar unimodality. The sharp universal supremum is the maximum of the limiting curve proposed by Arratia and DeSalvo, approached by finite laws but attained by none. For deterministic alternating draws from a common left and right color law, we prove the uniform bound \(255/256\). The sharp alternating constant in their fifth conjecture remains open here.

Arratia and DeSalvo [1] (2012; published 2015) compare the following two methods of sampling a color from a probability vector \(p=(p_i)\) on a finite or countable alphabet. In M1, draw two independent colors afresh until they agree, and return the common color \(X\). In M2, draw successive independent colors until the first duplicate, and return its color \(Y\). Write
\[
 S=\sum_i p_i^2,\qquad w_i=\mathbb P(X=i)=p_i^2/S,\qquad D(p)=d_{\rm TV}(X,Y).
\]
Their Conjectures 1--3 ask for a uniform gap below one and the maximizing finite-alphabet distributions. Conjecture 4 asks for a uniform bound below one in a different experiment: sample identical left and right color laws in deterministic alternation until a color occurs on both sides. The paper already establishes the asserted finite extremal shape for \(n=0,1,2\), gives the Poisson embedding, and computes the limiting one-large-color scalar curve (Theorem 2 and §8). Equation (17) proposes the exact universal maximum of that curve. We establish global extremality and uniqueness, convergence of the optimal finite-alphabet scales, and the bound in Conjecture 4. The sharper alternating supremum in Conjecture 5 is not addressed; for unequal left and right color laws the source already notes that the supremum is one.

> Is the total variation discrepancy between the fresh-pair and first-duplicate color laws uniformly below one, and is its unique finite-alphabet maximizer, up to permutation, one large color with all other colors equal? Is there also a uniform gap below one for deterministic alternating sampling with a common color law?
>
> Arratia and DeSalvo [1], §6, Conjectures 1--3, pp. 298--299; §8, Eq. (17), p. 302; §9.2, Conjecture 4, Eq. (19), p. 304 (paraphrased).

**Theorem.** For \(n\ge1\), put
\[
 p^{(n,r)}=\frac{(r,1,\ldots,1)}{r+n},\quad
 F_n(r)=\frac{nr^2(r-1)}{r^2+n}\int_0^\infty t^2(1+t)^{n-1}e^{-(n+r)t}\,dt\quad(r>1).
\]
There is a unique maximum of \(F_n\), at \(r_n>1\); the function strictly increases before that point and strictly decreases after it. The unique maximizers of \(D\) on at most \(n+1\) colors are the relabelings of \(p^{(n,r_n)}\), with maximum \(F_n(r_n)\). On one color the discrepancy is zero. Define
\[
 \ell(c)=\frac{c^3}{1+c^2}\int_0^\infty t^2e^{-ct-t^2/2}\,dt\qquad(c>0).
\]
The function \(\ell\) also has a unique strict maximum, at \(c_*>0\), and is strictly increasing before and strictly decreasing after it. The supremum over all finite or countably supported \(p\) is \(\ell(c_*)<1\); no discrete law attains it. Moreover, \(F_n(r_n)\) strictly increases to \(\ell(c_*)\) and \(r_n/\sqrt n\to c_*\), equivalently \(\sqrt n\,p_0^{(n,r_n)}\to c_*\). For the common-law deterministic alternating scheme, the discrepancy is at most \(255/256\), uniformly over all finite or countable color laws.

## The finite and universal extrema

Embed the M2 draws in a marked rate-one Poisson stream. As in the original paper [1, §7, pp. 300--301], independent streams of color \(i\) have rates \(p_i\), and their second-arrival times have the gamma law of shape two. The winner is unchanged if all rates are multiplied by a common positive number; use rates \(\sqrt{w_i}\). A zero rate never wins. For rate \(r>0\), the second arrival has survival \(e^{-rt}(1+rt)\) and density \(r^2te^{-rt}\) for \(t>0\). Equal rates have equal winning probabilities. These are the probabilistic identities from the source that we use.

For a group \(G\) of colors write
\[
 L_G(t)=\sum_{i\in G} g_t(w_i),\qquad g_t(z)=t\sqrt z-\log(1+t\sqrt z),\qquad z\ge0,
\]
where its first second-arrival time \(T_G\) has survival \(e^{-L_G(t)}\). Indeed, \(g_t(0)=0\), and for \(t>0\),
\[
 g_t'(z)=\frac{t^2}{2(1+t\sqrt z)}
\]
with the right derivative at zero. Thus \(0\le g_t(z)\le t^2z/2\), and the sum converges even for countably many colors. The product identity for independent group times then follows from decreasing countable intersections. A positive-mass group contains some positive-rate color, so its minimum is finite almost surely. No two streams tie: the rates are summable, the overall stream is locally finite, and each individual second-arrival time is continuous. In particular disjoint positive-mass group minima are independent, positive, atomless random variables.

Let \(y_i=\mathbb P(Y=i)\). If \(D(p)>0\), choose the set \(B=\{i:w_i>y_i\}\) and put \(A=B^c\), with masses \(b=\sum_B w_i\) and \(a=1-b\). Taking this set maximizes the positive discrepancy over all subsets, while taking its complement negates the discrepancy. Consequently
\[
 D(p)=b-\mathbb P(T_B<T_A).
\]
Since \(D(p)>0\), \(b>0\); and if \(b=1\), then \(w_i=0\) outside \(B\), hence \(y_i=0\) there too, contradicting \(D(p)>0\). Thus \(0<a,b<1\).

The derivative of \(g_t\) strictly decreases. For \(0\le z\le b\), concavity gives the chord inequality \(g_t(z)\ge (z/b)g_t(b)\), strict for \(0<z<b\). Summation shows
\[
 L_B(t)\ge g_t(b).
\]
Equality is possible only when all of the positive squared mass of \(B\) is in one color. Thus replacing \(B\) by a single gamma time of rate \(\sqrt b\) makes it slower. For an alphabet of at most \(n+1\) colors, the complement \(A\) contains at most \(n\) colors of positive mass. With zero padding, the tangent inequality at \(a/n>0\) gives
\[
 L_A(t)\le n g_t(a/n),
\]
strict unless all \(n\) small squared masses are equal and positive. To see the strict condition directly, the tangent intercept \(g_t(a/n)-(a/n)g'_t(a/n)\) is positive, and each tangent inequality is strict away from its point of contact. The replacement makes \(A\) faster. For a countable alphabet we instead have the strict bound \(L_A(t)<at^2/2\), because some positive mass belongs to \(A\) and \(g_t(z)<t^2z/2\) for \(z>0\).

For independent positive atomless times \(U,V\),
\[
 R(U,V)=\mathbb P(U<V)=\int S_V(t)\,d\mathbb P_U(t),\qquad R(U,V)+R(V,U)=1.
\]
The latter identity follows by integrating the two complementary strict inequalities with respect to the product law; the diagonal is null. Pointwise survival comparison of \(V\) compares these integrals, strictly if the inequality is strict at every positive time. Comparison of \(U\) follows by the complementary identity. This explains why the slower replacement of \(B\) and faster replacement of \(A\) decrease the chance that \(B\) wins, and hence increase the positive discrepancy. One can first replace \(B\) by the gamma time and then insert the smaller survival bound for \(A\) in the gamma integral; existence of an auxiliary probability time for the diffuse bound is not needed.

For finite \(n\), rescale the replacement rates by \(\sqrt{a/n}\), writing \(r=\sqrt{b/(a/n)}>0\). The probability of the distinguished color winning becomes
\[
 W_n(r)=\int_0^\infty r^2t(1+t)^n e^{-(n+r)t}\,dt,
\]
and \(b=r^2/(r^2+n)\). Let \(M_j=\int_0^\infty t^j(1+t)^{n-1}e^{-(n+r)t}\,dt\). Integrating the negative derivative of the total survival \((1+rt)(1+t)^n e^{-(n+r)t}\) gives
\[
 (r^2+n)M_1+(r^2+rn)M_2=1.
\]
Since \(W_n(r)=r^2(M_1+M_2)\), this yields \(b-W_n(r)=F_n(r)\) with the displayed formula, valid for every \(r>0\). In particular \(F_n(r)\le0\) for \(r\le1\). Since \(D(p)>0\) and \(D(p)\le F_n(r)\), the comparison itself forces \(r>1\). There is no need to identify the positive-TV group by a separate monotonicity of winning-probability ratios.

For the actual law \(p^{(n,r)}\) with \(r>1\), the two group estimates are equalities; the preceding integral therefore gives the positive difference \(F_n(r)>0\) at the distinguished color. By equal-rate symmetry all the other \(n\) differences are equal, and conservation of both total masses forces them to be negative. Thus its discrepancy is exactly \(F_n(r)\). If the original positive discrepancy attains the largest possible value, both group estimates must have been equalities: precisely one large color, all \(n\) other colors equal and positive. Conversely every relabeling gives the same distinguished-group difference and hence, at the scalar maximum, maximizes the discrepancy. Laws with zero discrepancy are not maximizers for \(n\ge1\), and \(n=0\) has zero discrepancy trivially.

The countable comparison works the same way, using rates \(c=\sqrt{b/a}\) for the distinguished color and diffuse survival \(e^{-t^2/2}\). It gives
\[
 D(p)<\frac{c^2}{1+c^2}-\int_0^\infty c^2t e^{-ct-t^2/2}\,dt=\ell(c),
\]
for every positive discrepancy. For the identity on the right, the negative derivative of \((1+ct)e^{-ct-t^2/2}\) integrates to one and gives \((c^2+1)M_1+cM_2=1\), now with \(M_j=\int_0^\infty t^j e^{-ct-t^2/2}\,dt\). This is the diffuse curve already considered by Arratia and DeSalvo [1, Theorem 2 and §8]. The new global comparison is strict for every discrete law. The displayed integral of a positive function also shows \(\ell(c)<c^2/(1+c^2)<1\).

## A common uniqueness argument for both scalar problems

Write the two scalar functions in the common form \(F(r)=P(r)M_2(r)\), where
\[
 M_j(r)=\int_0^\infty t^j e^{-V_r(t)}\,dt,\qquad P(r)=\frac{k r^2(r-d)}{r^2+N},\quad r>d.
\]
The finite case has \((k,N,d)=(n,n,1)\) and \(V_r(t)=(n+r)t-(n-1)\log(1+t)\); the diffuse case has \((k,N,d)=(1,1,0)\) and \(V_r(t)=rt+t^2/2\). Both potentials are convex and both have the form \(V_r(t)=rt+V_0(t)\). All moments and the integrations by parts below converge, because \(e^{-V_0(t)}\le1\) and \(r>0\); the derivatives of the two potentials are bounded by linear functions in \(t\). On a neighborhood of any fixed \(r>0\), domination by polynomial multiples of \(e^{-rt/2}\) justifies differentiation of the moments, giving \(M_j'=-M_{j+1}\).

For the probability density proportional to \(t^2e^{-V_r(t)}\) let \(\mu=M_3/M_2\) be its mean and \(\sigma^2=M_4/M_2-\mu^2\) its variance. Differentiating gives \(\mu'=-\sigma^2\). The following elementary moment inequality is the key uniform estimate. Integration by parts gives \(\int_0^\infty t^{j+1}V'_r(t)e^{-V_r(t)}dt=(j+1)M_j\). Put \(h=M_4/M_3\). By convexity,
\[
 (t-h)(V'_r(t)-V'_r(h))\ge0.
\]
Multiply by \(t^3e^{-V_r(t)}\) and integrate. The term containing \(V'_r(h)\) vanishes by the definition of \(h\). The two integration-by-parts identities, for \(j=2,3\), give \(4M_3-3hM_2\ge0\). Rearranging yields \(\sigma^2\le\mu^2/3\).

Now set \(A=P'/P=1/(r-d)+2N/[r(r^2+N)]>0\). With \(u=1/(r-d)\) and \(v=N/[r(r^2+N)]\),
\[
 -A'=u^2+2v^2(1+3r^2/N)>u^2+2v^2\ge (u+2v)^2/3=A^2/3.
\]
The logarithmic derivative of \(F\) is \(A-\mu\). Instead of locating its stationary points separately, consider the reciprocal gap
\[
 G(r)=\frac1{A(r)}-\frac1{\mu(r)},\qquad G'(r)=-\frac{A'(r)}{A(r)^2}-\frac{\sigma^2}{\mu(r)^2}>0.
\]
Thus the sign of \(F'\), opposite to that of \(G\), changes at most once, from positive to negative. The function \(F\) is positive in its domain and tends to zero at both endpoints. At infinity, \(P(r)\le kr\) and \(M_2(r)\le r^{-3}\int_0^\infty t^2e^{-t}dt\). At the finite left endpoint one uses the factor \(r-1\) and boundedness of the remaining terms, while at the diffuse left endpoint \(M_2\) is bounded by the Gaussian moment and \(P\) tends to zero. Consequently a maximum exists in the interior, by the extreme-value theorem on a sufficiently large closed subinterval. Its derivative vanishes, and strict increase of \(G\) proves uniqueness and strict unimodality. This proves the claimed finite-alphabet extremum and uniqueness of \(c_*\).

## Sharpness of the universal supremum and limiting finite maxima

It remains to show that the strict upper bound \(\ell(c_*)\) is approachable. Fix \(c>0\), so the squared group masses are \(b=c^2/(1+c^2)\) and \(a=1/(1+c^2)\). Replace the small group by \(n\) equal squared masses \(a/n\). For each \(t>0\), strict chord concavity implies that \(n g_t(a/n)\) is strictly increasing with \(n\). The derivative bound
\[
 (a/n)g'_t(a/n)\le g_t(a/n)\le (a/n)t^2/2
\]
shows convergence to \(at^2/2\) after multiplication by \(n\). The small-group survivals thus strictly decrease to the diffuse survival. Integrate against the gamma law with fixed distinguished rate \(\sqrt b\), using domination by one. The resulting signed distinguished-group discrepancy is \(F_n(c\sqrt n)\); it strictly increases to \(\ell(c)\), and for large enough \(n\), \(c\sqrt n>1\), so it is the actual full TV discrepancy of \(p^{(n,c\sqrt n)}\). Taking \(c=c_*\) proves sharpness. Strictness of the countable bound, together with positivity of the maximum, proves nonattainment. Arratia and DeSalvo [1, Eq. (17)] report the numerical value \(0.1832000624087106\ldots\) of this scalar maximum; no new numerical certificate is required for the exact characterization.

For strict increase of the finite optimal values use \(c=r_n/\sqrt n\) and the strict improvement with the number of small colors just proved. The competing \((n+1)\)-small-color law has ratio \(c\sqrt{n+1}>1\), so the maximum with \(n+1\) small colors is at least this strictly better comparison value. Approximating with fixed \(c_*\) proves that the maxima tend to \(\ell(c_*)\). Write \(c_n=r_n/\sqrt n\); then
\[
 F_n(r_n)\le\ell(c_n)\le\ell(c_*).
\]
The strict unimodality of \(\ell\) now forces \(c_n\to c_*\): for any \(\varepsilon>0\), values at distance at least \(\varepsilon\) from \(c_*\) are bounded above by the larger of the values at the two boundary points \(c_*\pm\varepsilon\) in its domain, strictly less than the maximum (omit the nonpositive boundary point). Finally
\[
 \sqrt n\,p_0^{(n,r_n)}=\frac{c_n}{1+c_n/\sqrt n}\to c_*.
\]

## Deterministic alternating sampling

The second experiment requires a different comparison. For independent draws in deterministic order \(L_1,R_1,L_2,R_2,\ldots\), all from the same color law \(p\), let \(Y\) be the color of the first match between opposite sides. The fresh-pair winner still has law \(w_i=p_i^2/S\). Let \(B\) maximize the positive TV difference, \(b=\sum_B w_i\), and \(A=B^c\).

We want a block in which a match of a color in \(B\) is reasonably likely, while a match of a color in \(A\) remains unlikely if \(b\) is close to one. The natural block size is \(m=\lfloor 1/\sqrt S\rfloor\), since each cross pair has matching probability \(S\). Because \(0<S\le1\), \(m\ge1\) and \(1/2\le m\sqrt S\le1\). Continue the hypothetical sample even after a match. Let
\[
 Z_B=\sum_{i,j=1}^m \mathbf1_{\{L_i=R_j\in B\}}.
\]
Its mean is \(m^2 bS\in[b/4,b]\). To compute its second moment, partition the ordered pairs of summands by their indices: equal pairs contribute \(\sum_Bp_u^2=bS\); pairs sharing exactly one index contribute \(\sum_Bp_u^3\), since the three independent colors must coincide; pairs sharing no index contribute \((bS)^2\), from four independent colors. Thus
\[
 \mathbb E Z_B^2=m^2bS+2m^2(m-1)\sum_{u\in B}p_u^3+m^2(m-1)^2(bS)^2\le4.
\]
For the bound, each \(p_u\le\sqrt S\), so \(\sum_Bp_u^3\le S^{3/2}\); and \(m\sqrt S\le1\) bounds the three types by \(1,2,1\), respectively.

A direct square proves the needed second-moment probability estimate. Since \(Z_B\ge0\),
\[
 \frac b8 Z_B\le\frac{b^2}{256}Z_B^2+\mathbf1_{\{Z_B>0\}}.
\]
For \(Z_B>0\) this is \((bZ_B-16)^2\ge0\); for \(Z_B=0\) it is equality. Integrating gives \(\mathbb P(Z_B>0)\ge b^2/64\). Likewise \(\mathbb P(Z_A>0)\le\mathbb E Z_A\le1-b\).

If \(Z_B>0\) and \(Z_A=0\), a cross-match occurs by the end of the first \(m\) left and first \(m\) right draws, and every match within that block belongs to \(B\). The first match under the actual deterministic order therefore belongs to \(B\). Subtraction of the exceptional event gives \(\mathbb P(Y\in B)\ge b^2/64-(1-b)\). If \(b\le255/256\), the positive discrepancy is trivially at most \(255/256\). Otherwise \(b^2>1/2\) and \(1-b<1/256\), giving \(\mathbb P(Y\in B)>1/256\) and hence the same uniform discrepancy bound. This proves Conjecture 4 without replacing deterministic alternating sampling by Poissonized random interleaving. The sharp value of the alternating supremum (Conjecture 5) remains outside our theorem.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/bf3f895ba71426d47737bd4d19020da1061891f1/results/probability-and-statistics/arratia-desalvo-pair-sampling-discrepancy/lean) checks the finite and countable extremal statements, the equality cases, strict scalar unimodality, nonattainment, convergence of the maximizing scales, and the uniform alternating bound. In particular it uses actual total variation over all subsets of the countable color space and the measurable first-repeat and first-opposite-side-match events, not just independently supplied payoff functions.

The four explicit established inputs concern existence of the two independent sampling models, the marked Poisson-stream representation of the first-repeat law, and the gamma shape-two density and survival for positive rates. Countable independent sampling uses the countable product measure with its cylinder probabilities; the first-match times are finite almost surely (any fixed positive-mass color eventually occurs twice, or on both sides). The gamma law and the Poisson link are precisely the probabilistic representation of [1, §7, pp. 300--301], which credits Feller's Exercise XII.6.3 for Poissonization. Scaling the rates by \(1/\sqrt S\) preserves the winner. The formalized inequality for deterministic alternation is itself independent of the model-existence input. The comparisons, moment inequality, scalar extrema and block estimates are proved, not taken as external inputs.

Mathlib already formalizes [product measures and cylinder probabilities](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/ProductMeasure.lean#L358) and [the gamma probability measure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/Distributions/Gamma.lean#L128). These are ingredients of the probabilistic representation; they do not prove the conjectures. They are not imported as a proof of the four model inputs in this development. The decimal quoted from the source is not an independently certified numerical evaluation.

## AI Usage

OpenAI Dot developed the original arguments, the revised proof and its Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

A separate OpenAI Dot review checked the source statements, mathematical proof, four established probabilistic inputs, and independently replayed all 31 Lean modules. This is AI review, not human peer review.

## Revision history

This revision replaces differentiated hazards with cumulative losses, gives a direct sign argument and the strict reciprocal-gap argument for uniqueness, and makes countable comparisons and equality conditions explicit. It uses an integrated square in the alternating proof, and adds the formal verification and precise source locators. The principal results and constant are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/arratia-desalvo-pair-sampling-discrepancy/note.pdf).

## References

[1] Richard Arratia and Stephen DeSalvo. On the random sampling of pairs, with pedestrian examples. *Advances in Applied Probability* 47(1):292--305, 2015. [DOI](https://doi.org/10.1239/aap/1427814592) · [arXiv:1211.6486v2](https://arxiv.org/abs/1211.6486v2).
