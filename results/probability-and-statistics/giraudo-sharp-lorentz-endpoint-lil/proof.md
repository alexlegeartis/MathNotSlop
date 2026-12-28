# The sharp Lorentz boundary for the martingale–coboundary law of the iterated logarithm (2015)

## Original question and exact scope

Davide Giraudo, *Integrability conditions on coboundary and transfer function for limit theorems*, ALEA Lat. Am. J. Probab. Math. Stat. 13 (2016), 399–415, DOI 10.30757/ALEA.v13-16. Earliest arXiv:1505.05763v1 submitted 21 May 2015, p. 3 Remark 2.4 referring to Theorem 2.2(ii): https://arxiv.org/pdf/1505.05763v1#page=3. Exact final paper printed p. 402/PDF p. 4 Remark 2.6 referring to Theorem 2.4(ii): https://alea.impa.br/articles/v13/13-16.pdf#page=4. The author asks whether the strong moment assumptions at the critical conjugate endpoint are actually needed, in contrast with the weak \(L^q\)-spaces available for the strictly supercritical regime.

The source considers an ergodic, bimeasurable, bijective probability-preserving transformation \(T\). The function decomposes as \(f=m+g-g\circ T\), with \((m\circ T^i)\) square-integrable martingale differences. For \(1<p<2<r\) and \(p=r/(r-1)\) (so \(1/p+1/r=1\)), the source proves the LIL under \(g\in L^p\), \(g-g\circ T\in L^r\). It previously proved counterexamples with strong moments for the **strictly below** critical exponent region (Theorem 2.6 in v1, Theorem 2.10 final). Those do not answer the exact equality case under weak moments. Final Definition 1.1 p. 400 defines scalar LIL by symmetric finite limits superior/inferior of \(S_n(f)/\sqrt{n\log\log n}\). Definition 1.3 p. 401 distinguishes \(L^{q,\infty}\) from its subspace \(L^{q,\infty}_0\) in which \(u^q\mathbb P(|h|>u)\to0\). Final Theorem 2.1 already proves the weak invariance principle at the critical conjugate endpoint if both weak tails vanish. We do not claim new weak invariance principle conditions in that regime.

We answer the strong-versus-weak endpoint question: neither strong moment can uniformly be replaced by weak even in the vanishing-tail weak space, while retaining the other strong moment. There is also a sharp classification throughout the finer scale of Lorentz spaces. The term strong is not meant as a necessary condition on every individual process; the result concerns a universal sufficient hypothesis across the source's dynamical systems. Counterexamples are explicit ergodic invertible systems, not a claim that every ergodic system exhibits the failure.

## 1. Statement

For a finite real random variable \(Y\) on a probability space with probability \(\mathbb P\), let \(Y^*(u)\), \(0<u<1\), denote the nonincreasing rearrangement of \(|Y|\) (its decreasing quantile). For \(q>1\) and \(1\le s<\infty\), use the Lorentz membership condition
\[
  Y\in L^{q,s}\quad\Longleftrightarrow\quad
  \int_0^1 [u^{1/q}Y^*(u)]^s\,\frac{du}{u}<\infty .
\]
For \(s=\infty\) use the supremum of \(u^{1/q}Y^*(u)\). In particular \(L^{q,q}=L^q\) and \(L^{q,\infty}\) is the source's weak space. All index reciprocals involving infinity are defined by \(1/\infty=0\).

**Theorem.** Fix \(1<p<2<r<\infty\), \(1/p+1/r=1\), and second Lorentz indices \(s,t\in[1,\infty]\). Put \(h=g-g\circ T\). Precisely the following condition guarantees that, on *every* ergodic bimeasurable invertible probability-preserving system, \(g\in L^{p,s}\) and \(h\in L^{r,t}\) preserve the law of the iterated logarithm when adding \(h\) to a square-integrable stationary martingale difference sequence:
\[
 \frac1s+\frac1t\ \ge1.
\tag{A}
\]
Indeed under (A) the stronger limit
\[
 \max_{0\le j\le n}|g\circ T^j|/\sqrt n\longrightarrow0
 \qquad\text{almost surely}
\tag{B}
\]
holds. (The first conclusion, absent reliance on martingale theory, is simply that all coboundary partial sums are uniformly negligible after division by \(\sqrt n\).)

If \(1/s+1/t<1\), there exists an ergodic bimeasurable invertible system and a nonnegative, finite almost surely function \(g\), for which \(g\in L^{p,s}\cap L^{p,\infty}_0\), \(h\in L^{r,t}\cap L^{r,\infty}_0\), but
\[
 \liminf_{n\to\infty} \frac{S_n(h)}{\sqrt{n\log\log n}}=-\infty,
 \qquad
 \limsup_{n\to\infty} \frac{S_n(h)}{\sqrt{n\log\log n}}=0
 \quad\text{almost surely}.
\tag{C}
\]
Here \(S_n(h)=\sum_{j=0}^{n-1}h\circ T^j\), with \(n\) large enough for \(\log\log n>0\). Thus the LIL fails even for the zero martingale \(m=0\).

In particular, at the exact source endpoint:
- \(s=p,t=\infty\): there are \(g\in L^p\) and \(h\in L^{r,\infty}_0\setminus L^r\) for which the LIL fails;
- \(s=\infty,t=r\): there are \(g\in L^{p,\infty}_0\setminus L^p\) and \(h\in L^r\) for which the LIL fails;
- \(s=t=\infty\): even both vanishing weak tails do not suffice;
- more generally ordinary strong moments on one side and every strictly larger Lorentz second index on the other fail in general. The universal admissible Lorentz boundary is exactly (A).


## 2. Sufficient condition: an integrable square coboundary

We use the classical Hardy–Littlewood rearrangement and ordinary Hölder inequalities. For completeness, if \(Y\in L^{q,s}\) with finite \(s\), the function \(A(u)=u^{1/q}Y^*(u)\) is bounded on \((0,1)\). Indeed monotonicity of \(Y^*\) gives
\[
 \int_{u/2}^{u}[v^{1/q}Y^*(v)]^s\frac{dv}{v}
 \ge (\log2)(2^{-1/q}u^{1/q}Y^*(u))^s.
\]
Thus \(A\in L^s(du/u)\cap L^\infty\), so \(A\in L^{s'}(du/u)\) for \(s'\ge s\), including \(s'=\infty\). If \(s=\infty\) the relevant boundedness is the definition.

When \(1/s+1/t\ge1\), choose \(s'\ge s,t'\ge t\) with \(1/s'+1/t'=1\); such choices exist by decreasing the two nonnegative reciprocals until their sum is one. This includes all cases involving an infinite index (if \(s=\infty\) then \(t=1\) and vice versa). Hardy–Littlewood and Hölder then give
\[
 \mathbb E |gh|
 \le \int_0^1 g^*(u)h^*(u)\,du
 =\int_0^1 [u^{1/p}g^*(u)] [u^{1/r}h^*(u)]\,\frac{du}{u}<\infty.
\tag{D}
\]
The Hardy–Littlewood bound itself follows by layer-cake integration: for any two nonnegative magnitudes, their joint tail is at most the minimum of their marginal tails; integrating that minimum gives the integral of the product of their decreasing rearrangements. The same estimate holds for \(\mathbb E|(g\circ T)h|\) because \(T\) preserves the distribution of \(g\).

It follows that
\[
 V=g^2-(g\circ T)^2=h(g+g\circ T)\in L^1.
\]
Although \(g^2\) may have infinite expectation, the observable \(V\) is integrable. By Birkhoff,
\[
 \frac1n S_n(V)
 =\frac{g^2-(g\circ T^n)^2}{n}
 \quad\text{converges almost surely to a finite }T\text{-invariant limit}.
\]
It also converges to zero in probability, since \(g^2\) is finite almost surely and \((g\circ T^n)^2\) has the same distribution as \(g^2\) for every \(n\). An almost sure limit and a probability limit must agree; thus the Birkhoff limit is zero. This argument works even without ergodicity and carefully avoids subtracting two infinite expectations to infer the mean. Consequently \((g\circ T^n)^2/n\to0\) almost surely. For each such trajectory and each \(\eta>0\), choose \(j_0\) so \(|g\circ T^j|/\sqrt j\le\eta\) for all \(j\ge j_0\). Then for all \(n\ge j_0\) the max of the \(|g\circ T^j|/\sqrt n\) over \(j\ge j_0\) is at most \(\eta\), and the finite initial maximum divided by \(\sqrt n\) tends to zero. This proves (B).

Telescoping \(S_j(h)=g-g\circ T^j\) and dividing by \(\sqrt n\) shows the whole polygonal partial-sum path of the coboundary, with time interval scaled to \([0,1]\), is uniformly negligible almost surely. Consequently the scalar or functional LIL of any baseline \(m\) is preserved. The required martingale LIL is classical (cited by the source in Theorem 1.2 and preceding discussion). The weak invariance principle is also preserved by (B), but Giraudo already proved it in a different, broader weak-tail region; we make no new general weak invariance principle classification claim.

## 3. Necessary condition: a stationary regenerative suspension

Assume \(1/s+1/t<1\). Choose a real parameter \(a\) strictly between
\[
 \frac{r/t-1}{r-1}<a<1-\frac p s .
\tag{E}
\]
This interval is nonempty exactly when \(1/s+1/t<1\), since \(p(r-1)=r\). The inequalities also imply \(-1/(r-1)<a<1\).

Let \((K_j)_{j\in\mathbb Z}\) be iid integer marks with probabilities
\[
 q_k=\mathbb P(K_j=k)=4^{-k}/k\quad(k=1,2,\ldots),\qquad
 q_0=1-\sum_{k\ge1}4^{-k}/k>0.
\]
The sum is at most \(\sum_{k\ge1}4^{-k}=1/3\), so this is a probability law. For \(k\ge1\) define the height \(H_k=2^k\), half-length \(L_k=\lceil 2^{(2-p)k}k^a\rceil\), and roof length \(\ell_k=2L_k\). For \(k=0\), set \(H_0=L_0=0,\ell_0=1\). Because \(p<2\), the argument of the ceiling tends to infinity for every fixed \(a\), hence \(L_k/(2^{(2-p)k}k^a)\to1\).

Here and below \(u_k\asymp v_k\) means there exist constants \(0<c\le C<\infty\) (depending on fixed parameters, not on \(k\)) with \(c v_k\le u_k\le C v_k\) for all sufficiently large \(k\). Then
\[
 \bar\ell:=\sum_{k\ge0}q_k\ell_k
 <\infty,\qquad
 q_k\ell_k\asymp 2^{-pk}k^{a-1}.
\tag{F}
\]
The mean roof \(\bar\ell>0\) is finite by exponential decay in the last expression.

Let \(\Omega_0=\mathbb N_0^{\mathbb Z}\) with its iid product law \(\nu\), and \(S\) the left shift, \((S\omega)_j=\omega_{j+1}\). Construct the explicitly normalized tower
\[
 \Omega=\{(\omega,i):\omega\in\Omega_0,\ 0\le i<\ell_{\omega_0},\ i\in\mathbb Z\},
 \qquad
 \mathbb P(A)=\frac1{\bar\ell}
  \int_{\Omega_0}\sum_{i=0}^{\ell_{\omega_0}-1}
     \mathbf1_A(\omega,i)\,\nu(d\omega).
\]
Define \(T(\omega,i)=(\omega,i+1)\) when \(i+1<\ell_{\omega_0}\), and \(T(\omega,\ell_{\omega_0}-1)=(S\omega,0)\). This is a measurable bijection with measurable inverse: decrement \(i\) if positive, otherwise map to \((S^{-1}\omega,\ell_{\omega_{-1}}-1)\). Summing over levels and using shift invariance of \(\nu\) proves \(T\) preserves the probability measure. An invariant set has a constant indicator along each tower (almost everywhere), and its indicator at level zero is invariant under the base shift; the iid shift is ergodic, so the set has probability zero or one. Thus \(T\) is ergodic as required.

The distribution of the mark seen at a stationary time is
\[
 \pi_k=\mathbb P(\omega_0=k)=q_k\ell_k/\bar\ell
 \asymp2^{-pk}k^{a-1}
 \quad(k\ge1).
\tag{G}
\]
Given \(\omega_0=k\), the level \(i\) is uniform on the \(\ell_k\) possible positions. Define the triangular profile
\[
 g(\omega,i)=
 \begin{cases}
 0,&\omega_0=0,\\
 H_k\,\min(i,2L_k-i)/L_k,&\omega_0=k\ge1.
 \end{cases}
\tag{H}
\]
It rises from zero to \(H_k\) on the first half, then falls back toward zero, with the jump from the last level to the next tower's first level completing the last downward step. The peak is exactly at \(i=L_k\). If \(k\ge1\), at least \(L_k\) of the \(2L_k\) levels have \(g\ge H_k/2\) (including all integer indices from \(\lceil L_k/2\rceil\) through \(\lfloor3L_k/2\rfloor\)); all levels have \(0\le g\le H_k\). Most importantly, for every level of this tower, including the last,
\[
 |h(\omega,i)|=|g-g\circ T|=D_k:=H_k/L_k.
\tag{I}
\]
For \(k=0\), the difference is zero. Thus both the marginal heights and slopes are exactly controlled; there are no unbounded entrance or exit jumps hidden by stationarity.

## 4. Lorentz moments of the stationary height and slope

From (G)–(H), the tail of \(g\) satisfies
\[
 \mathbb P(g>x)\asymp x^{-p}(\log x)^{a-1},\qquad x\to\infty.
\tag{J}
\]
Here is a precise dyadic verification. If \(H_{k-1}\le x<H_k\), every tower of mark less than \(k\) has height at most \(x\), hence the tail is at most \(\sum_{j\ge k}\pi_j\). Conversely, on a tower of mark \(k+2\), at least half the levels satisfy \(g\ge H_{k+2}/2>x\); the tail is therefore at least \(\pi_{k+2}/2\). The sum \(\sum_{j\ge k}2^{-pj}j^{a-1}\) is bounded above and below by constant multiples of its first term for all large \(k\): exponential decay controls the polynomial factor, uniformly after shifting \(j=k+v\). Since \(2^{k-1}\le x<2^k\) and \(\log x\asymp k\), both one-sided bounds give (J).

Similarly,
\[
 D_k\asymp2^{(p-1)k}k^{-a},\qquad
 \frac{D_{k+1}}{D_k}\ \longrightarrow\ 2^{p-1}>1.
\]
Thus the slopes are eventually strictly increasing and the ratio of successive values stays bounded above and away from one. For \(x\) large, choose \(k\) with \(D_{k-1}\le x<D_k\), beyond the finitely many earlier slopes. By (I), the tail of \(|h|\) is bounded above by \(\sum_{j\ge k}\pi_j\) and below by \(\pi_k\) (at boundary equality choose the next interval). Hence it is comparable to \(2^{-pk}k^{a-1}\). In this interval \(x\asymp2^{(p-1)k}k^{-a}\), \(\log x\asymp k\), and since \((p-1)r=p\),
\[
 \mathbb P(|h|>x)
 \asymp x^{-r}(\log x)^{-1-a(r-1)} .
\tag{K}
\]
The comparability by the nearest slope lattice point handles all \(x\), not merely dyadic subsequences. By (E), the logarithmic exponents in (J), (K) are strictly negative, so both magnitudes belong to the corresponding \(L^{q,\infty}_0\).

For a general finite \(Y\) and positive \(v<\infty\), layer cake gives the exact equivalence between the two usual Lorentz integrals:
\[
 \int_0^1 [u^{1/q}Y^*(u)]^v\,\frac{du}{u}
 =q\int_0^\infty x^{v-1}\mathbb P(|Y|>x)^{v/q}\,dx .
\tag{L}
\]
Indeed expand \(Y^*(u)^v=\int_0^{Y^*(u)}v x^{v-1}dx\), interchange nonnegative integrals, and evaluate the inner integral of \(u^{v/q-1}\) from zero to \(\mathbb P(|Y|>x)\). The low-\(x\) integral is finite automatically since the probability is at most one.

If \(s<\infty\), (J)–(L) imply
\[
 g\in L^{p,s}
 \quad\Longleftrightarrow\quad \frac{s(1-a)}p>1 .
\]
If \(t<\infty\), (K)–(L) similarly give
\[
 h\in L^{r,t}
 \quad\Longleftrightarrow\quad \frac{t(1+a(r-1))}r>1 .
\]
Both hold by the strict interval (E). If \(s=\infty\) or \(t=\infty\) the corresponding weak membership is already established from (J)/(K), with even vanishing weak tails. This proves every Lorentz-membership assertion in the theorem, including all infinite-index cases. The original strong-moment examples are also transparent: at \(s=p\), the strong \(g\) moment holds iff \(a<0\), and at \(t=r\) the strong \(h\) moment holds iff \(a>0\). Thus choosing \(-1/(r-1)<a<0\) yields the first one-sided replacement failure, choosing \(0<a<1\) yields the second, and choosing \(a=0\) yields both weak \(L_0\) spaces but neither strong moment. The strict choices in (E) make both weak tails vanish even when just one moment is strongly integrable.

## 5. Infinite LIL-normalized peaks

At a stationary tower origin, the base distribution is length-biased in the single coordinate \(\omega_0\), since its density relative to \(\nu\) is \(\ell_{\omega_0}/\bar\ell\). Therefore the future marks \(\omega_1,\omega_2,\ldots\) retain their iid original law, independent of the biased origin and level. This is immediate from the product structure, and is why independent Borel–Cantelli is valid for future excursions despite the stationary origin.

Under the original iid mark law,
\[
 \mathbb P(H_{K_j}>x)\asymp x^{-2}(\log x)^{-1}\qquad(x\to\infty).
\tag{M}
\]
Indeed if \(2^{k-1}\le x<2^k\), sum \(q_j=4^{-j}/j\) over \(j\ge k\) for the upper bound, and retain \(q_{k+1}\) for the lower bound. Again the sum is comparable to its first term and \(\log x\asymp k\).

Fix a positive integer \(M\). For all sufficiently large \(j\), (M) gives
\[
 \mathbb P\!\left(H_{K_j}>M\sqrt{j\log\log j}\right)
 \ge \frac{c_M}{j\log j\,\log\log j}
\]
for a constant \(c_M>0\). The series on the right diverges (integrate \(1/(x\log x\log\log x)\)). The events are independent, so the second Borel–Cantelli lemma gives infinitely many such \(j\) almost surely. Take the intersection over \(M=1,2,\ldots\).

Write the stationary initial level as \(i_0\) and mark as \(k_0=\omega_0\). For each future mark \(K_j=\omega_j\), \(j\ge1\), the time of its peak is
\[
 n_j=(\ell_{k_0}-i_0)+\sum_{v=1}^{j-1}\ell_{K_v}+L_{K_j}.
\]
This formula also gives the first level of a zero-height tower when \(K_j=0\). The offset is finite almost surely. From (F), the roof lengths have finite mean \(\bar\ell\), so by the strong law \(\frac1j\sum_{v<j}\ell_{K_v}\to\bar\ell\). Moreover \(\ell_{K_j}/j\to0\) almost surely, by subtracting consecutive partial sums divided by their respective indices in the strong law. Since \(0\le L_{K_j}\le\ell_{K_j}\), we have \(n_j/j\to\bar\ell\in(0,\infty)\) almost surely. In particular \(\log\log n_j/\log\log j\to1\). At the peak, \(g(T^{n_j}(\omega,i_0))=H_{K_j}\). Thus independent peaks along the random time clock satisfy
\[
 \limsup_{n\to\infty}
 \frac{g\circ T^n}{\sqrt{n\log\log n}}
 \ge
 \limsup_{j\to\infty}
 \frac{H_{K_j}}{\sqrt{n_j\log\log n_j}}=\infty
 \quad\text{almost surely}.
\]
The initial \(g\) is a finite random variable, and \(S_n(h)=g-g\circ T^n\). Hence normalized partial sums have lower limit \(-\infty\). Since \(g\ge0\), the upper limit is at most zero. At each future tower entrance the value of \(g\) is exactly zero; these times tend to infinity because every roof is at least one, so along them \(S_n(h)=g\) and the upper limit is exactly zero. This proves (C) and completes the necessity proof, even under the stronger vanishing-tail weak conditions.

In particular the products in Section 2 are not forced to have finite expectation below the Lorentz boundary. This does not conflict with the source's final Theorem 2.1: that theorem already gives preservation of the weak invariance principle for both weak-0 moments, and our example shows the same hypothesis cannot provide the LIL.


The journal article's LIL definition allows an arbitrary finite normalization constant, so the zero martingale suffices. For the preprint convention in which the baseline limits are \(+1\) and \(-1\), take the product of this tower system with a two-sided independent Bernoulli shift. The product remains ergodic because the Bernoulli shift is mixing. Let \(m\) be the coordinate Rademacher variable divided by \(\sqrt{2}\), using the past filtration of the shift enlarged by the entire independent tower. Then \((m\circ T^j)_j\) is a square-integrable stationary martingale difference sequence, and the classical iid LIL gives the limits \(+1,-1\) with the normalization \(\sqrt{n\log\log n}\). Its normalized sums are almost surely eventually bounded, so the limit inferior of the normalized sums of \(m+h\) is still \(-\infty\). All the height and slope distributions are unchanged.

## Related work and scope

Volný and Samek (2000), [On the invariance principle and the law of iterated logarithm for stationary processes](https://doi.org/10.1142/9789812792167_0034), pp. 424–438, established the transfer criterion explicitly cited in Giraudo's Theorem 1.2. The strong conjugate LIL, strict-subcritical counterexamples, and the final critical weak-tail weak invariance principle are due to Giraudo (2015/2016). His [2017 Rouen lecture](https://irma.math.unistra.fr/~giraudo/Exposes/2016_17/Giraudo_Rouen_2017.pdf#page=27) retains the strong conjugate sufficient condition, separately from the strict-subcritical obstruction. Glynn and Whitt (1993), [Limit theorems for cumulative processes](https://doi.org/10.1016/0304-4149(93)90019-Z), Theorem 1, Remark 3.5 and §6.2, established the general regenerative LIL dependence on the maximum within cycles, including a two-step zero-sum cycle example. These ideas and the classical rearrangement, Hölder, and Birkhoff arguments are credited. The variable-duration height law and logarithmic corrections give the exact joint Lorentz boundary. No claim is made for every prescribed aperiodic transformation, or for a new weak invariance principle. The full primary Volný–Samek chapter was unavailable, so its transfer criterion is credited as reported explicitly by Giraudo. No absolute historical firstness is asserted.

## AI Usage

OpenAI Dot developed the sharp criterion, regenerative counterexamples and manuscript.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the proof, both exact original formulations, and related work. No formal proof-assistant verification or human review is claimed.
