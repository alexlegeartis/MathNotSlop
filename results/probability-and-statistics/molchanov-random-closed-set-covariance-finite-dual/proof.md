# A finite-inequality characterization of stationary random closed-set covariances (2005)

## Exact source

Ilya Molchanov, *Theory of Random Sets*, Springer (2005), first edition DOI 10.1007/1-84628-150-4, Chapter 1, §1.1, printed p. 24 / PDF p. 40, Open Problem 1.35: “Characterise those functions that may appear as covariances (or variograms) of stationary random closed sets.” Primary entire book indexed text with exact question and nearby definitions: https://www.nzdr.ru/data/media/biblio/kolxoz/M/MD/Molchanov%20I.%20Theory%20of%20Random%20Sets%20%28ISBN%20185233892X%29%28Springer%2C%202005%29%28501s%29_MD_.pdf#page=40 . The book uses the uncentered two-point function \(\Sigma(h)=P(0,h\in X)\), with \(p=\Sigma(0)=P(0\in X)\), and variogram \(\gamma(h)=p-\Sigma(h)\). It explicitly concerns the Euclidean stationary setting, any dimension, and states covariance continuity, then gives necessary indicator inequalities. 

Independently, the author and Raphaël Lachièze-Rey explicitly repose the same difficulty in *Regularity conditions in the realisability problem in applications to point processes and random closed sets*, arXiv:1102.1950v1 PDF p. 4 (2011): https://arxiv.org/pdf/1102.1950v1#page=4 . Their final paper *Regularity conditions in the realisability problem with applications to point processes and random closed sets*, Ann. Appl. Probab. 25(1) (2015), 116–149, DOI 10.1214/13-AAP990, cites earlier arbitrary binary field characterizations and asks the upper-semicontinuous indicator version on p. 118, explicitly distinguishing closed-set realizations. Final primary indexed full journal: https://fileserver-az.core.ac.uk/download/pdf/33089313.pdf#page=3 (final arXiv:1102.1950v5). The 2011/2015 reprise is broader because it also considers the nonstationary topological problem; we resolve precisely the stationary Euclidean question of 2005, not the full nonstationary extension.

The paper's §4.1 (final Example 4.3 Eq. 4.1) gives the finite quadratic positivity characterization for arbitrary binary fields, with no upper semicontinuity. §§4.2–4.4 address specific closed subclasses, including Theorem 4.7 in the final paper (Theorem 4.8, p. 29, v1 preprint), which gives an exact realizability criterion with a finite expected regularity modulus for sets with a positive common dilation radius. Its class \(\mathcal F_0=\bigcup_{\epsilon>0}\{F^\epsilon:F\text{ closed}\}\) is more restrictive than arbitrary closed realizations. Their §5 Theorem 5.1 characterizes contact distributions (ball hitting probabilities), not joint covariance plus local closure of arbitrary stationary sets. These are close and important prior ingredients, not claimed novel.

Here is a necessary-and-sufficient criterion that uses only the candidate covariance data evaluated on a fixed countable dense grid, finite maxima over subsets of explicit finite grids, real (equivalently rational) multiplier tests, and an integer sequence. In particular it does not quantify an unknown random set, a probability measure on an infinite product, globally consistent unknown finite-dimensional laws, or an unknown capacity functional. It uses no geometric thickness, finite perimeter, boundedness, regular-closedness or uniform positive dilation-radius assumption. It is an exact characterization, not a claim of a finite-time decision algorithm or a short list of inequalities.

## 1. The data-only finite inequalities

Fix a positive integer \(d\), use the Euclidean norm on \(\mathbb R^d\), and set \(D=\mathbb Q^d\). Choose any deterministic increasing sequence of finite subsets \(F_N\subseteq D\), \(N\ge1\), containing \(0\) and exhausting \(D\). For definiteness one can take \(F_N=\{i/N!:i\in\mathbb Z^d,\ \|i\|_\infty\le N\,N!\}\). These sets are nested: divisibility by the next factorial gives inclusion of the old lattice and the spatial box increases. 

For each \(N\) let \(\mathcal T_N\) be the finite list of all triples \((A,B,v)\) with \(\varnothing\ne A\subseteq F_N\), \(B\subseteq A\), and rational vector \(v\) satisfying \(A+v\subseteq F_N\). This is finite since an image of any fixed element of \(A\) determines \(v\); it includes all pattern translation equalities that can be tested within \(F_N\). For any subset \(S\subseteq F_N\) define the following deterministic, explicitly computable numbers:
\[
 U_{xy}(S)=1_{\{x,y\in S\}},\qquad (x,y\in F_N),
\]
\[
 V_{A,B,v}(S)=1_{\{S\cap A=B\}}-1_{\{S\cap(A+v)=B+v\}},
 \qquad ((A,B,v)\in\mathcal T_N).
\]
For a strictly increasing sequence of positive integers \(m_1<m_2<\cdots\), write \(r_k=1/m_k\). For \(1\le k\le N\) define the local defect
\[
 W_{N,k}(S)=1_{\{0\notin S,\ S\cap B(0,r_k)\ne\varnothing\}}.
\]
Use the open Euclidean ball \(B(0,r)=\{z:\|z\|<r\}\).

**Theorem.** A real-valued function \(C:\mathbb R^d\to\mathbb R\) is the uncentered covariance \(C(h)=P(0,h\in X)\) of a stationary random closed subset \(X\) of \(\mathbb R^d\) if and only if the following two purely data-based conditions hold.

(i) \(C\) is continuous on \(\mathbb R^d\), and \(0\le C(0)\le1\).

(ii) There exists a strictly increasing sequence of positive integers \((m_k)\) such that, for every \(N\ge1\), every real array \((a_{xy})_{x,y\in F_N}\), every real array \((b_{A,B,v})_{\mathcal T_N}\), and every array of nonnegative reals \((c_k)_{1\le k\le N}\),
\[
\begin{split}
 \sum_{x,y\in F_N}a_{xy}C(y-x)-\sum_{k=1}^N2^{-k}c_k
 \ \le\ 
 \max_{S\subseteq F_N}\bigg\{
 &\sum_{x,y\in F_N} a_{xy} U_{xy}(S) \\
 &+\sum_{(A,B,v)\in\mathcal T_N} b_{A,B,v}V_{A,B,v}(S)
 -\sum_{k=1}^N c_k W_{N,k}(S)
 \bigg\}.
\end{split}
\tag{1}
\]
The right side is a finite maximum of explicitly specified linear combinations of zeros, ones and minus ones. In (ii) it suffices to test rational multipliers, by continuity of a finite maximum in all its coefficients. The integer sequence is a common small-distance tolerance, chosen once for the candidate \(C\); it is not chosen afresh for each finite test. There are no unspecified joint-distribution entries in (1). For each \(N\), (1) can equivalently be tested by one finite linear feasibility problem (described below); the quantification over tolerances is the only outer existential except for the scalar \(p\) in the variogram version.

For a proposed variogram \(\gamma:\mathbb R^d\to\mathbb R\), the exact criterion is \(\gamma(0)=0\) and existence of a single \(p\in[0,1]\) such that \(C=p-\gamma\) satisfies (i)–(ii). This follows because (1) with diagonal terms forces \(p=C(0)=P(0\in X)\). If one instead uses a centered covariance with specified coverage \(p\), substitute \(C=p^2+C_{\rm centered}\); without specified coverage, ask for some \(p\in[0,1]\). These cover both meanings of covariance without changing the source normalization.

### 2. Finite feasibility and the explicit dual

For a fixed \(N\) and radii \(r_1,\ldots,r_N\), consider the finite variables \(w_S\), one for every \(S\subseteq F_N\). Impose
\[
\begin{gathered}
 w_S\ge0,\quad\sum_{S\subseteq F_N}w_S=1,\\
 \sum_Sw_SU_{xy}(S)=C(y-x)\quad(x,y\in F_N),\\
 \sum_Sw_SV_{A,B,v}(S)=0\quad((A,B,v)\in\mathcal T_N),\\
 \sum_Sw_SW_{N,k}(S)\le2^{-k}\quad(1\le k\le N).
\end{gathered}
\tag{2}
\]
There are only finitely many variables and constraints. The theorem's dual criterion (1) is equivalent to feasibility of (2) for this \(N\).

Indeed if (2) holds, the weighted average of the expression on the right of (1) is at least the left side, since each \(c_k\ge0\). Conversely, let \(E(S)\) be the vector of all \(U_{xy}\) and all \(V_{A,B,v}\), and let \(W(S)\) be the vector of all \(W_{N,k}\). Let \(u=(C(y-x),0_{\mathcal T_N})\), and let \(z=(2^{-1},\dots,2^{-N})\). Feasibility (2) is exactly the membership
\[
 (u,z)\in
 \operatorname{conv}\{(E(S),W(S)):S\subseteq F_N\}
       +(\{0\}\times\mathbb R_+^N),
\tag{3}
\]
where the second term is the set of allowable slack vectors for the inequalities. The convex hull of finitely many points is compact. Its sum with the displayed closed cone is closed: from a convergent sequence \(a_j+b_j\) with \(a_j\) in the compact hull and \(b_j\) in the cone, a convergent subsequence of \(a_j\) gives a convergent subsequence of \(b_j\), whose limit remains in the cone. If (3) fails, the finite-dimensional separation theorem gives a real linear functional at \((u,z)\) strictly exceeding its supremum on the closed convex set in (3). Its coefficients on the last \(N\) coordinates must be nonpositive, or the supremum along the slack cone would be \(+\infty\). Write those coefficients as \(-c_k\), \(c_k\ge0\), and the other coefficients as \(a,b\). The supremum over the hull is the maximum over its listed finite generators, and adding the cone does not increase it. This contradicts (1). The finite dual equivalence is proved.

This dual eliminates even the finite distribution weights from the criterion (1). Nothing in (1) presupposes consistency of laws at different grid sizes. We will obtain it from compactness and the single sequence of regularity bounds.

## 3. Necessity

Let \(X\) be any stationary random closed set. Recall that randomness means measurability for hits of open sets (the Effros sigma-algebra); in Euclidean space this is the Borel sigma-algebra of the closed-set Fell topology. The membership indicator \(1_{\{x\in X(\omega)\}}\) is jointly measurable: the random distance \(d(x,X)\) is a jointly measurable function (continuous in \(x\) for nonempty \(X\), measurable for fixed \(x\) from open hits; assign infinity for empty set), and membership is equivalent to distance zero.

First its covariance \(C\) is continuous, including for closed sets whose boundaries have positive volume. To prove this without making a boundary regularity assumption, let \(I_\omega(x)=1_{\{x\in X(\omega)\}}\). For \(h\to0\), local \(L^1\)-continuity of translations of the bounded measurable function \(I_\omega\) gives
\[
 \int_{[0,1]^d}|I_\omega(x+h)-I_\omega(x)|\,dx\to0
\]
for each realization. For example restrict \(I_\omega\) to a larger bounded box containing all the translated unit boxes for small \(h\), use the ordinary \(L^1(\mathbb R^d)\) translation continuity of that truncated function, and bound the local integral by its global \(L^1\) difference. The integrals are at most one. Dominated convergence, joint measurability and stationarity yield
\[
 P(I(h)\ne I(0))
 =E\int_{[0,1]^d}|I_\omega(x+h)-I_\omega(x)|\,dx\to0.
\tag{4}
\]
Then \(|C(u+h)-C(u)|\le E|I(u+h)-I(u)|=P(I(h)\ne I(0))\) for every \(u\); hence \(C\) is continuous everywhere. Obviously \(C(0)=P(0\in X)\in[0,1]\).

For every sample closed set missing \(0\), there exists a positive-radius open ball at \(0\) which also misses the set. Thus the events
\[
 \{0\notin X,\ X\cap B(0,r)\ne\varnothing\}
\]
decrease to the empty event when \(r\downarrow0\). Their probabilities tend to zero. Choose a strictly increasing sequence \(m_k\) so that each \(r_k=1/m_k\) has event probability at most \(2^{-k}\); this is possible by continuity from above of probability and by making subsequent \(m_k\) sufficiently large. This choice is independent of \(N\). For each grid let \(w_S=P(X\cap F_N=S)\). Covariance and stationarity give the equalities in (2), and the finite-grid event in its inequalities is contained in the corresponding whole-ball event just bounded. Therefore (2) is feasible at every \(N\) and (1) follows.

## 4. Sufficiency: diagonal compactness followed by closure

Conversely assume (i) and (ii), with one suitable integer sequence. The already proved finite dual equivalence yields, for each \(N\), a nonnegative vector \(w^{(N)}\) satisfying (2); no cross-\(N\) consistency is assumed. Regard it as the probability law of a configuration \(Y^{(N)}\in\{0,1\}^D\), by choosing \(S\) using \(w^{(N)}\), setting the occupied sites of \(F_N\) to \(S\), and all other coordinates to zero.

Because \(D\) is countable, \(\{0,1\}^D\) with product topology is compact metrizable. An elementary diagonal subsequence argument on the countable set of cylinder events gives convergence of all finite cylinder probabilities along \(N_j\to\infty\). For clarity, exhaust \(D\) by \(F_M\); the marginal distributions on \(\{0,1\}^{F_M}\) form a compact finite-dimensional simplex. Successively choose subsequences converging for each \(M\), then diagonalize. For every \(M'\ge M\) the limiting marginal from \(F_{M'}\), restricted to \(F_M\), equals the limiting one from \(F_M\) by continuity of finite summations. These consistent finite distributions define a probability law on \(\{0,1\}^D\) by the countable Kolmogorov extension theorem. Denote the resulting random coordinate field by \(Y=(Y_x)_{x\in D}\). Equivalently take a weakly convergent subsequence of the original laws on the compact product space.

For any \(x,y\in D\), both eventually lie in \(F_{N_j}\), so their pair moment equality in (2) passes to the limit:
\[
 E Y_xY_y=C(y-x).
\tag{5}
\]
The same argument for any finite \(A\subseteq D\), \(B\subseteq A\) and any \(v\in D\) yields
\[
 P(\{x\in A:Y_x=1\}=B)
 =
 P(\{x\in A+v:Y_x=1\}=B+v).
\tag{6}
\]
Indeed \(A\) and its translate eventually lie in every \(F_{N_j}\) and the associated triple is present in the finite LP. Hence the entire rational binary field is stationary under rational translations (equality on all cylinder events characterizes the probability law).

The local-defect conditions also pass to the countable limit, but we must do so one finite event at a time. Fix integers \(k,M\). For every \(N\ge\max(k,M)\), the event
\[
 \{Y^{(N)}_0=0,\ \exists x\in F_M\cap B(0,r_k):Y^{(N)}_x=1\}
\]
is contained in the event with \(F_N\) in place of \(F_M\), whose probability is at most \(2^{-k}\) by (2). The event on the smaller finite grid is a cylinder event, so its probability bound passes to the limiting law. Then let \(M\to\infty\), using monotone convergence of the events to give
\[
 P(Y_0=0,\ \exists x\in D\cap B(0,r_k):Y_x=1)\le2^{-k}.
\tag{7}
\]
Every radius in (7) is fixed through the grid limit; this is precisely where a radius sequence uniform in \(N\) is required. Because \(r_k\downarrow0\), a zero at the origin surrounded by arbitrarily close rational occupied sites would belong to all the events in (7), so its probability is zero. By rational stationarity (6) the same holds at each rational site \(a\in D\), with balls centered at \(a\). As \(D\) is countable, almost surely none of its zero sites lies in the closure of its occupied sites. In other words, simultaneously for every \(a\in D\),
\[
 1_{\{a\in\overline{\{x\in D:Y_x=1\}}\}}=Y_a.
\tag{8}
\]

Define \(X=\overline{\{x\in D:Y_x=1\}}\) in \(\mathbb R^d\), including the possibility of the empty set. This is a random closed set, since for every open \(G\subseteq\mathbb R^d\),
\[
 \{X\cap G\ne\varnothing\}
 =\bigcup_{x\in D\cap G}\{Y_x=1\}
\]
is measurable. The equality holds because an open set meeting a closure contains a point of the original set. By (8) the closure leaves every rational indicator unchanged almost surely. By (5) its pair probabilities at rational points are the prescribed \(C(y-x)\).

It remains to show genuine stationarity under real translations and all-real covariance equality, not merely rational stationarity. Closure commutes exactly with rational translations because \(D+v=D\) for \(v\in D\). Thus (6) and measurability of the closure map imply \(X+v\) has the same law as \(X\) for every rational \(v\). Translation of a closed set is jointly continuous for convergence of the translation vector and the Fell topology on closed subsets of Euclidean space; only continuity in the vector for fixed set is needed here. To verify the latter, if a translated limit set meets an open \(G\), the same chosen point shifted by sufficiently close vectors remains in \(G\); if the limit set misses a compact \(K\), closedness and compactness give positive distance between them (the empty set is trivial), so sufficiently small translating perturbations still miss \(K\). These are the open-hit and compact-miss subbasic neighborhoods of the Fell topology.

For any \(z\in\mathbb R^d\), choose rationals \(v_j\to z\). Then \(X+v_j\to X+z\) almost surely in the Fell topology. Since this is metrizable on the closed subsets of \(\mathbb R^d\), bounded continuous functions determine probability measures there. Dominated convergence and equality of the rational-translate laws imply the law of \(X+z\) equals that of \(X\). This proves full real stationarity.

The necessity argument (4) now applies to this constructed stationary closed set without any assumption about its boundary, so its real covariance \(C_X(z)=P(0,z\in X)\) is continuous. By (5)/(8) it equals \(C\) on the dense rational grid. By (i) \(C\) is continuous as well, hence \(C_X=C\) on all of \(\mathbb R^d\). This completes the exact characterization.

## 5. Scope, interpretation and comparison

The finite binary indicator feasibility (quadratic positivity) alone treats arbitrary indicator fields as in McMillan/Shepp and Lachièze-Rey–Molchanov's final Eq. (4.1). The additional finite constraints measure the chance of an unoccupied site having any occupied rational site nearby; ordinary bivariate continuity is not used as a pathwise upper-semicontinuity assertion. Taking a single decreasing radius sequence uniform over all grid sizes forces actual closure at all rational sites, and the rational stationarity gives real stationarity via the Fell topology. The dual replaces the unspecified finite probabilities with explicit finite maxima, so the criterion has no hidden infinite probability-law hypothesis. The data-only quantification over one sequence of positive integers need not be decidable effectively or by any finite cutoff; no such algorithm is claimed.

This does not assert a simple finite list of inequalities, a novel general separation theorem, the sufficiency of Matheron's stated hypermetric constraints alone, or the nonstationary upper-semicontinuous random field problem on arbitrary spaces. The characterization covers every stationary random closed set in the Euclidean setting of the exact 2005 question, including sets with positive-volume boundaries or empty interior. The constructed closed set may discard zero-volume details of a possible original model; only the prescribed pair probabilities are required, and no uniqueness is asserted.


## Related work and scope

McMillan and Shepp established finite-positivity criteria for arbitrary binary fields, as discussed in [Lachièze-Rey and Molchanov (2015)](https://doi.org/10.1214/13-AAP990), Example 4.3, Eq. (4.1). Their final Theorem 4.7 treats random closed sets under a positive dilation-radius regularity condition; Theorem 5.1 addresses contact distributions, not the combined covariance and closure requirement. [Lachièze-Rey (2013), §2.1](https://arxiv.org/abs/1301.4402v1) refutes the finite Matheron conjecture. [Galerne and Lachièze-Rey (2015), Theorem 7](https://arxiv.org/abs/1405.6333v3) treat stationary random closed sets with finite specific perimeter in dimension one; this is a related restricted case. Classical separation, diagonal extension and translation continuity are credited. The full relevant chapter of [Molchanov's second edition (2017)](https://doi.org/10.1007/978-1-4471-7349-6) was unavailable, but [Lachièze-Rey's 2019 habilitation, p. 93](https://helios2.mi.parisdescartes.fr/~rlachiez/recherche/theses/hdr_LachiezeRey.pdf#page=93) reposes the stationary upper-semicontinuous indicator problem after that edition. No earlier matching unrestricted criterion was identified in the sources checked. This is not an absolute firstness claim. The characterization involves countably many finite tests and one integer sequence; there is no claim of finite-time decidability.

## AI Usage

OpenAI Dot developed the finite criterion, duality and closure arguments, and manuscript.

## AI Reviewers

A separate OpenAI Dot mathematical research agent independently checked the proof, exact original and related work. No formal proof-assistant verification or human review is claimed.
