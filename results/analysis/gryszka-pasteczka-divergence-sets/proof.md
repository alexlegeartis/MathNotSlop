For a nondegenerate interval $I$ and a nondecreasing sequence of real continuous functions $f_n$, write $D(f)=\{x:\lim_n f_n(x)=+\infty\}$. Gryszka and Pasteczka (Gryszka and Pasteczka 2020, 8), (Gryszka and Pasteczka 2022, sec. 3.3) ask for a full characterization of the family $\Omega(I)$ of possible $D(f)$, and of the subfamily $\Omega_0(I)$ obtained by requiring $\lim_n\int_x^y f_n=+\infty$ whenever $x<y$ in $I$. The latter condition comes from the study of quasi-arithmetic means (Pasteczka 2016).

# Classification

**Theorem.** $\Omega(I)$ consists of all relative $G_\delta$ subsets of $I$, and $\Omega_0(I)$ consists of all dense relative $G_\delta$ subsets.



*Proof.* We have $D(f)=\bigcap_{m\ge1}\bigcup_n\{f_n>m\}$. If $D(f)$ misses a nonempty open subinterval, that subinterval is covered by the relatively closed sets $\bigcap_n\{f_n\le m\}$, $m\ge1$. Baire gives a smaller open subinterval with a common upper bound for all $f_n$, which rules out divergent integrals there.

Conversely, let $E=\bigcap_{j\ge1}V_j$ with $V_j$ decreasing relatively open sets. For finite $c_j\ge1$ set $$F=\sum_{j\ge1}c_j{\mathbf 1}_{V_j},\qquad
 f_n(x)=\sum_{j=1}^n c_j
 \min\{1,n\,\operatorname{dist}(x,I\setminus V_j)\},$$ where the factor is $1$ when the complement is empty. The $f_n$ are continuous and increase to $F$, by taking limits on finite subsums. At each point off $E$ only finitely many summands of $F$ are nonzero; on $E$ its value is infinity.

If $E$ is dense, enumerate a countable base of nonempty bounded relative intervals $B_i$. For each $j$ choose $c_j$ so $c_j|V_j\cap B_i|\ge1$ for $i\le j$, using that each intersection is nonempty relatively open. Each nondegenerate subinterval contains a $B_i$; by monotone convergence its limit integral is infinite. ◻



The same proof extends to complete separable metric spaces with a locally finite Borel measure positive on every nonempty open set, using all nonempty opens as the integral test sets. For necessity use a smaller finite-measure open inside the Baire open set; for sufficiency use a basis of finite-measure opens. This gives the analogous Euclidean open-domain classification in all dimensions.

# Weakening monotonicity

The authors also ask if monotonicity can be relaxed. The two classifications are unchanged if $f_n$ has an extended-real limit at each point, or more generally if $f_n(x)$ is either bounded above or tends to $+\infty$ at each point. Both necessity arguments use only this weaker condition and the sufficiency construction is increasing.

With no such restriction both families enlarge. Enumerate a countable dense set as distinct points $q_i$. Let $d_n>0$ be the least pairwise distance among the first $n+1$ points and take $r_n<\min(1/n,d_n/4)$. Define $f_n$ as a sum of nonnegative continuous triangular peaks centered on $q_1,\dots,q_n$, with radius $r_n$, height at least $n$, and integral at least $n$ each. Peaks at different centers on consecutive levels have disjoint supports. A point eventually in the positive set of $f_n$ must therefore stay with one center forever, and the shrinking radii force it to be that center. Each center is indeed a divergence point. This gives $D(f)=\{q_i:i\ge1\}$, which is not a $G_\delta$ by Baire. Every nondegenerate interval contains a center in its interior and eventually the whole associated peak, so the interval integrals still diverge. We do not classify the enlarged families.

#### Related work.

The integral criterion of (Pasteczka 2016) motivates the max-family condition but does not classify the divergence sets. Gryszka and Pasteczka construct families with prescribed Hausdorff dimension (Gryszka and Pasteczka 2022). The ordinary representation above is the standard lower-semicontinuous construction; the weights enforce integral divergence without adding any points to the exact divergence set.

# AI Usage

A research agent located the question, constructed the weighted realization and consecutive-peak example, and drafted the note.

# AI Reviewers

A separate reviewing agent checked the original definitions, both classification directions, the metric extension, and the distinct monotonicity conventions.





Gryszka, Karol, and Paweł Pasteczka. 2020. “On the $L^1$ and Pointwise Divergence of Continuous Functions.” <https://arxiv.org/abs/2007.12752>.





———. 2022. “On the $L^1$ and Pointwise Divergence of Continuous Functions.” *Periodica Mathematica Hungarica*. <https://doi.org/10.1007/s10998-022-00500-7>.





Pasteczka, Paweł. 2016. “Limit Properties in a Family of Quasi-Arithmetic Means.” *Aequationes Mathematicae* 90: 773–85. <https://doi.org/10.1007/s00010-015-0398-3>.




