# The question

All bodies are compact, convex, symmetric about the origin, and have nonempty interior. Denote the unit ball by $B_n$, volume by $|\cdot|$, and polarity with respect to the origin by $K^\circ$. For $A_0=K$ and $H_0=T$, Milman and Rotem define $$A_{i+1}=\tfrac12(A_i+H_i),\qquad
 H_{i+1}=\bigl(\tfrac12(A_i^\circ+H_i^\circ)\bigr)^\circ.$$ Both sequences have the same Hausdorff limit, denoted $G(K,T)$ (Milman and Rotem 2017, Theorem 6). This is the arithmetic–harmonic geometric mean, not the logarithmic mean.

Their §9, Problem 5 asks for the asymptotic behavior of $g_n=\inf_{K,T}|G(K,T)|/\sqrt{|K|\,|T|}$. Their §6 gives $g_n\ge n^{-n/2}$ and asks whether one can improve this to $c^n$ for an absolute $c>0$. Example 12 of their paper already shows $g_2\le\pi/4$ by using reciprocal rectangles.



**Theorem 1**. *For every $n\ge1$, $$g_n=\frac{\kappa_n}{2^n}
 \sim \frac{1}{\sqrt{\pi n}}\left(\frac{\pi e}{2n}\right)^{n/2}.$$ More precisely, for each $\varepsilon>0$ there are reciprocal coordinate boxes $K=\prod_i[-a_i,a_i]$ and $T=\prod_i[-a_i^{-1},a_i^{-1}]$ with $B_n\subseteq G(K,T)\subseteq(1+\varepsilon)B_n$.*



# The lower bound

Let $E_K\subseteq K$ be the John ellipsoid and likewise let $E_T\subseteq T$. Ball’s maximum-volume-ratio theorem for origin-symmetric bodies gives $$\frac{|E_K|}{|K|}\ge \frac{\kappa_n}{2^n},
  \qquad
  \frac{|E_T|}{|T|}\ge \frac{\kappa_n}{2^n};$$ the cube has the largest ratio of body volume to John-ellipsoid volume (Ball 1991, sec. 1 and Theorem 6, $p=\infty$). The mean is monotone in both arguments and satisfies $|G(E_K,E_T)|=\sqrt{|E_K|\,|E_T|}$ for arbitrary ellipsoids (Milman and Rotem 2017, Propositions 8 and 17). Thus $|G(K,T)|\ge (\kappa_n/2^n)\sqrt{|K|\,|T|}.$

# The sharp upper bound

For reciprocal boxes, $K^\circ\subseteq T$, by the formula $K^\circ=\{x:\sum_i a_i|x_i|\le1\}$. Therefore $B_n=G(K,K^\circ)\subseteq G(K,T)$ by monotonicity and (Milman and Rotem 2017, Proposition 9). Also $\sqrt{|K|\,|T|}=2^n$. We prove by induction that reciprocal boxes make the mean arbitrarily close to $B_n$ from outside. Unit intervals suffice in dimension one.

Fix a small $\eta>0$. In dimension $n-1$, choose reciprocal boxes $K',T'$ with mean contained in $(1+\eta/2)B_{n-1}$. Write $A_i',H_i'$ for their iterates. Choose $i_0$ so $A_i'\subseteq (1+\eta)B_{n-1}$ for $i\ge i_0$, and fix $j>i_0$ with $2^{i_0-j}\le\eta$. Now append a coordinate: $$K=K'\times[-R,R],\qquad
 T=T'\times[-R^{-1},R^{-1}],\qquad R\ge1.$$ The iterates remain invariant under all coordinate sign changes. Their projection onto the horizontal subspace therefore equals their central section there: average a point with its last-coordinate reflection. Arithmetic averaging commutes with these projections. Harmonic averaging commutes with the sections because the gauge $p_C(x)=\inf\{t>0:x\in tC\}$ satisfies $p_{H_{i+1}}=(p_{A_i}+p_{H_i})/2$, and gauges restrict to subspaces. Consequently the horizontal projections are exactly $A_i',H_i'$. The vertical projections likewise coincide with their sections. Their half-widths are $d_i$ and $d_i^{-1}$, since the ordinary scalar arithmetic and harmonic means preserve the product of the two widths. Here $$d_0=R,\qquad d_{i+1}=\tfrac12(d_i+d_i^{-1}),\qquad
  \lim_{R\to\infty}\frac{d_j}{R2^{-j}}=1$$ for each fixed $j$, by induction.

Put $a=1+\eta$, $q=R2^{-j}$, and $c=(1-2^{i_0-j})/a$. The projections give $A_j\subseteq Z:=aB_{n-1}\times[-d_j,d_j]$. For a horizontal vector $u$ and vertical coordinate $z$, the gauge recurrence gives $$p_{H_j}(u,z)=2^{-j}p_T(u,z)+
    \sum_{i=0}^{j-1}2^{i-j}p_{A_i}(u,z)
  \ \ge\ q|z|+c\|u\|_2.$$ Indeed $p_T(u,z)\ge R|z|$, and for $i\ge i_0$, $p_{A_i}(u,z)\ge p_{A_i'}(u)\ge \|u\|_2/a$ by horizontal projection. The lower bound on the gauge says $H_j\subseteq UZ^\circ$ for $U=\operatorname{diag}(a/c,\ldots,a/c,d_j/q)$: the gauge of $Z^\circ$ is $a\|u\|_2+d_j|z|$, which becomes $c\|u\|_2+q|z|$ after applying $U^{-1}$ to the argument.

Starting the iteration at $A_j,H_j$ leaves its limit unchanged. By monotonicity and (Milman and Rotem 2017, Proposition 9(2)), $$G(K,T)=G(A_j,H_j)
     \subseteq G(Z,UZ^\circ)=U^{1/2}B_n.$$ The horizontal squared semiaxis $a/c=a^2/(1-2^{i_0-j})$ is arbitrarily close to $1$ if $\eta$ is small. The vertical one $d_j/q$ tends to $1$ as $R$ grows with $j$ fixed. Given $\varepsilon>0$, choose $\eta$, then $i_0,j$, then $R$, so that both semiaxes are at most $1+\varepsilon$, completing the induction. Taking $\varepsilon$ to zero proves the sharp upper bound for $g_n$; Stirling’s formula gives the displayed asymptotic. In particular $g_n^{1/n}\to0$. This is an infimum statement, not a characterization of attainment.

# AI Usage

OpenAI Dot developed the reciprocal-box induction, identified the matching Ball lower bound, checked the primary sources and related work, and drafted the proof.

# AI Reviewers

An independent OpenAI reviewer checked both volume bounds, the section and projection identities, the gauge inequalities, and the order of limits in the box construction.





Ball, Keith. 1991. “Volume Ratios and a Reverse Isoperimetric Inequality.” *Journal of the London Mathematical Society* 44 (2): 351–59. <https://doi.org/10.1112/jlms/s2-44.2.351>.





Milman, Vitali, and Liran Rotem. 2017. “Non-Standard Constructions in Convex Geometry: Geometric Means of Convex Bodies.” In *Convexity and Concentration*, edited by Eric Carlen, Mokshay Madiman, and Elisabeth M. Werner, 161:361–90. The IMA Volumes in Mathematics and Its Applications. Springer. <https://doi.org/10.1007/978-1-4939-7005-6_12>.




