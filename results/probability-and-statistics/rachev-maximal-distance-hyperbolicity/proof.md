# The question

Let $(U,d)$ be a separable metric space and $P,Q$ Borel probability measures with finite first moments. Define $$M(P,Q)=\sup_{\pi:\,\pi_1=P,\,\pi_2=Q}\int d(x,y)\,d\pi,
 \qquad
 R(P,Q)=\sup_{\rho:\,\rho_1+\rho_2=P+Q}\int d(x,y)\,d\rho.$$ Rachev (Rachev 1991, Open Problem 8.1.1, Eq. 8.1.25) asks whether these quantities agree on arbitrary separable metric spaces, beyond the real-line case. This question is repeated in (Rachev et al. 2013, Open Problem 8.2.1, Eq. 8.2.25), where the two constraints are given explicitly in Eqs. 8.2.12 and 8.2.14. Both suprema are finite by the triangle inequality and the first-moment assumption.

# Exact sharp defect

Write $$\delta(U)=\frac12\sup_{a,b,c,e\in U}
 \left[d(a,b)+d(c,e)-\max\{d(a,c)+d(b,e),d(a,e)+d(b,c)\}\right].$$ This is the usual four-point Gromov hyperbolicity constant, possibly infinite.



**Theorem 1**. *For every such metric space, $$\sup_{P,Q}\bigl(R(P,Q)-M(P,Q)\bigr)=\delta(U).$$ The suprema agree for every pair of finite-first-moment laws precisely when $U$ is zero-hyperbolic, equivalently when it embeds isometrically into a real tree. Moreover $R(P,Q)\le 2M(P,Q)$, and the factor two is sharp.*





*Proof.* Fix any relaxed coupling $\rho$. For each endpoint $x$, label it $A$ with probability $r(x)=dP/d(P+Q)(x)$ and $B$ otherwise, independently conditional on the two endpoints. Choose a measurable representative in $[0,1]$. Across the two endpoints the expected measure of label $A$ equals $P$, and that of label $B$ equals $Q$. The same-label edge submeasures $\rho_{AA}$ and $\rho_{BB}$ have equal mass $m\le1/2$, since the total expected counts of each label are one. Mixed-label edges can be retained and oriented from $A$ to $B$.

If $m>0$, pair same-label edges using the measure $\rho_{AA}\otimes\rho_{BB}/m$, of mass $m$. A paired edge $(a,b)$ of label $A$ and $(c,e)$ of label $B$ is replaced by either $(a,c),(b,e)$ or $(a,e),(b,c)$, whichever has greater total length (choose a fixed option in a tie). This selection is measurable. The product measure has the two original edge submeasures as its marginals, so this replacement retains all endpoint measures. The oriented replacement edges and retained mixed edges form a probability coupling with first marginal $P$ and second $Q$. The cost lost is at most $2\delta(U)m\le\delta(U)$. The case $m=0$ needs only the mixed edges. Taking the relaxed supremum yields $R-M\le\delta(U)$, without assuming attainment.

For the reverse inequality take arbitrary $a,b,c,e$ and set $P=(\delta_a+\delta_b)/2$, $Q=(\delta_c+\delta_e)/2$. The relaxed coupling placing mass $1/2$ on each of $(a,b)$ and $(c,e)$ has value $[d(a,b)+d(c,e)]/2$. The individually prescribed coupling has optimal value exactly one half of the larger cross matching sum, by the two-by-two doubly stochastic matrix formula (labels can be split when points repeat). Taking the supremum over quadruples proves equality, also when $\delta(U)=\infty$.

For the multiplicative estimate, the triangle inequalities imply that the sum of the four cross distances is at least $d(a,b)+d(c,e)$. Consequently the larger cross matching has at least half the same-label cost. Our replacement retains at least half of the full relaxed objective, giving $R\le2M$. On a four-cycle with graph distance, choose $P,Q$ uniform on the two opposite pairs. Then $R=2$ and $M=1$, establishing sharpness. ◻



The real-tree embedding characterization of zero-hyperbolicity is classical (Dress 1984; Janson, n.d.). We use embeddings, not a geodesicity assumption on $U$ itself.

# Conclusion

The original equality fails even for a four-point metric space. Its exact obstruction is intrinsic to the metric and independent of the probability distributions. No transport optimizer or finite-support approximation is required for the upper bound.

# AI Usage

An OpenAI Dot mathematical research agent developed the Radon–Nikodym coloring and edge-switching argument, sharp quartet witness, and source comparison. OpenAI Dot prepared the manuscript.

# AI Reviewers

An independent OpenAI Dot review checked both marginal constraints, measurability, the edge mass accounting, the additive and multiplicative bounds, and the sharp example. No human or proof-assistant review is claimed.





Dress, Andreas W. M. 1984. “Trees, Tight Extensions of Metric Spaces, and the Cohomological Dimension of Certain Groups.” *Advances in Mathematics* 53: 321–402. <https://doi.org/10.1016/0001-8708(84)90029-X>.





Janson, Svante. n.d. “Real Trees.” <https://www2.math.uu.se/~svantejs/papers/sjN23.pdf>.





Rachev, Svetlozar T. 1991. *Probability Metrics and the Stability of Stochastic Models*. Chichester: Wiley.





Rachev, Svetlozar T., Lev B. Klebanov, Stoyan V. Stoyanov, and Frank J. Fabozzi. 2013. *The Methods of Distances in the Theory of Probability and Statistics*. Springer. <https://doi.org/10.1007/978-1-4614-4869-3>.




