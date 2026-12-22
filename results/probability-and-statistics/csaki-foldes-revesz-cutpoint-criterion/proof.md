# Original question

Consider a nearest-neighbor Markov chain on $\mathbb Z_{\ge0}$ started at zero, moving from zero to one and from $n\ge1$ to $n+1$ with probability $E_n\in[1/2,1)$. Assume it is transient. A site $n$ is a cutpoint if after the first crossing from $n$ to $n+1$ the walk never returns to $n$. A strong cutpoint is a site visited exactly once. Let $\eta_n$ be the probability that a walk from $n+1$ never hits $n$, and set $D(n)=1/\eta_n$.

Csáki, Földes, and Révész (Csáki, Földes, and Révész 2008, 2010) proved that there are almost surely finitely many cutpoints if $\sum_{n\ge2}\eta_n/\log n<\infty$. Their divergent implication had an extra growth bound on $D(n)$. Remark 3 of the revised preprint asks whether that bound can be removed. Conjecture 1.1 asks:

> “The number of cutpoints is finite if and only if the number of strong cut-points is finite.” *[Csáki, Földes, and Révész, Remark 3, p. 5](https://arxiv.org/pdf/0810.3123v2#page=5) and [Conjecture 1.1, p. 6 (2008 preprint)](https://arxiv.org/pdf/0810.3123v2#page=6)*

# The unrestricted criterion



**Theorem 1**. *If $\sum_{n\ge2}\eta_n/\log n=\infty$, the walk has infinitely many strong cutpoints almost surely. Together with the known convergence implication, this gives the same unrestricted series criterion for ordinary and strong cutpoints.*



#### One and two cutpoints.

Let $A_n$ be the event of a strong cutpoint at $n$, and $C_n$ that of an ordinary one. Write $U_i=(1-E_i)/E_i$ and define $$D(n,b)=1+\sum_{j=1}^{b-n-1}\prod_{i=n+1}^{n+j}U_i
             \qquad(b>n).$$ The usual birth-and-death hitting formula is $\mathbb P_{n+1}(T_b<T_n)=1/D(n,b)$, where $T_j$ is the first hitting time of $j$. Hence $D(n)=\lim_{b\to\infty}D(n,b)$. The first visit to a strong cutpoint must be followed by a right step and then escape. For two ordinary cutpoints $n<m$, the walk must go from $n+1$ to $m+1$ without returning to $n$, and then never return to $m$. Thus $$\label{eq:cut-prob}
 \begin{split}
 \mathbb P(A_n)&=E_n\eta_n\ge\tfrac12\eta_n,\\
 \mathbb P(C_n\cap C_m)
  &=\frac{1}{D(n,m+1)D(m)}
    =\frac{\eta_n\eta_m}
      {1-\prod_{i=n}^{m}(1-\eta_i)} .
 \end{split}$$ For the last equality, $D(i-1)=1+U_iD(i)$, so $\prod_{i=n}^{m}(1-\eta_i)
  =(\prod_{i=n+1}^{m+1}U_i)D(m+1)/D(n)$. Subtracting this last tail contribution from $D(n)$ leaves $D(n,m+1)$. These identities are also Lemma 2.1 and equation (2.3) of (Csáki, Földes, and Révész 2008). Since $A_n\subseteq C_n$, the ordinary pair probability bounds the strong pair probability.

#### Weighted counting without growth or monotonicity.

Skip the sites where $D(n)>n\log n$. Their contribution to the series is bounded by $\sum_{n\ge3}1/(n(\log n)^2)<\infty$. Let $G=\{n\ge3:D(n)\le n\log n\}$. For $N\ge M\ge3$ put $$S=\sum_{n\in G\cap[M,N]}\frac{\eta_n}{\log n},
 \qquad
 X=\sum_{n\in G\cap[M,N]}\frac{\mathbf1_{A_n}}{\log n}.$$ Then $\mathbb E X\ge S/2$, and the diagonal part of $\mathbb E X^2$ is at most $S$. Set $H_{n,m}=\sum_{i=n}^m\eta_i$. The denominator in (1) is at least $1-e^{-H_{n,m}}$. For $H_{n,m}>1$ the weighted pair sum is $O(S^2)$. For $H_{n,m}\le1$ use $(1-e^{-H_{n,m}})^{-1}\le2/H_{n,m}$. For each fixed $n\in G$, $$\sum_{\substack{m>n\\H_{n,m}\le1}}
     \frac{\eta_m}{H_{n,m}\log m}
 \le \frac{1}{\log n}\int_{\eta_n}^1\frac{dt}{t}
 =\frac{\log D(n)}{\log n}\le2.$$ Indeed, $\eta_m/H_{n,m}$ is bounded by the integral of $1/t$ from $H_{n,m-1}$ to $H_{n,m}$. Thus the remaining pairs contribute only $O(S)$. All constants are uniform in $M,N$, and no monotonicity of $D$ was used.

It follows from Cauchy–Schwarz that $\mathbb P(X>0)\ge(\mathbb EX)^2/\mathbb E X^2$ is bounded below by a positive constant as $N\to\infty$ for any fixed $M$, since $S\to\infty$. Letting $M\to\infty$ gives a positive probability of infinitely many strong cutpoints.

#### From positive probability to almost surely.

A transient irreducible nearest-neighbor walk on the half-line almost surely hits every sufficiently high level. The event of infinitely many strong cutpoints is unaffected by removing any finite initial path: the removed vertices have bounded height. Starting from any two sites therefore gives the same probability of this event, by stopping at a common higher level and using the strong Markov property. Given the history up to a deterministic time, its conditional probability is that same constant. Martingale convergence shows the event has probability zero or one, which completes the proof.

# Related Work

The convergence direction and the one- and two-site formulas are due to Csáki, Földes, and Révész (Csáki, Földes, and Révész 2008, 2010). Wang and Wang (Wang and Wang 2025, Theorem A and Remark 1) record a monotonicity hypothesis used by the earlier divergence proof and retain an eventual growth bound in their statement. They treat separate questions about local time, upcrossing counts, and weak cutpoints. Lo, Menshikov, and Wade (Lo, Menshikov, and Wade 2022) study cutpoints for a wider class of processes under Lamperti-type assumptions. Halberstam and Hutchcroft (Halberstam and Hutchcroft 2023, Theorem 1.1 and Section 4) give an ordinary cut-time criterion based on Green-function decay along the trajectory. Their birth-and-death sharpness examples use the earlier convergence result and do not give the unrestricted spatial-series divergence direction for strong cutpoints. The result here keeps the nearest-neighbor model and allows all transient outward drift sequences.

# AI Usage

OpenAI Dot introduced the weighted count, discarded only the summable exceptional sites, and bounded the correlated pairs by integrating the cumulative escape probabilities.

# AI Reviewers

Two independent OpenAI research agents checked the pair formula and its endpoint, the weighted second moment, the zero–one step, and the original statement and subsequent literature.





Csáki, Endre, Antónia Földes, and Pál Révész. 2008. “On the Number of Cutpoints of the Transient Nearest Neighbor Random Walk on the Line.” <https://arxiv.org/abs/0810.3123v2>.





———. 2010. “On the Number of Cutpoints of the Transient Nearest Neighbor Random Walk on the Line.” *Journal of Theoretical Probability* 23: 624–38. <https://doi.org/10.1007/s10959-008-0204-4>.





Halberstam, Noah, and Tom Hutchcroft. 2023. “Most Transient Random Walks Have Infinitely Many Cut Times.” *The Annals of Probability*. <https://doi.org/10.1214/23-AOP1636>.





Lo, Chak Hei, Mikhail V. Menshikov, and Andrew R. Wade. 2022. “Cutpoints of Non-Homogeneous Random Walks.” <https://discovery.ucl.ac.uk/id/eprint/10183767/2/Lo_19-19.pdf>.





Wang, Hua-Ming, and Lingyun Wang. 2025. “Local Time, Upcrossing Time and Weak Cutpoints of a Spatially Inhomogeneous Random Walk on the Line.” *Stochastic Processes and Their Applications* 181: 104550. <https://doi.org/10.1016/j.spa.2024.104550>.




