# The one-sided sojourn exponent of a Lévy process (1996)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

For every Lévy process, the exponent of the almost-sure sojourn time about its starting point equals the packing index of its range. This answers Problem A of Pruitt and Taylor. A deterministic comparison of forward and full occupation at almost every observation time, followed by stationarity of increments, reduces the one-sided assertion to the known two-sided result.

## The question

Let $X=(X_t)_{t\ge0}$ be a Lévy process in $\mathbb R^d$, started at zero, with its usual jointly measurable càdlàg version. Use the Euclidean norm; any equivalent norm changes the radius by fixed factors and leaves the exponent unchanged. Write
$$
 T(a,L)=\int_0^L \mathbf{1}_{\{|X_s|\le a\}}\,ds,\qquad
 D=\sup\{\alpha\ge0:\liminf_{a\downarrow0}a^{-\alpha}\mathbb E T(a,1)<\infty\}.
$$
Taylor's packing-dimension theorem identifies $D$ with the almost-sure packing dimension of $X([0,1])$; this is the index $\gamma'$ in Pruitt and Taylor ([Pruitt–Taylor 1996](https://projecteuclid.org/journals/annals-of-probability/volume-24/issue-2/Packing-and-covering-indices-for-a-general-L%C3%A9vy-process/10.1214/aop/1039639373.pdf#page=7)). Their Problem A ([Pruitt–Taylor 1996](https://projecteuclid.org/journals/annals-of-probability/volume-24/issue-2/Packing-and-covering-indices-for-a-general-L%C3%A9vy-process/10.1214/aop/1039639373.pdf#page=7)), repeated as Question 4.17 by Xiao ([Xiao 2004](https://www.stt.msu.edu/~xiaoyimi/LevyPSPUMfinal.pdf#page=37)), asks whether
$$
 D=\inf\{\alpha\ge0:a^{-\alpha}T(a,1)\longrightarrow\infty
                    \text{ almost surely as }a\downarrow0\}.
$$
Zheng, Lin and Tong ([Zheng–Lin–Tong 2011](https://www.sciencedirect.com/science/article/pii/S0167715211002343)) gave partial answers, including results for symmetric stable processes, subordinators, and local-time cases. We prove the assertion for arbitrary Lévy processes.

**Theorem.**
Almost surely, simultaneously for every exponent in the indicated ranges,
$$
 \liminf_{a\downarrow0}a^{-\alpha}T(a,1)=0\quad(0\le\alpha<D),
 \qquad
 \lim_{a\downarrow0}a^{-\alpha}T(a,1)=\infty\quad(\alpha>D).
$$
In particular, Problem A has an affirmative answer.


The starting point is the two-sided result of Pruitt and Taylor ([Pruitt–Taylor 1996](https://projecteuclid.org/journals/annals-of-probability/volume-24/issue-2/Packing-and-covering-indices-for-a-general-L%C3%A9vy-process/10.1214/aop/1039639373.pdf#page=7)). For two independent copies $T_1,T_2$ of the sojourn process, almost surely,
$$
 \liminf_{a\downarrow0}a^{-\alpha}(T_1(a,1)+T_2(a,1))=0
       \quad(0\le\alpha<D), \qquad
 a^{-\alpha}(T_1(a,1)+T_2(a,1))\to\infty\quad(\alpha>D).
 \tag{1}
$$
The lower-exponent conclusion for a single copy follows from the first inequality and nonnegativity. The remaining issue is to transfer the second conclusion to a single copy.

## Forward occupation along a measurable path

For a Borel map $f:[0,1]\to\mathbb R^d$, define
$$
 A_r(t)=\int_0^1\mathbf{1}_{\{|f(s)-f(t)|\le r\}}\,ds,\qquad
 F_r(t)=\int_t^1\mathbf{1}_{\{|f(s)-f(t)|\le r\}}\,ds .
$$
Put $r_j=2^{-j}$ and $C=6\sqrt d$.

**Lemma.**
For Lebesgue-almost every $t$, one has
$$
 F_{Cr_j}(t)\ge j^{-2}A_{r_j}(t)
 \tag{2}
$$
for all sufficiently large integers $j$.

**Proof.**
Fix $r>0$. In each coordinate use two partitions of the real line into half-open intervals of length $6r$, with boundaries shifted by $3r$ relative to each other. Taking their products gives $2^d$ partitions of $\mathbb R^d$ into cubes. For every $x$, a choice of shift in each coordinate ensures that $x$ is at distance at least $3r/2$ from the respective boundaries. Its cube $Q$ thus satisfies
$$
 \overline B(x,r)\subset Q\subset \overline B(x,Cr).
$$

In a fixed partition, let $E_Q=f^{-1}(Q)$, $m_Q=|E_Q|$, and
$$
 H_Q(t)=|E_Q\cap[t,1]|,
$$
where the bars on time sets denote Lebesgue measure. The function $H_Q$ is continuous and nonincreasing from $m_Q$ to zero. Consequently, the set of times $t\in E_Q$ for which $H_Q(t)<\epsilon m_Q$ has measure at most $\epsilon m_Q$. Indeed, when $m_Q>0$ the first time at which $H_Q\le\epsilon m_Q$ has remaining mass exactly $\epsilon m_Q$; all such times belong to that tail. The zero-mass case is immediate.

Summation over the countable cells gives a bound $\epsilon$ for the exceptional times in each partition and $2^d\epsilon$ over all partitions. At scale $r_j$, take $\epsilon=j^{-2}$ for $j\ge2$. The sum of the exceptional measures is finite, so the Borel–Cantelli lemma for Lebesgue measure shows that almost every time satisfies every partition's remaining-mass bound at all sufficiently fine scales. Use at such a time the cube containing the radius-$r_j$ ball about $f(t)$. Its total mass dominates $A_{r_j}(t)$, and its remaining mass is at most $F_{Cr_j}(t)$. This proves (2). The argument uses nonatomic time measure, not nonatomic spatial occupation.


## Transfer to a Lévy process

Apply the lemma pathwise to $X|_{[0,1]}$. Set $\delta=1/3$, $I=[\delta,1-\delta]$. The process $Y_s=X_{\delta s}$ has the same packing index $D$. To see this, apply Taylor's packing-dimension theorem to $Y$: the dimension of $X([0,\delta])$ is a deterministic constant almost surely. By stationary increments the same constant is the dimension of the images of the next two intervals of length $\delta$. Packing dimension is invariant under translation and takes the maximum over finite unions, so that constant equals the dimension of $X([0,1])$, namely $D$.

Fix a deterministic $t\in I$. The past differences $X_t-X_{t-u}$ and future differences $X_{t+u}-X_t$, $0\le u\le\delta$, have independent finite-dimensional laws, each equal to those of $X_u$. This follows by considering increments over disjoint deterministic intervals in the past and future. The ball indicator is even, so the past orientation does not change occupation.

For completeness, these finite-dimensional equalities identify the joint laws of their sojourn times at every finite list of radii. All mixed moments of the integrals are equal by Fubini and the finite-dimensional laws; the integrals are bounded by $\delta$, and polynomials are dense in the continuous functions on the compact cube of possible integral values. The finite-list laws therefore agree, and so do the laws of the countable sequences of dyadic occupations. No right-continuity of the reversed path is needed.

For any $\alpha_0>D$, apply the divergence part of (1) to $Y$, whose one-unit occupation time is $\delta^{-1}T(a,\delta)$. The radius-$r_j$ total occupation at $t$ dominates the sum of the two length-$\delta$ sojourn times,
$$
 A_{r_j}(t)\ge
 \int_0^\delta\mathbf{1}_{\{|X_t-X_{t-u}|\le r_j\}}\,du+
 \int_0^\delta\mathbf{1}_{\{|X_{t+u}-X_t|\le r_j\}}\,du .
$$
It follows that $r_j^{-\alpha_0}A_{r_j}(t)\to\infty$ almost surely for each fixed $t\in I$. These integrals are jointly measurable in the path and time, and the dyadic limit event is measurable by countable operations. Fubini thus shows that, on a probability-one event, the divergence holds for Lebesgue-almost every $t\in I$.

Fix $\alpha>D$, and choose $D<\alpha_0<\alpha$. For almost every such observation time, (2) gives
$$
 (Cr_j)^{-\alpha}F_{Cr_j}(t)
 \ \ge\ C^{-\alpha}j^{-2}r_j^{-(\alpha-\alpha_0)}
           \big[r_j^{-\alpha_0}A_{r_j}(t)\big]\longrightarrow\infty .
$$
The positive exponent difference makes the geometric factor dominate $j^2$. Monotonicity of $F_r(t)$ in $r$ gives the full limit: for $Cr_{j+1}\le r<Cr_j$,
$$
 r^{-\alpha}F_r(t)\ge 2^{-\alpha}(Cr_{j+1})^{-\alpha}F_{Cr_{j+1}}(t).
$$

Finally, define the one-unit future occupation
$$
 G_r(t)=\int_t^{t+1}\mathbf{1}_{\{|X_s-X_t|\le r\}}\,ds.
$$
It dominates $F_r(t)$, so the divergence of $r^{-\alpha}G_r(t)$ holds at almost every $t\in I$, almost surely. By Fubini it holds with probability one for Lebesgue-almost every deterministic $t\in I$. But at every deterministic $t$, stationary increments identify the radius-indexed occupation law of $G_r(t)$ with that of $T(r,1)$. Equivalently one can use the dyadic mixed-moment argument above and interpolate. The probability of divergence is therefore constant in $t$; since $I$ has positive length, it is one. This proves the claimed one-sided divergence.

The lower-exponent conclusion follows from (1), as noted above. Intersect the probability-one events for all rational exponents in the two strict ranges. Monotonicity of $r^{-\alpha}$ in $\alpha$ for $r<1$ extends both conclusions to every real exponent in those ranges. The infimum in the question is exactly $D$, including when $D=0$. Nothing is required at the critical exponent.

## Scope and earlier work

The two-sided theorem and the packing-dimension identification are earlier results ([Pruitt–Taylor 1996](https://projecteuclid.org/journals/annals-of-probability/volume-24/issue-2/Packing-and-covering-indices-for-a-general-L%C3%A9vy-process/10.1214/aop/1039639373.pdf#page=7)). The new step is the comparison of forward and full occupation at almost every time with only a subpower loss. The 2011 article of Zheng, Lin and Tong ([Zheng–Lin–Tong 2011](https://www.sciencedirect.com/science/article/pii/S0167715211002343)) explicitly addresses Problem A; its publisher preview identifies sections on the cases of index $d$ and zero, symmetric stable processes, and subordinators, and gives corresponding restricted theorem statements. We credit those partial results; the full version of that article was not available for comparison. Khoshnevisan and Xiao's Fourier characterization ([Khoshnevisan–Xiao 2008](https://www.math.utah.edu/~davar/PPT/PDIM/PdimLevyFinal.pdf)) and the later packing-dimension profiles of Khoshnevisan, Schilling and Xiao ([Khoshnevisan–Schilling–Xiao 2012](https://arxiv.org/abs/1103.2534)) concern the packing dimension of the range or image, rather than the one-sided actual-occupation limit. We claim no absolute priority and do not address the stronger gauge conjecture or Problem B of Pruitt and Taylor.

## AI Usage
Research and first drafting were led by OpenAI Dot.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the proof, exact source and scoped priority.
