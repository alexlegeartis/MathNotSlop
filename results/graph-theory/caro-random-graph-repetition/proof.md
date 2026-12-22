# Original question

The repetition number $\operatorname{rep}(G)$ is the largest number of vertices of any one degree (Caro and West 2009). Caro asked:

> What are the expected value and concentration properties of the repetition number of the random graph? *[Caro (2007), Question 2](https://dwest.web.illinois.edu/regs/repno.html)*

See (Caro 2007, Question 2), which separately asks about the role of the edge probability $p$.

# Related Work

Classical work on degree sequences addresses degree order statistics, including repeats near extreme degrees (Bollobás 1981). Here the statistic is instead the largest size of a degree class. We use the nearly independent binomial model for the entire degree sequence established by Liebenau and Wormald (Liebenau and Wormald 2024, Proposition 1.1(ii)). A targeted search through December 2026 did not find an earlier limit law for the repetition number.



**Theorem 1**. *Fix $p\in(0,1)$, set $$v=(n-1)p(1-p),\qquad \lambda=\frac{n}{\sqrt{2\pi v}},
 \qquad \sigma=\sqrt\lambda,$$ and define $b=b_n>0$ by $$e^{-b^2/2}\sqrt v\,\lambda^{-1/4}b^{-3/2}=1.$$ For $R_n=\operatorname{rep}(G(n,p))$, the variable $$Y_n=b\left(\frac{R_n-\lambda}{\sigma}-b\right)$$ converges in distribution and in all fixed positive integer moments to the standard Gumbel law. In particular $b\sim\sqrt{3\log n/4}$, and $$\mathbb E R_n=\lambda+\sigma b+\gamma\frac{\sigma}{b}
       +o(\sigma/b),\qquad
 \operatorname{Var}(R_n)\sim\frac{\pi^2}{6}\frac{\sigma^2}{b^2},$$ where $\gamma$ is Euler’s constant.*



# Independent degree bins

By (Liebenau and Wormald 2024, Proposition 1.1(ii)), the graph degree sequence is asymptotically quite equivalent to $n$ independent $\operatorname{Bin}(n-1,p')$ variables, conditioned on an even sum, with $p'$ sampled from the normal law of mean $p$ and variance $p(1-p)/(n(n-1))$, truncated to $[0,1]$. This equivalence compares probabilities asymptotically whenever an event has at least inverse-polynomial probability in either model. We work uniformly on $|p'-p|\le n^{-1}\log n$, whose complement has probability $n^{-\omega(1)}$. This remains true under parity conditioning: the probability of an even sum is $1/2+o(1)$ uniformly in the window. More precisely, given the first $n-1$ samples, the even-sum probability differs from $1/2$ by at most $|1-2p'|^{n-1}/2$, uniformly exponentially small. Conditioning therefore changes the law of the first $n-1$ samples by exponentially small total variation; their maximum multiplicity differs from the full sample’s by at most one.

To bracket the unconditioned sample of size $n-1$ or $n$, use a Poisson sample count of mean $N=n\pm\sqrt n\log n$. Along one iid sequence of samples the maximum multiplicity is monotone. The probability that the lower Poisson sample exceeds $n-1$, or the upper one is less than $n$, is $n^{-\omega(1)}$. Independently over degree values $d$, the Poissonized occupancies have means $$a_d=N\Pr\bigl(\operatorname{Bin}(n-1,p')=d\bigr).$$

# Sum of exceedance probabilities

Let $x=d-(n-1)p'$ and $J=n^{3/8}\log n$. Uniformly for $|x|\le2J$, Stirling’s formula and the Taylor expansion of the binomial relative-entropy exponent give $$\log\Pr\bigl(\operatorname{Bin}(n-1,p')=d\bigr)
 =-\tfrac12\log(2\pi v')-\frac{x^2}{2v'}
   +O\left(n^{-1}+\frac{|x|}{n}+\frac{|x|^3}{n^2}\right),$$ where $v'=(n-1)p'(1-p')$. Since $v'-v=O(\log n)$ and $N/\sqrt{2\pi v'}=\lambda+O(\log n)$, expansion of the exponential yields $$a_d=\lambda-\frac{\lambda x^2}{2v}+O(\log^4 n).$$ The largest quadratic remainder is $O(\lambda J^4/n^2)=O(\log^4 n)$.

For $b/2\le z\le 2b$, consider the threshold $\lambda+\sigma z$, rounding it up to test exceedance. Uniformly on $|x|\le J$ its value after centring by $a_d$ and scaling by $\sqrt{a_d}$ is $$z_d=z+\frac{\sigma x^2}{2v}+O(n^{-1/4}\log^4 n).$$ For these thresholds, $\Pr(\operatorname{Pois}(a_d)>\lambda+\sigma z)\sim\overline\Phi(z_d)$ uniformly, where $\overline\Phi$ is the upper standard normal tail. Indeed Stirling gives the relative Gaussian approximation for the Poisson masses up to $\log^3 n$ standard deviations, with error $o(1)$ because $\log^9 n/\sqrt{a_d}=o(1)$. The Gaussian Riemann sum from $z_d=O(\log^2 n)$ has relative discretisation error $O((1+z_d)/\sqrt{a_d})$, and Chernoff’s bound makes the omitted Poisson tail negligible. The error in $z_d$ and the threshold rounding change the tail by a relative $o(1)$. Outside the band, binomial unimodality and the estimate at $|x|=J+O(1)$ give $a_d\le\lambda-c\sigma\log^2 n$ for some $c>0$. Chernoff’s bound makes the sum of those exceedance probabilities at most $n\exp(-c'\log^4 n)$.

Write $w=\sqrt{v/(z\sigma)}$. At $x=wr$, Mills’ formula gives the ratio of the Gaussian tail in this bin to $e^{-z^2/2}/(\sqrt{2\pi}z)$ as $$(1+o(1))\,\frac{z}{z+r^2/(2z)}\exp\left(-\frac{r^2}{2}-\frac{r^4}{8z^2}\right).$$ This converges to $e^{-r^2/2}$ uniformly on bounded intervals and is bounded by $(1+o(1))e^{-r^2/2}$. Since $w\to\infty$ and $J/w\to\infty$, the Riemann sum, divided by $w$, tends to $\sqrt{2\pi}$. Thus the sum of the Poisson-bin exceedance probabilities is $$S_n(z)\sim e^{-z^2/2}\sqrt v\,\lambda^{-1/4}z^{-3/2}
 \qquad(b/2\le z\le 2b),$$ uniformly for both Poissonizations and the specified $p'$ window. The displayed equation for $b$ has a unique positive root by strict decrease and gives $b\sim\sqrt{3\log n/4}$ by taking logarithms. At $z=b+y/b$ the sum tends to $e^{-y}$ and the largest individual probability tends to zero. Independence of the occupancies yields probability $\exp(-e^{-y})+o(1)$ of no exceedance. The Poisson brackets, parity estimate, mixture, and asymptotic equivalence transfer this distribution limit to $Y_n$.

# Moment convergence

For $Z\sim\operatorname{Pois}(a)$, $$\Pr(Z\ge j+1)\le \frac{a}{j+1}\Pr(Z\ge j)
\qquad (j\ge1);$$ this follows by comparing each mass at $i+1$ to the mass at $i$ for $i\ge j$. Starting at $j=\lfloor\lambda+\sigma b\rfloor+1$, every mean $a_d\le\lambda+O(\log n)$, and each ratio is at most $1-b/(2\sigma)$ for all large $n$. As $S_n(b)=1+o(1)$, a union bound gives an upper tail of at most $C e^{-y/2}$ at normalized level $y\ge0$.

For the other tail let $z=b-y/b$ for $0\le y\le b^2/2$. Then $b^2-z^2\ge3y/2$, and the summed estimate gives $S_n(z)\ge c\exp(3y/4)$. The probability of no exceedance is therefore at most $\exp(-c\exp(3y/4))$. For larger $y$ use the bound at $b^2/2$, which is $\exp(-n^{c'})$ for some $c'>0$. Rounding either threshold by one preserves these bounds up to constants. The Poisson brackets, parity conditioning and mixture preserve the bounds up to constants and an additive error $n^{-\omega(1)}$.

For any fixed $A>0$, the a.q.e. transfer gives $\Pr_{\mathrm{graph}}(E)\le2\Pr_{\mathrm{bin}}(E)+2n^{-A}$ uniformly over the two tail families for sufficiently large $n$. If it failed infinitely often, choosing a violating threshold on that subsequence and the whole space elsewhere would give a sequence of events with graph probability at least inverse polynomial, contradicting asymptotic equivalence. As $|Y_n|=O(n)$ deterministically, choosing $A$ larger than the moment order plus two and integrating these bounds gives uniform integrability of each fixed power. The Gumbel mean and variance are $\gamma$ and $\pi^2/6$, respectively, which proves the two moment formulae.

# AI Usage

OpenAI Dot derived the nonidentical occupancy extreme-value normalization, the uniform Poisson estimates and the moment transfer to the graph model. No computer-assisted proof step is used.

# AI Reviewers

A separate OpenAI Dot researcher verified the original question, the fixed-$p$ joint-degree approximation, the Poisson tail sum and Gumbel normalization, and the expectation and variance via uniform tail transfer.





Bollobás, Béla. 1981. “Degree Sequences of Random Graphs.” *Discrete Mathematics* 33: 1–19. <https://doi.org/10.1016/0012-365X(81)90253-3>.





Caro, Yair. 2007. “Repetition Number.” University of Illinois REGS, presented by Douglas B. West, Question 2. <https://dwest.web.illinois.edu/regs/repno.html>.





Caro, Yair, and Douglas B. West. 2009. “Repetition Number of Graphs.” *Electronic Journal of Combinatorics* 16 (1): R7. <https://doi.org/10.37236/96>.





Liebenau, Anita, and Nick Wormald. 2024. “Asymptotic Enumeration of Graphs by Degree Sequence, and the Degree Sequence of a Random Graph.” *Journal of the European Mathematical Society* 26 (1): 1–40. <https://doi.org/10.4171/JEMS/1355>.




