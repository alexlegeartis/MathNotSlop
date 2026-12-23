# Questions

Let $S_n$ be simple random walk on an infinite connected locally finite vertex-transitive graph, or a symmetric random walk with finite generating support on a Cayley graph, as in (Benjamini, Izkovsky, and Kesten 2007, (1.5)–(1.6)). Start at $o$, let $E_n=\{S_n=o\}$, $u_n=\mathbb P(E_n)$, $f_j$ be the first positive return probabilities, and $$R_n=|\{S_0,\dots,S_{n-1}\}|,\quad
 U(z)=\sum_{n\ge0}u_nz^n,\quad F(z)=\sum_{j\ge1}f_jz^j .$$ Let $\rho$ be the radius of convergence of $U$. All bridge limits below are along lengths with $u_n>0$. Benjamini, Izkovsky and Kesten (Benjamini, Izkovsky, and Kesten 2007, Open Problems 2 and 3) asked, respectively, whether $R_n/n$ can converge to zero in probability under the bridge law for a transient walk, and

> *If the limit in probability of $(1/n)R_n$, conditioned on $E_n$, exists, is it necessarily $\le1-F$ (even if (1.9) fails)?*

Here their $F$ without argument means $F(1)$. We retain the symmetric-walk hypothesis; the answer to the first question is different for a biased walk on the integers.



**Theorem 1**. *Set $c=1-F(\rho)$. For every $\varepsilon>0$, $$\mathbb P(R_n/n>c+\varepsilon\mid E_n)\longrightarrow0.$$ If the walk is transient, then $c=1/U(\rho)>0$ and $$\limsup_n\mathbb E[R_n/n\mid E_n]=c,$$ with a subsequence along which $R_n/n\to c$ in probability. If recurrent, $R_n/n\to0$ in probability under the bridge law.*



In particular any existing whole-sequence constant is $c\le1-F(1)$; no transient walk in the original setup has sublinear bridge-range convergence in probability.

# A spectral ratio

Let $P$ be the symmetric transition operator on counting-measure $\ell^2$, and $r=\|P\|=1/\rho$. Its spectrum has top $r$, because the matrix is nonnegative and $|\langle g,Pg\rangle|\le\langle |g|,P|g|\rangle$. The spectral measure at $\delta_o$ has support reaching the top: every nonzero spectral projection commutes with the transitive permutations, and a nonzero diagonal entry at one site gives the same positive entry at $o$. In particular $u_n=\int x^n\,d\nu_o(x)$ gives the radius stated above.

The period is two or one. In period two only even return lengths contribute, and for fixed even $j$ the moment ratio $u_{n-j}/u_n\to r^{-j}$ along even $n$, by restricting to $|x|$ close to $r$, since the rest is exponentially negligible. In period one choose odd $L$ with $u_L=\delta>0$. The operator $P^L-\delta I$ still has nonnegative entries (transitivity gives every diagonal entry $\delta$). Hence its norm equals its spectral top. If $s=\min\sigma(P)$, then $s^L-\delta\ge-(r^L-\delta)$, so $s>-r$. Now all negative spectral contributions are exponentially negligible against the mass near $r$, and the ratio holds for every fixed $j$. In both cases for all nonzero compatible return lengths, $$u_{n-j}/u_n\longrightarrow\rho^j.\label{eq:ratio}$$ This fixed-shift ratio is a classical fact; the argument includes the aperiodic edge separation explicitly. Renewal gives $U(z)=1/(1-F(z))$ for $0\le z<\rho$ and $F(\rho)\le1$.

# The upper bound by deleting loops

Fix $K\ge1$. For $0\le i\le n-K$, let $J_i$ indicate a return to $S_i$ in its next $K$ steps. By conditioning on the time of its first such return and deleting the resulting loop, the Markov property and transitivity give $$\mathbb P(J_i=1\mid E_n)=\sum_{j=1}^K f_j u_{n-j}/u_n .$$ For $i+K\le l\le n-K$, the two loops are disjoint. Deleting both gives exactly $$\mathbb P(J_i=J_l=1\mid E_n)
 =\sum_{j,m=1}^K f_jf_m u_{n-j-m}/u_n .$$ Indeed each local loop starts and ends at its own current vertex, with first-return probability independent of that vertex. The remaining segments concatenate to an ordinary return of length $n-j-m$. No independence of overlapping windows or cyclic shift of rooted paths is required.

By <a href="#eq:ratio" data-reference-type="eqref" data-reference="eq:ratio">[eq:ratio]</a> the one-point probabilities tend to $F_K(\rho)=\sum_{j=1}^K f_j\rho^j$, the disjoint pair probabilities to $F_K(\rho)^2$. These formulas are independent of the window positions. There are only $O(Kn)$ overlapping ordered window pairs. Hence the variance of $n^{-1}\sum_{i=0}^{n-K}J_i$ tends to zero, and this average converges to $F_K(\rho)$ in conditional $L^2$.

Every visited vertex has a last visit along times $0,\ldots,n$. Except for at most $K+1$ vertices whose last visits are near the end, the last-visit index has $J_i=0$. Therefore $$R_n\le K+1+\sum_{i=0}^{n-K}(1-J_i).$$ First take $n\to\infty$, then $K\to\infty$, to obtain the probability upper bound $c=1-F(\rho)$. This proves the claimed upper bound without assuming the existence of a limit or the growth conditions used in the original comparison.

# Sharpness along a subsequence

For transient walks in the stated setup, $U(\rho)<\infty$ by Woess (Woess 2000, Theorem 7.8); this fact is also recalled by Tang (Tang 2022, Lemma 6.10) for transitive simple walks. Woess’s theorem implies recurrence of the underlying simple walk if a quasi-transitive walk is recurrent at the spectral radius. For the finite symmetric Cayley support in the question, recurrence of that simple walk is equivalent to recurrence of the given walk by comparison of the positive conductances. Thus in the transient cases $c=1/U(\rho)>0$.

Put $B(z)=\log U(z)=\sum_{j\ge1}b_jz^j$, whose coefficients are nonnegative by $B(z)=\sum_{m\ge1}F(z)^m/m$. The following exact identity links them to the range: $$\mathbb E[R_n/n\mid E_n]=b_n/u_n. \label{eq:mean}$$ To see this, write $G_z(x,y)=\sum_{k\ge0}P^k(x,y)z^k$. The first-hit generating function from $o$ to $x$ (including time zero) is $G_z(o,x)/U(z)$. Sum over the vertices visited by a return path, using its first visit and then its remaining return segment. This gives $$\sum_{n\ge0}\mathbb E[R_n;E_n]z^n
 =\sum_x G_z(o,x)G_z(x,o)/U(z)
 =\frac{(zU(z))'}{U(z)}
 =1+zB'(z),$$ with $R_0=1$ for the constant term only. The series are nonnegative for $0<z<\rho$; the Markov convolution identity justifies the middle equality. On a closed path counting time $n$ adds no vertex. Comparing coefficients proves <a href="#eq:mean" data-reference-type="eqref" data-reference="eq:mean">[eq:mean]</a>.

Let $\beta=B(\rho)=\log U(\rho)\in(0,\infty)$ and define a positive-integer random variable $\xi$ by $\mathbb P(\xi=j)=b_j\rho^j/\beta$. It is heavy-tailed: convergence of its moment generating function at any positive argument would imply convergence of $U=\exp B$ beyond $\rho$ by nonnegative coefficients. For a Poisson variable $N$ of mean $\beta$, independent of iid copies $\xi_j$, their random sum has generating function $U(\rho z)/U(\rho)$, hence mass $u_j\rho^j/U(\rho)$ at $j$.

The theorem of Denisov, Foss and Korshunov (Denisov, Foss, and Korshunov 2008, Theorem 2) for a heavy-tailed nonnegative summand and an independent light-tailed count gives $$\liminf_{x\to\infty}
 \frac{\mathbb P(\xi_1+\cdots+\xi_N>x)}{\mathbb P(\xi>x)}
 =\beta.$$ After substitution and reciprocation this is $$\limsup_{x\to\infty}
 \frac{\sum_{j>x} b_j\rho^j}{\sum_{j>x}u_j\rho^j}
 =\frac1{U(\rho)}.$$ The ratio here is a weighted average of $b_j/u_j$ over $j>x$ with $u_j>0$ (the two coefficient supports agree). Thus <a href="#eq:mean" data-reference-type="eqref" data-reference="eq:mean">[eq:mean]</a> gives the claimed lower bound on the limsup of the expected bridge range fraction. The probability upper bound already proved and $0\le R_n/n\le1$ give the reverse inequality. Along a subsequence approaching the expectation limsup, the positive part of $R_n/n-c$ tends to zero in mean by the upper probability bound. The expectation identity then makes the negative part tend to zero in mean too. This proves convergence in probability along that subsequence. In the recurrent case $\rho=1$ and $F(1)=1$, so the probability upper bound gives convergence to zero.

# A first-return consequence

For a transient walk put $q=F(\rho)\in(0,1)$. The same tail theorem also gives $$\limsup_n f_n/u_n=(1-q)^2.$$ Indeed normalize $f_j\rho^j/q$ as a jump law. It is heavy-tailed: convergence of $F$ beyond $\rho$, since $F(\rho)<1$, would give some $z>\rho$ with $F(z)<1$ and thus convergence of $U(z)=\sum_{m\ge0}F(z)^m$, a contradiction. An independent geometric count on $\{0,1,\dots\}$ with masses $(1-q)q^m$ makes the sum law have masses $(1-q)u_j\rho^j$. Its mean count is $q/(1-q)$. Applying (Denisov, Foss, and Korshunov 2008, Theorem 2) and taking weighted tail averages as above gives the lower bound on the coefficient limsup, $(1-q)^2$.

For the upper bound, a first return at time $n>2K$ entails no return in the first $K$ steps and no return in the reversed last $K$ steps. Symmetry gives this reversed loop the same first-return probabilities. Deleting prefix and suffix loops of lengths $j,m\le K$ gives the same joint formula $f_jf_mu_{n-j-m}/u_n$. Thus the probability that neither early nor late loop occurs tends to $(1-F_K(\rho))^2$. Let $K\to\infty$. This establishes the proposed constant in Tang’s first-return ratio conjecture (Tang 2022) only as a limsup, not a full limit.

# Scope and related results

The original paper (Benjamini, Izkovsky, and Kesten 2007) established full-sequence formulas under additional return-ratio hypotheses, and computed examples. The present upper bound and sharp subsequence have no such hypotheses. We do not show full-sequence convergence on all transient graphs. For nonamenable symmetric Cayley walks, $\rho>1$ and $F(\rho)>F(1)$, so the ordinary escape rate is strictly unattainable on bridges. This only supplies the necessary direction of Open Problem 1; general sufficiency and the displacement questions are not asserted. Woess’s boundary transience theorem and the randomly stopped-sum tail theorem are essential prior inputs.

# AI Usage

OpenAI Dot developed the disjoint-window return calculation and the representation of the logarithmic Green function as a compound Poisson jump law, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot review checked both original questions and the symmetry and period assumptions, the spectral ratio, loop deletion, exact range-generating identity, boundary transience and heavy-tailed random-sum argument. No human or proof-assistant verification is claimed.





Benjamini, Itai, Roey Izkovsky, and Harry Kesten. 2007. “On the Range of the Simple Random Walk Bridge on Groups.” *Electronic Journal of Probability* 12: 591–612. <https://doi.org/10.1214/EJP.v12-408>.





Denisov, Denis, Serguei Foss, and Dmitry Korshunov. 2008. “On Lower Limits and Equivalences for Distribution Tails of Randomly Stopped Sums.” *Bernoulli* 14 (2): 391–404. <https://doi.org/10.3150/07-BEJ111>.





Tang, Pengfei. 2022. “Return Probabilities on Nonunimodular Transitive Graphs.” *Electronic Journal of Probability* 27: 1–27. <https://doi.org/10.1214/22-EJP859>.





Woess, Wolfgang. 2000. *Random Walks on Infinite Graphs and Groups*. Vol. 138. Cambridge Tracts in Mathematics. Cambridge University Press.




