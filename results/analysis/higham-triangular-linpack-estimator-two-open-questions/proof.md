::: slopquestion
Under the pivot inequalities, can Algorithm 2.3.2 underestimate by the full factor $2^{n-1}$? Must the estimate of Algorithm 2.3.1 be at least $|t_{nn}|^{-1}$?
:::

#### Setup.

The original class consists of nonsingular real upper triangular matrices $T=(t_{ij})$ with $$|t_{ii}|^2\ge\sum_{h=i}^j|t_{hj}|^2\qquad(i<j),$$ the printed condition (2.5.1) in [@higham1985] and (6.1) in [@higham1987]. In particular the diagonal magnitudes decrease weakly. Algorithm 2.3.2 of the thesis, later Algorithm 3.2, solves $Ty=d$ with signs $d_j=\pm1$ chosen during backward substitution. At stage $j$, the partial sums $p_i=\sum_{h>j}t_{ih}y_h$ are known. Compare the choices $y_j^\pm=(\pm1-p_j)/t_{jj}$ by the scores $$w_j|\pm1-p_j|+\sum_{i<j}w_i|p_i+t_{ij}y_j^\pm|,$$ and select the larger (plus in a tie). The standard weights are $w_i=1$ or $w_i=1/|t_{ii}|$; the estimator for $\|T^{-1}\|_\infty$ is $E_1=\|y\|_\infty$. The two-stage Algorithm 2.3.1 (later Algorithm 3.1) instead applies the transposed greedy procedure to $T^Ty=d$, then solves $Tx=y$ and estimates $\|T^{-1}\|$ by $E_2=\|x\|/\|y\|$. We use these exact back-substitution formulas as printed in the 1987 article, correcting the missing division sign in the 1985 thesis's negative branch.

#### The putative worst-case factor is strictly too large.

By scale invariance normalize $|t_{nn}|=1$. For any sign vector $d$, put $z_i=|(T^{-1}d)_i|$ and $a_i=|t_{ii}|^{-1}\le1$. The pivot inequality, including $|t_{jj}|^2\ge1$, implies $$|t_{ij}/t_{ii}|\le\sqrt{1-a_i^2}\quad(i<j).$$ Since $z_n=1$, the sum $S=\sum_{j>i}z_j$ is at least one whenever $i<n$. Back-substitution and Cauchy--Schwarz give $$z_i\le a_i+\sqrt{1-a_i^2}\,S
 \le\sqrt{1+S^2}\le S+\sqrt2-1 .$$ If $S_i=\sum_{j=i}^n z_j$, then $S_n=1$ and $S_i\le2S_{i+1}+\sqrt2-1$. Iterating yields $$z_i\le\sqrt2\,2^{n-i-1}\quad(i<n).$$ Taking the maximum over sign vectors, which suffice for the induced infinity norm, proves $$|t_{nn}|\|T^{-1}\|_\infty\le\sqrt2\,2^{n-2}\qquad(n\ge2).$$ Every greedy estimate satisfies $E_1\ge |t_{nn}|^{-1}$ because the final coordinate of the right-hand side is a sign. Therefore its underestimation factor is at most $\sqrt2\,2^{n-2}<2^{n-1}$, uniformly in $T$ and even independently of the weights. This answers the first question negatively for $n\ge2$, in both the maximum and supremum interpretations. For $n=1$ the estimate is exact.

#### An exponential lower example under the same pivot inequalities.

Despite this uniform gap, the exponential order cannot be improved. Let $k=n-2\ge7$, let $r=2\lceil k/3\rceil<k$, and fix $0<c<1$, $q=\sqrt{1-c^2}$ and $M\ge1/q$. Form the positive diagonal $$D_i=Mq^{-(k-i)}\quad(1\le i\le k),\qquad D_{k+1}=D_{k+2}=1.$$ Let $V$ be the $k\times k$ unit upper triangular matrix with every strictly upper entry $-c$. The leading block of $T$ is $\operatorname{diag}(D_1,\dots,D_k)V$. The trailing $2\times2$ block is the identity. Define $u=2c/(1+c)\le1$ and the vector $z$ with consecutive pairs $(-u,u)$ on the first $r$ coordinates and zeros thereafter. Put $v=Vz$. On each top pair, $v$ is $(-(1+c)u,u)$, and each component has magnitude at most $2c$. In the last two columns, give the normalized entries $t_{ij}/D_i$ the values $$\begin{cases}
 -v_i/2,\,-v_i/2,&i\le r,\\
 c,\,-c,&r<i\le k.
 \end{cases}$$ Every strictly upper normalized entry within these blocks is at most $c$ in magnitude. Since $c^2D_i^2=D_i^2-D_{i+1}^2$ for $i<k$, the squared column tails in the leading block telescope to at most $D_i^2$. For the final two columns the tail sum is at most $D_i^2-q^2 M^2+1\le D_i^2$. Thus the exact pivot inequalities hold.

At the first greedy stage $y_n=1$. At the next stage the local score is tied ($p_{n-1}=0$), and equal signs produce top-drive absolute sum $\sum_{i\le r}w_iD_i |v_i|$, whereas opposite signs produce $2c\sum_{r<i\le k}w_i D_i$. For diagonal weights $w_i=1/D_i$ the former strictly wins: $$\sum_{i\le r}|v_i|
 =\frac r2(2+c)u
 =rc\frac{2+c}{1+c}\ge\frac32rc>2c(k-r).$$ For unit weights it still wins because every top $D_i$ is at least every bottom $D_i$. Hence both standard procedures choose $y_{n-1}=1$. The leading equations now read $V y_{\rm lead}=v+d_{\rm lead}/D$, with each sign of $d_{\rm lead}$ chosen later by the algorithm. Regardless of these choices, $$\|y_{\rm lead}-z\|_\infty\le2^{k-1}/M,$$ by the triangular inverse bound for $V$ (each normalized off-diagonal has magnitude at most one). Consequently $1\le E_1\le1+2^{k-1}/M$.

Instead use the legal sign vector with $d_{n-1}=-1,\ d_n=1$ and $d_i=1$ for $i\le k$. The normalized leading drive is zero above $r$ and $2c$ below $r$, apart from the positive $1/D_i$. The inverse of $V$ is nonnegative, so discarding the positive latter terms lowers all solution components. The bottom block's sum of components is $2[(1+c)^{k-r}-1]$ by the geometric recurrence. Propagating through the top zero-drive rows gives $$(T^{-1}d)_1\ge 2c\big[(1+c)^{k-1}-(1+c)^{r-1}\big].$$ First let $M\to\infty$ and then $c\uparrow1$. For either weight convention the supremal underestimation factor is therefore at least $2^k-2^r$. In particular, as $n\to\infty$, the upper and lower bounds on that supremum are $$(1-o(1))2^{n-2}\le\sup_T\frac{\|T^{-1}\|_\infty}{E_1}
 \le\sqrt2\,2^{n-2}.$$ This determines the exponential order, not the exact finite-dimensional best factor. The scaled leading block is the classical Kahan construction discussed in the original articles; the last two columns are the mechanism defeating the greedy comparison.

#### The second-stage estimate can be below the last-diagonal reciprocal.

Take the rational matrix $$T=\begin{pmatrix}8&4&4\\0&11/10&1/5\\0&0&1\end{pmatrix}.$$ It satisfies all nontrivial pivot inequalities strictly. Apply greedy forward substitution to $T^Ty=d$ as required by the two-stage method. Both standard weights select $d_1=1$ by the first-stage tie, giving $y_1=1/8$ and partial sums $p_2=p_3=1/2$. At the second stage, the negative sign has the larger score by $w_2-(4/11)w_3>0$ (for either $w_2=w_3=1$ or $w_2=10/11,w_3=1$). The last stage likewise chooses the negative sign. Thus exactly $$y=\left(1/8,-15/11,-27/22\right)^T,\qquad
 x=T^{-1}y=\left(8809/7744,-123/121,-27/22\right)^T.$$ We have $\|y\|_\infty=15/11$ and $\|x\|_\infty=27/22$, yielding $$E_2=\frac{\|x\|_\infty}{\|y\|_\infty}=\frac9{10}
 <1=|t_{nn}|^{-1}.$$ Reversing the initial tie sign changes only the global sign of these vectors. This answers the second question negatively in the infinity-norm setting of the preceding discussion, for both weight conventions. If the second question is instead read in the 1- or 2-norm used in other implementations, $T=\operatorname{diag}(2,1)$ already gives ratios $5/6$ and $\sqrt{17/20}$, respectively, independently of all sign choices.

#### Related work and scope.

Cline et al. [@cline1979] introduced the greedy algorithm. Cline--Rew [@clinerew1983] give a counterexample outside the pivot class; Higham [@higham1993] treats full-matrix 1-norm estimation. Higham's 1983 thesis [@higham1983msc] lacks these two exact questions; they appear in 1985 and again in 1987. We do not give the exact optimum or address modified or modern estimators.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the bounds, constructed the examples, and checked the original source and subsequent literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original question, bounds and construction, and exactly replayed both weighted greedy substitutions for the rational matrix.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
