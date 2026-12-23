# Original question

Mark Lewko (Lewko 2016) asks how small $\mathcal S\subseteq 2^{[n]}$ can be if for every nonempty $B\subseteq[n]$ there is an $S\in\mathcal S$ with $S\subseteq B$ and $|S|>c|B|$, for fixed $0<c<1$. In the discussion he specifically asks for the precise asymptotic dependence of the lower bound on $c$. Write $M(n,c)$ for the integral minimum and $F(n,c)$ for the fractional minimum: assign each candidate $S$ nonnegative weight, require that the weights of qualifying subsets sum to at least one for each target, and minimize total weight.

Let $H(t)=-t\log t-(1-t)\log(1-t)$, with natural logarithms, and write $$d=1-c,\qquad v=e^{-H(c)/c}=c\,d^{(1-c)/c},\qquad
 x_*=\frac{v}{1+v},\qquad R=\log(1+v).$$



**Theorem 1**. *For every fixed $0<c<1$, $$F(n,c)\sim C(c)\sqrt n\,e^{Rn},\qquad
 F(n,c)\le M(n,c)\le \left\lceil(n+1)\log 2\, F(n,c)\right\rceil .$$ In particular, $\lim_{n\to\infty} n^{-1}\log M(n,c)=R$. The fractional constant is $$C(c)=\sqrt{2\pi x_*d}\,(1-d^{1/c})\,U(c).$$ $$U(c)=
 \begin{cases}
 d^{-1/c}\,p^{-1}\displaystyle\sum_{j=0}^{p-1}d^{j/p},&
             c=p/q \text{ in lowest terms},\\[4pt]
 d^{-1/c}(d-1)/\log d,&c\text{ irrational}.
 \end{cases}$$*



# The exact fractional optimum

Set $A=\lfloor cn\rfloor+1$. Candidates of size larger than $A$ can be replaced by any one of their $A$-subsets, which still qualify for every previously covered target. Averaging the fractional weights over ground-set permutations makes them constant on each rank. Put $$b_a=\max\{1,\lceil(a-1)/c\rceil\},\qquad 1\le a\le A .$$ These are the smallest target sizes at which the required size is $a$; they are strictly increasing, $a\le b_a\le n$, and $\lfloor cb_a\rfloor+1=a$. At every other target size with the same threshold the fractional constraint is weaker, because $\binom b j$ is nondecreasing in $b$. Define $$R_a=\frac{\binom n a}{\binom{b_a}a},\qquad
 P_{aj}=\frac{\binom{b_a}j}{\binom{b_j}j}\quad(j\ge a).$$ With $w_j$ equal to the weight per rank-$j$ set times $\binom{b_j}j$, the program is $$\min\sum_j R_jw_j,\qquad w_j\ge0,\quad
 \sum_{j\ge a}P_{aj}w_j\ge1\quad(1\le a\le A).$$ The optimum is obtained by setting every row to equality and solving backwards.

Indeed, $P_{aj}\le P_{a,a+1}P_{a+1,j}$ for $j>a$, since for $m<M$ the ratio $\binom m j/\binom Mj$ decreases in $j$ on its support. Starting with $w_A=1$, the next row’s equality proves $1-P_{a,a+1}\le w_a\le1$ inductively. In fact $$P_{aj}\le (b_a/b_j)^j\le e^{-c(j-a)},$$ since $b_j-b_a\ge j-a$ and $j>cb_j$. For the dual, set $y_1=R_1$ and successively $y_j=R_j-\sum_{i<j}P_{ij}y_i$. The consecutive binomial ratio gives $P_{ij}\le P_{i,j-1}P_{j-1,j}$ for $i<j$, including zero numerators. Thus the previous dual equality gives $$y_j\ \ge\ R_j-R_{j-1}P_{j-1,j}>0,\qquad
 \frac{R_{j-1}P_{j-1,j}}{R_j}
     =\frac{b_{j-1}-j+1}{n-j+1}<1.$$ Therefore the primal and dual have equal values, and strict dual positivity forces all primal rows tight for any optimum. This proves uniqueness among rank-symmetric weights.

For the integral upper bound take $\lceil(n+1)\log 2\,F(n,c)\rceil$ draws from the normalized fractional weights. A target is covered with probability at least $1/F(n,c)$ in each draw. A union bound over the fewer than $2^n$ targets gives positive probability that all are covered. Repeated draws can be discarded. Conversely an integral cover gives a fractional one.

# The fractional equivalent

The function $f(x)=H(x)-xH(c)/c$ has its unique maximum $R$ at $x_*\in(0,c)$, and $f''(x_*)=-1/[x_*(1-x_*)]$. For $|a-nx_*|\le n^{3/5}$ put $\eta_a=b_a-a/c$. Uniform Stirling asymptotics give $$R_a=(1+o(1))\sqrt{\frac{d}{1-x_*}}\,
 d^{\eta_a}\,e^{nR}
 \exp\left(-\frac{(a-nx_*)^2}{2nx_*(1-x_*)}\right).$$ Here the derivative of $bH(a/b)$ in $b$ is $-\log(1-a/b)$, giving the factor $d^{\eta_a}$ in the ratio. Outside this band, the standard binomial entropy bounds and $|b_a-a/c|=O_c(1)$ give $R_a\le O_c(n+1)e^{nf(a/n)}$. For bounded $a$ absorb the rounding directly into the constant, and otherwise apply the same bounded derivative. The sum off the band is negligible since $f''\le-4$.

In the band, $w_a=1-d^{b_{a+1}-b_a}+o(1)$ uniformly. Subtract the equality for row $a+1$ multiplied by $P_{a,a+1}$ from row $a$: $$w_a=1-P_{a,a+1}+
 \sum_{j>a+1}(P_{a,a+1}P_{a+1,j}-P_{aj})w_j .$$ At each fixed offset $j-a$, the ratio $P_{aj}=\binom{b_a}j/\binom{b_j}j$ is $d^{b_j-b_a}+o(1)$ uniformly, by reducing the upper binomial index one step at a time. Thus each fixed term in the sum tends to zero; its tails are uniformly geometric by the bound above.

Since $$d^{\eta_a}\bigl(1-d^{b_{a+1}-b_a}\bigr)
   =d^{\eta_a}-d^{1/c}d^{\eta_{a+1}},$$ its mean over long integer intervals tends to $(1-d^{1/c})U(c)$, uniformly in the initial index. For rational $c=p/q$, the values of $\eta_a+1/c$ over a period are $0,1/p,\ldots,(p-1)/p$. For irrational $c$, the fractional parts of $(a-1)/c$ are equidistributed uniformly over the starting index: the nonconstant Fourier averages have uniformly bounded geometric-sum numerators. Approximating the bounded rounding function, with its single jump, by continuous upper and lower bounds gives the integral defining $U(c)$.

On a Gaussian window of width $L\sqrt n$ about $nx_*$, take blocks of length $\lfloor n^{1/4}\rfloor$ to replace this bounded factor by its interval mean. The Gaussian factor varies by $o(1)$ per block for fixed $L$. The tails outside the Gaussian window but inside the band are bounded by Gaussian tails uniformly in $n$, so we can let $L\to\infty$. The Gaussian sum is asymptotic to $\sqrt{2\pi n x_*(1-x_*)}$. Multiplying these factors proves the stated $C(c)$.

For example, $c=1/2$ gives $e^R=5/4$ and $C(c)=3\sqrt{\pi/5}$. As $c\downarrow0$, $R=c/e+O(c^2)$.

# Related work and scope

Petrov’s random upper bound and Sawin’s fixed-rank incidence lower bound in (Lewko 2016) imply the exponential rate by uniform entropy estimates. Our additional results are the exact fractional optimizer and its asymptotic equivalent. Left to Solve (Left to Solve contributors 2026) proves a restricted two-block upper bound for $c<1/2$. The integral polynomial prefactor remains open.

# AI Usage

OpenAI Dot derived the primal and dual recurrences and rounding constant, checked priority and wrote the proof. Numerical recurrence evaluation was only diagnostic.

# AI Reviewers

A separate OpenAI reviewer checked the reduction, certificates, asymptotics, rounding and original scope.





Left to Solve contributors. 2026. “A Two-Block Covering-Family Bound.” Left to Solve problem mo-229548, proof pull request 175548. <https://github.com/lefttosolve2/open-math-agents/pull/175548>.





Lewko, Mark. 2016. “How Small Can a Set System Containing a Large Subset of Every Set Be?” MathOverflow question 229548, including the answers by Fedor Petrov and Will Sawin. <https://mathoverflow.net/questions/229548>.




