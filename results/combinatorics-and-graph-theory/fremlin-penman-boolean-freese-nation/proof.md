# The question

Write $B_m=2^{[m]}$ ordered by inclusion. A Freese–Nation function on a poset $P$ assigns a list $f(x)\subseteq P$ to each point so that $f(x)\cap f(y)\cap[x,y]\ne\varnothing$ whenever $x\leq y$. In the original convention, $\operatorname{FN}(P)$ is the least integer $r$ for which every list can have size strictly less than $r$. Fremlin and Penman asked for the limit $\lim_{m\to\infty}\operatorname{FN}(B_m)^{1/m}$ in Problem BCC18.1 (Fremlin and Penman 2001, 1–2). They reported the interval $[2/\sqrt3,\sqrt[3]3]$ for its value.



**Theorem 1**. *There are absolute constants $C_1,C_2>0$ such that $$C_1(2/\sqrt3)^m\;\leq\;\operatorname{FN}(B_m)
 \;\leq\; C_2 m^2(2/\sqrt3)^m \qquad(m\ge1).$$ In particular the requested limit is $2/\sqrt3$.*



# Lower bound

For completeness we recover the original lower rate. Suppose $6\mid m$, choose the endpoint ranks $a=m/3$ and $b=2m/3$, and let $M=\max_X|f(X)|$. For each middle set $C$ let $L_C$ be the $a$-sets $A\subseteq C$ with $C\in f(A)$, and $R_C$ the $b$-sets $B\supseteq C$ with $C\in f(B)$. The rectangles $L_C\times R_C$ cover all comparable pairs in the two ranks. Either $|C|\leq m/2$ and $|L_C|\leq\binom{m/2}{a}$, or the corresponding bound holds for $|R_C|$. It follows that $$\binom ma\binom{m-a}{b-a}\leq\sum_C|L_C||R_C|
 \leq \binom{m/2}{a}\sum_C(|L_C|+|R_C|)
 \leq 2M\binom{m/2}{a}\binom ma.$$ Stirling’s formula gives $M\geq c(2/\sqrt3)^m$ for an absolute $c>0$. Restricting to a principal Boolean sublattice preserves the interval condition, so the same order follows for every $m$ by taking the preceding multiple of $6$.

# Optimizing the rank split

Let $H(s)=-s\log s-(1-s)\log(1-s)$, and $E(d,u)=dH(u/d)$, with continuous extension at zero. All logarithms are natural. For lower and upper rank proportions $x$ and $1-y$, set $d=1-x-y$. A middle rank is $x+u$ with $0\leq u\leq d$; put $v=d-u$. The logarithmic loads per coordinate will be $$\begin{split}
 L&=E(d+y,u)-E(d,u)
 =(d+y)\log(d+y)-(v+y)\log(v+y)-d\log d+v\log v,\\
 R&=E(d+x,v)-E(d,v)
 =(d+x)\log(d+x)-(u+x)\log(u+x)-d\log d+u\log u.
\end{split}$$



**Lemma 1**. *The maximum over $x,y,d\geq0$, $x+y+d=1$, of $\min_{0\le u\le d}\max(L,R)$ is $$K_0=\tfrac12\log(4/3).$$ The unique maximizing split has $x=y=d=1/3$ and $u=v=1/6$.*





*Proof.* At a boundary point $xyd=0$, one can choose a middle with both loads zero. For $x,y,d>0$, $L$ strictly increases and $R$ strictly decreases with $u$ along $u+v=d$: for example, $L=\int_0^u\log(1+y/(d-t))\,dt$. The minimum is at the unique interior crossing $L=R$. The minimized value is continuous on the closed simplex by parameterizing $u$ as $ds$, $s\in[0,1]$. At the displayed symmetric point direct substitution gives $K_0>0$, so a global maximum $K$ occurs in the interior.

Apply Lagrange multipliers at a maximum, with constraints $L=R$ and $x+y+u+v=1$. Their gradients are independent since changing $u-v$ with sum fixed changes $L-R$ strictly. The stationary combination is $\theta L+(1-\theta)R$ for $0<\theta<1$, as the two derivatives in that direction have opposite signs. The four partial derivatives of this combination are equal; by degree-one homogeneity their common value is $K$. Put $s=u/d$, $t=v/d$, and set $$A=\log\frac{d+y}{v+y},\quad B=\log\frac{d+y}{d},
 \quad C=\log\frac{d+x}{u+x},\quad D=\log\frac{d+x}{d}.$$ The partials of $L$ in order $x,y,u,v$ are $(0,A,B,A+\log t)$, and those of $R$ are $(C,0,C+\log s,D)$. Therefore $$K=\theta A=(1-\theta)C,\qquad
 \theta B=-(1-\theta)\log s,\qquad
 (1-\theta)D=-\theta\log t .$$ Substitute $A=-\log(1-s e^{-B})$, $C=-\log(1-t e^{-D})$. Since $s+t=1$, $$(1-e^{-K/\theta})^\theta+
 (1-e^{-K/(1-\theta)})^{1-\theta}=1.                     \tag{1}$$

We show the left side at $K_0$ is at least $1$, with equality only at $\theta=1/2$. Set $F(p)=(1-e^{-K_0/p})^p$ and $F(0)=1$. For $X=K_0/p$ let $$J=-\log(1-e^{-X})+\frac{X}{e^X-1}.$$ Then $(\log F)'=-J<0$ and $(\log F)''=-X^2e^X/[p(e^X-1)^2]\geq -1/p$. For $p\geq1/3$ we have $X<7/16$ since $e^{7/24}>4/3$. Taylor’s inequality gives $1-e^{-X}\leq X e^{-X/2+X^2/6}$, and $X/(e^X-1)\geq1-X/2$. Hence $J\geq1-\log X-X^2/6>\sqrt3$. For the last inequality, use $e^{4/5}<16/7$ (sum through the quadratic term and bound the tail geometrically), and $1+4/5-(7/16)^2/6>\sqrt3$. It follows that $F''/F=J^2+(\log F)''>0$ on $[1/3,1]$. Jensen’s inequality gives $F(p)+F(1-p)\geq 2F(1/2)=1$ on $[1/3,2/3]$, with equality only at $p=1/2$.

For $0\leq p\leq1/3$, split into $[0,1/5]$, $[1/5,1/4]$, $[1/4,3/10]$, and $[3/10,1/3]$. Decrease of $F$ gives strict lower bounds for $F(p)+F(1-p)$, respectively the four sums of the paired entries in the last column of the table. To verify the table, for each row $p=i/j$ one checks $(3/4)^j\leq b^{2i}$ and $(1-b)^i\geq c^j$ with at least one strict, which gives $F(p)>c$. $$\begin{array}{c|c|c}
p&b&c\\ \hline
1/5&49/100&87/100\\
1&87/100&13/100\\ \hline
1/4&9/16&81/100\\
4/5&17/20&1/5\\ \hline
3/10&31/50&37/50\\
3/4&83/100&13/50\\ \hline
1/3&13/20&7/10\\
7/10&102/125&3/10
\end{array}$$ Each sum is at least $1$; the other tail follows by symmetry. Now the left side of (1) is strictly increasing in $K$, so $K\leq K_0$. Equality forces $\theta=1/2$ and then $s=t=1/2$, $B=D=\log2$, and $x=y=d=1/3$. ◻



# Sampling the middle sets

For integer ranks $a\leq b$, apply the lemma to $x=a/m$, $y=1-b/m$ and round the chosen middle to an integer rank $c$. There is an absolute constant $C_0$ such that $$\frac{\max\{\binom{m-a}{c-a},\binom{b}{b-c}\}}
      {\binom{b-a}{c-a}}\leq C_0 e^{mK_0}.               \tag{2}$$ Here are the uniformity details. The estimates $e^{E(n,j)}/(n+1)\leq\binom nj\leq e^{E(n,j)}$ follow by using the binomial law of parameter $j/n$, for which $j$ is a mode. Changing $j$ by one in the entropy changes it by $O(\log(m+1))$ uniformly for $n\leq m$, by integrating $\log((n-j)/j)$. Away from a fixed small neighborhood of the unique maximizing rank pair $(1/3,2/3)$, continuity gives a fixed strict gap below $K_0$, which absorbs these polynomial losses. In that neighborhood the continuous middle is near $1/2$ by continuity of the unique crossing. All entries and complements in the three binomials are then bounded below by a constant times $m$. Uniform Stirling bounds give the same order $m^{-1/2}$ prefactor in numerator and denominator, and rounding changes each entropy by only $O(1)$ there. This proves (2).

For each pair $a<b$, independently sample rank-$c$ sets $C$ with probability $$p=\min\{1,20m/\binom{b-a}{c-a}\}.$$ For each sampled set, put $C$ in the list of every rank-$a$ subset of $C$ and every rank-$b$ superset of $C$. Each interval between these ranks contains exactly $\binom{b-a}{c-a}$ possible middle sets. Its failure probability is zero if $p=1$, and at most $e^{-20m}$ otherwise. There are at most $3^m$ comparable pairs.

For a given endpoint and a given rank pair, the number of sampled sets added is binomial with mean at most $U=20m\max(1,C_0)e^{mK_0}$ by (2). At tilt $\log2$, the exponential Markov bound gives probability at most $e^{-(2\log2-1)U}\leq e^{-7m}$ to reach $2U$. Union bounds over the intervals and at most $2m\,2^m$ endpoint roles leave positive probability that all requirements hold simultaneously. Each set participates only in rank pairs involving its own rank, so it receives at most $O(mU)$ entries. Add the set itself for the equal-endpoint requirements. This proves the upper bound and the theorem.

# AI Usage

OpenAI Dot found the original question, developed the rank-sampling construction and entropy optimization, checked the rational comparisons, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review independently checked the original statement, stationary equations, scalar inequality, rounding estimates and simultaneous probability bounds. No formal proof assistant verification is claimed.





Fremlin, D. H., and D. B. Penman. 2001. “Freese–Nation Numbers of Posets.” Problem BCC18.1 in Peter J. Cameron (ed.), Problems from the Eighteenth British Combinatorial Conference. <https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/bccp18.pdf#page=2>.




