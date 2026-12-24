-2.8ex -0.8ex -.2ex 1.45ex .2exStatement For fixed nonnegative integers
$p,q$, $p+q>0$, call $\mathcal F\subseteq 2^{[n]}$ a $(p,q)$-tilted
Sperner family with patterns if there are no distinct $A,B\in\mathcal F$
such that $p|A\setminus B|=q|B\setminus A|$ and every element of
$A\setminus B$ exceeds every element of $B\setminus A$. Long [@long]
asked for the sharp order for $(1,2)$, and Gerbner--Vizer [@gv Section
3] generalized this conjecture to unequal $p,q$ after proving a bound
with an extra factor $\sqrt{\log n}$.

::: theorem
**Theorem 1**. *Every such family has size $O_{p,q}(2^n/\sqrt n)$. For
$p\ne q$ the bound is sharp in order, so the original conjecture holds
for every fixed unequal pair.*
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exThe weighted bound For positive $p,q$,
reversing the ground set and exchanging the two sets reduces to
$p\le q$. For a subset $A$ let $a_t=|A\cap[t]|$,
$b_t=|([n]\setminus[t])\setminus A|$, and $D_t=p b_t-q a_t$. The
sequence $D_t$ falls by $p$ or $q$ at each step. Choose the last $t$
with $D_t\ge0$, so $0\le D_t<q$ (including the endpoint cases). Write
$\mathcal F_t$ for sets assigned to $t$. For completeness, the weighted
permutation estimate of Gerbner--Vizer \[Eq. (3)\] is
$$\sum_{A\in\mathcal F_t}\frac1{\binom t{a_t}\binom{n-t}{b_t}}\le q.$$
To see this, fix a residue of $b_t\bmod q$ and take independent uniform
permutations in the two intervals. Form sets with initial segments of
lengths $a=\lfloor p b/q\rfloor$ and $n-t-b$ respectively as $b$ varies
in that residue. Increasing $b$ by a multiple of $q$ increases $a$ by
the corresponding multiple of $p$. Thus two different sets constructed
in the same residue form a forbidden ordered pair. The expectation of
the number in $\mathcal F_t$ is at most one; summing over residues gives
the estimate.

-2.8ex -0.8ex -.2ex 1.45ex .2exRetaining the local decay Uniformly for
integers $0\le s\le m$, $$\binom ms\le \frac{C2^m}{\sqrt{m+1}}
   \exp\left[-c\frac{(s-m/2)^2}{m+1}\right]$$ for absolute $C,c>0$. The
central coefficient bound follows from Stirling. For
$s=\lceil m/2\rceil+u$, divide by the central coefficient and use the
product of consecutive ratios: the log of the $j$th ratio is at most
$-(2j-1)/(m+1)$, giving $-u^2/(m+1)$. Symmetry handles the lower half,
and adjusting constants handles parity and $m=0$.

Let $t_0=pn/(p+q)$, $X=a-t/2$, $Y=b-(n-t)/2$. The relation
$$0\le p b-q a=\frac{p+q}{2}(t_0-t)+pY-qX<q$$ implies
$X^2+Y^2\ge c_{p,q}(t-t_0)^2-C_{p,q}$ by Cauchy--Schwarz. Applying the
local bound to the two binomial factors in the weighted estimate gives
$$|\mathcal F_t|\le
 \frac{C_{p,q}2^n}{\sqrt{(t+1)(n-t+1)}}
 \exp\left[-c'_{p,q}\frac{(t-t_0)^2}{n+1}\right].$$ Unlike a hard
cutoff, this bound retains a summable Gaussian factor in the cutpoint.
For $|t-t_0|\le n\min(p,q)/(2(p+q))$, both $t,n-t$ are bounded below by
a positive multiple of $n$. The denominator is therefore
$\Omega_{p,q}(n)$ and the discrete Gaussian sums to $O_{p,q}(\sqrt n)$.
All other $t$ have an exponentially small factor. Summing proves
$O_{p,q}(2^n/\sqrt n)$.

If one of $p,q$ is zero the condition reduces to ordinary containment,
so Sperner's theorem applies. For unequal positive $p,q$, every family
consisting of one full level is admissible, since both nonempty ordered
differences have equal cardinality between distinct same-size sets. The
middle level gives the matching lower order. No sharp lower bound for
equal positive parameters or for $(0,0)$ is asserted.

#### Priority.

The underlying weighted permutation argument is due to Gerbner--Vizer;
the improvement is summing the local binomial Gaussian factor instead of
introducing a logarithmic cutoff. Long's earlier preprint [@long
arXiv:1311.5713v1, p. 4] explicitly asks to remove the subexponential
loss; the revised final questions ask for the sharp order. The stronger
leading constant in the earlier version remains open here. A limited
priority search found no later exact resolution.

#### AI Usage.

OpenAI Dot developed the Gaussian refinement and proof.

#### AI Reviewers.

Independent mathematical and primary-source review checked the exact
original statements, weighted cutpoint inequality and local binomial
summation.
