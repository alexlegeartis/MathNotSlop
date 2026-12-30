#### Original problem.

Armstrong [@armstrong2009 Open Problem 3.5.11, p. 64], first posted in 2006, asks for the mode of the sequence $\{\operatorname{Nar}^{(k)}(W,i)\}_{i=0}^r$, and then suggests it is at least $r/(k+1)$. We retain his increasing-rank convention. Our input is his explicit coefficient table (Figure 3.4) and mean (Theorem 3.5.9); the question about the strongly Sperner property is different.

::: theorem
**Theorem 1**. *Let $W$ be a finite Coxeter group of rank $r$, $k\ge1$, and $P(t)=\sum_i a_i t^i$ its Fuss--Narayana rank polynomial. Every zero of $P$ is real and negative. Every mode belongs to $\{\lfloor r/(k+1)\rfloor,\lceil r/(k+1)\rceil\}$, and if $W$ is irreducible and $k\ge2$, the unique mode is $\lfloor(r+1)/(k+1)\rfloor$. For $k=1$ exactly the central rank(s) are modes.*
:::

#### Real roots: classical types.

Write $Q(t)=t^rP(1/t)$. For types $A_r,B_r$, Armstrong's table gives respectively $$Q_A=\sum_{j=0}^r\frac{\binom rj\binom{k(r+1)}j}{j+1}t^j,\qquad
 Q_B=\sum_{j=0}^r\binom rj\binom{kr}j t^j.$$ Both are instances $F_c={}_2F_1(-r,-M;c;t)$ with $c=2,1$, $M\ge r$. Pfaff's transformation gives $(1-t)^r{}_2F_1(-r,M+c;c;t/(t-1))$, a constant multiple of $(1-t)^r P_r^{(c-1,M-r)}(1-2t/(t-1))$. The classical Jacobi root theorem [@szego] and the bijection $t/(t-1):(-\infty,0)\to(0,1)$ imply $r$ simple negative zeros. For $I_2(m)$, $Q=1+mk t+k(mk-m+2)t^2/2$, whose discriminant is $k(m-2)(mk+2)>0$.

For $D_n$, $n\ge4$, set $M=k(n-1)+1$ and $F={}_2F_1(-n,-M;1;t)$. The reversed table coefficients are $\binom nj\binom{M-1}j+\binom{n-2}{j-2}\binom Mj$, hence $$Q=F-tF'/M+t^2F''/[n(n-1)]=AF+BF',$$ where the hypergeometric equation gives $$A=1+\frac{Mt}{(n-1)(1-t)},\quad
 B=-\frac{t\bigl(n(n-1)(1-t)+M[1+(n+M-1)t]\bigr)}
 {Mn(n-1)(1-t)}.$$ On $t<0$, $B$ changes sign once, from negative to positive, at $$t_0=-\frac{n(n-1)+M}{M(n+M-1)-n(n-1)}.$$ We have $B'(t_0)>0$, $A(t_0)>0$ (the latter's numerator after clearing positive denominators is $(n-2)M^2$). The simple negative zeros of $F$ have alternating derivative signs. At those zeros $Q=BF'$, so every interior interval on one side of $t_0$ has a zero of $Q$. If $t_0$ lies inside an interval between consecutive zeros of $F$, $Q(t_0)=A(t_0)F(t_0)$ has the opposite sign to both endpoint values of $Q$, giving two zeros there. If $t_0$ lies outside all zeros of $F$, there is one extra zero in the left exterior interval (all $B>0$, compare the leading sign and the first-root sign) or the right exterior interval (all $B<0$, compare the last-root sign and $Q(0)=1$). Finally, if $t_0$ is itself a zero of $F$, then $Q'(t_0)=(A+B')F'(t_0)\ne0$; its sign gives a zero in each adjacent interior interval when present, and every other interval also has a zero. In every case these are $n$ distinct negative zeros.

#### Exceptional types.

Use $c_j(k)=a_{r-j}(k)$ from Figure 3.4 of [@armstrong2009], and the common denominator $L=6720$. At $t=a/(100k)$ the sign of $Q$ is the sign of an integer polynomial $$F_{W,a}(k)=\sum_{j=0}^{r} Lc_j(k)a^j(100k)^{r-j}.$$ The increasing integer lists below each have $r-1$ entries. $$\begin{array}{c|l}
H_3&-150,-30\\
H_4&-200,-75,-10\\
F_4&-170,-70,-10\\
E_6&-210,-120,-70,-35,-10\\
E_7&-230,-135,-90,-50,-25,-8\\
E_8&-250,-160,-105,-70,-40,-20,-5
\end{array}$$ For the $j$-th entry in each list, the coefficients of $(-1)^{r-j}F_{W,a}(10+u)$ are nonnegative, with a strictly positive constant. These 26 polynomial identities follow by expanding the displayed products and collecting powers of $u$ in exact integer arithmetic. Thus for all integers $k\ge10$, these interior alternating signs, together with the signs $(-1)^r$ at $-\infty$ and $+1$ at zero, give $r$ distinct negative zeros. For $k=1,\ldots,9$ the verifier checks the same sign alternation by scanning rational nodes $t=a/(100k)$ for $-2000\le a<0$; all 234 required interior signs are found by exact arithmetic. This is an infinite-parameter symbolic certificate with only the nine initial parameters checked finitely.

#### Products and the mean.

The rank polynomial factors over direct products of Coxeter groups, since multichains and ranks factor and add, respectively. Every normalized rank polynomial is therefore $\prod_{\ell=1}^r(1-p_\ell+p_\ell t)$ with $0<p_\ell<1$, the probability generating function of a sum of independent Bernoulli variables. Armstrong's Theorem 3.5.9 gives mean $r/(k+1)$. Darroch's mode theorem [@darroch1964] places every mode within strict distance 1 of this mean. For $k=1$, self-duality gives the central rank or both central ranks. For an arbitrary reducible group $W=\prod_{\ell} W_\ell$ and nonintegral mean, compute just the two coefficients $$[t^b]\prod_\ell P_{W_\ell}(t),\quad
 b=\lfloor r/(k+1)\rfloor,\ \lceil r/(k+1)\rceil.$$ The larger coefficient determines the unique mode; equality gives both. This is an exact criterion, not a claim of a rank-only formula for all reducible groups. Rank zero is immediate.

#### Exact irreducible modes.

Assume $k\ge2$, write $r=(k+1)q+s$, $0\le s\le k$. The preceding theorem reduces the problem to comparing $a_{q+1}$ and $a_q$ if $s>0$. For $A_{n-1}$, $n=r+1$, their ratio comes from $$\frac{a_{i+1}}{a_i}=\frac{(n-i)(n-1-i)}{(i+1)((k-1)n+i+2)}.$$ At $i=q$ the numerator minus denominator is $n(s+1-k)-2(q+1)$, negative if $s<k$, strictly positive if $s=k$. For $B_r$ the corresponding ratio is $(r-i)^2/[(i+1)((k-1)r+i+1)]$, with difference $r(s+1-k)-2q-1$, of the same signs.

For $D_n$, put $K=k(n-1)$, $j=n-i$, $M=K+1$, $H=M-j$. Comparing the two explicit summands of $a_i=\binom ni\binom K{n-i}+\binom{n-2}i\binom{K+1}{n-i}$ shows $a_{i+1}-a_i$ has the sign of $$\begin{aligned}
S={}&j^2[n(n-1)(H+1)+M(j-1)(j-2)]\\
 &-(i+1)(H+1)[n(n-1)H+Mj(j-1)].
\end{aligned}$$ Indeed, the second-to-first summand ratio is $Mj(j-1)/[n(n-1)H]$ and the ratio of consecutive first summands is $j^2/[(i+1)H]$; all denominators are positive. Set $i=q$, $n=(k+1)q+s$. Here are the exhaustive substitutions, with $X,Y,Z$ independent nonnegative integers: $$\begin{array}{c|l|r|r}
 & (q,k,s)&\text{desired sign}&\text{signed constant}\\\hline
s=k,q>0&(1+X,2+Y,2+Y)&+&288\\
s=k,q=0&(0,4+Y,4+Y)&+&528\\
s=0,q>0&(1+X,2+Y,0)&-&128\\
1\le s<k,q>0&(1+X,2+Y+Z,1+Y)&-&234\\
1\le s<k,q=0&(0,5+Y+Z,4+Y)&-&336
\end{array}$$ The signed polynomial after each substitution has nonnegative coefficients, with the displayed positive constant; the verifier expands the five polynomials exactly. Thus the unique mode is $q+1$ precisely for $s=k$. Type $I_2(m)$ has unique mode 1 for $k=2$, 0 for $k\ge3$, by its three coefficients. For the six exceptional groups, the verifier checks $2\le k\le r$ directly, then nonnegativity of the coefficients of $L(a_0-a_1)$ at $k=r+1+u$, with positive constant, giving mode 0 for all $k\ge r+1$. This proves the formula in every irreducible type.

For $W=A_4$, $k=2$, the sequence $42,120,90,20,1$ has mode 1, smaller than the mean $4/3$, refuting the proposed lower inequality.

#### Related work and scope.

Armstrong, Fomin--Reading and Athanasiadis already gave the casewise coefficient information. He [@he2026armstrong Theorem 3.1, Corollary 3.2 and Theorem 4.1], in a preprint first published on 3 December 2026, determined the modes in all irreducible types by adjacent coefficient comparisons, proved the exact modal-interval criterion for arbitrary direct products, and disproved Armstrong's proposed lower bound. Thus the original question was answered before this note's posting on 24 December 2026. Our proof gives a simpler rank-only formula in the irreducible case and an all-group two-candidate criterion via real-rootedness; the type $D$ adjacent comparison is already present in He's proof. The classical type $A,B$ hypergeometric real-rootedness is known, and Brändén [@branden2006 Theorem 7.1 and Corollary 7.2] established the ordinary ($k=1$) finite Weyl-group case, including type $D$. The all-$k$ argument here and its modal consequences are retained as mathematical refinements, not as a first solution of the original question. No rank-only mode formula for reducible groups or assertion about the separate strongly Sperner question is made.

# AI Usage {#ai-usage .unnumbered}

The problem search, derivation, and preparation of this note were carried out by OpenAI Dot.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent root-agent review checked the primary question and coefficient table, the classical and type-$D$ real-rootedness argument, and independently replayed all exact symbolic and finite sign checks. A subsequent independent review on 30 December 2026 verified the earlier answer of He and the real-rootedness and mode proofs retained here. No Lean formalization or human expert review is claimed.
