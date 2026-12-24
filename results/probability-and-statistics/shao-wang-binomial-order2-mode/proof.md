# Proof

::: theorem
**Theorem 1**. *Let $R_n$ count disjoint $11$ blocks in $n$ fair independent Bernoulli trials, pairing from the beginning of each maximal success run. Its unique mode is $\lfloor(n+1)/6\rfloor$. For $0\le r\le\lfloor n/2\rfloor$, $\Pr(R_n=r+1)>\Pr(R_n=r)$ precisely when $n\ge6r+5$, and the reverse strict inequality holds otherwise.*
:::

For $n=2m$ this refutes Conjecture 9 of [@sw p.221] exactly at positive multiples of three for $m$; e.g., at $n=6$ the counts are $21,30,12,1$. This is not the more general arbitrary-order and arbitrary-success-probability question.

# Proof

Let $C(n,r)$ count binary words with $r$ disjoint success pairs. Greedy parsing uniquely divides a word into tiles $0$, $10$, $11$, with an optional final singleton $1$. Mark the $11$ tile by $u$; hence $$\sum_{n,r\ge0}C(n,r)x^nu^r=\frac{1+x}{1-x-(1+u)x^2}.$$ Set $g=(1-x-x^2)^{-1}$, $m=r+1$, $T=n-2r$, $s=T-4m$. Extracting the difference $D=C(n,r+1)-C(n,r)$ yields $$D=[x^T](1+x)^2(2x-1)g^{m+1}.$$ Since $xg'/g-4=(2x-1)(4+3x)g$, differentiate $f=(1+x)^2g^m$, divide by $4+3x$, and use $x f'/(4+3x)=x(f/(4+3x))'+3xf/(4+3x)^2$. Extract coefficients to obtain $$mD=[x^T]g^m(sA-xB)=[x^T]g^m((s-1)A+C),$$ where $$A=\frac{(1+x)^2}{4+3x},\quad B=\frac{(1+x)(5+3x)}{(4+3x)^2},
 \quad C=\frac{(1+x)(4+2x)}{(4+3x)^2}.$$ The functions $Ag,Bg,Cg$ have strictly positive coefficients. This follows directly from $$Ag=\frac{1+2x}{5}g+\frac1{5(4+3x)},\quad
 Bg=\frac{1+x}{5}g+\frac{9(1+x)}{5(4+3x)^2},$$ $$Cg=\frac{2x}{5}g+\frac{4+18x/5}{(4+3x)^2}.$$ Indeed, the coefficients of $g$ are Fibonacci numbers, all at least one. The absolute correction coefficients are at most $1/20$, $9/80$, and $1/4$, respectively, since $(3/4)^j|1-j/a|\le1$ for $a=3,5$ (for $j>a$, bound by $(j/3)(3/4)^j\le1$). In the last identity the constant term is $1/4$; all subsequent principal coefficients are at least $2/5$. For the first two identities principal coefficients are at least $1/5$. Multiplying by $g^{m-1}$ preserves strict positivity.

If $s<0$, the first coefficient formula gives $D<0$; if $s=0$, it also gives $D<0$ because $T=4m\ge4$. For $s\ge1$ the second formula gives $D>0$. As $s=n-6r-4$, this is exactly the claimed threshold. Dividing by $2^n$ and locating the sign change proves the assertion, including the final difference to zero.

#### Scope.

The original distribution and run interpretation are due to the earlier literature; the exact coefficient-sign identity gives the corrected full fair order-two result. An integer replay of every difference for $n\le1000$ is included as a diagnostic, not part of the proof.

#### AI Usage.

OpenAI Dot derived the adjacent coefficient identities and positivity proof.

#### AI Reviewers.

Independent source and mathematical review checked the coefficient algebra and exact original statement.
