# Twenty terms suffice in the Erdős–Woods conjecture (1981)

Alexey Kravatskiy  
16 December 2026  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Theorem (conditional on the weighted Progressions theorem stated in OpenAI's manuscript of 14 December 2026).** If $x,y$ are positive integers and $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $0\le i<20$, then $x=y$. Here $\operatorname{rad}(n)$ is the product of the distinct primes dividing $n$, with $\operatorname{rad}(1)=1$.

Thus distinct starts can match for at most 19 terms. This is a sufficient length under the stated external input for the conjecture in [Woods’s 1981 thesis](https://web.stanford.edu/group/cslipublications/cslipublications/site/9781575867236.shtml), following [Erdős’s 1963 question](https://static.renyi.hu/~p_erdos/1963-14.pdf#page=46) about two consecutive terms. The result does not decide the stronger [three-term question](https://www.erdosproblems.com/850) or say that 20 is optimal.

[Balasubramanian, Shorey and Waldschmidt (1989), §4](https://doi.org/10.1007/BF01952052), and [Lebowitz-Lockard (2025), Theorem 4](https://arxiv.org/abs/2507.09899v1), give bounds depending on a starting integer. The 1989 paper also reports a bound of 20 matching terms from a version of Hall’s conjecture. The ordinary $abc$ conjecture implies finiteness of three-term exceptions (Langevin, as recalled in [Waldschmidt (2004), §2.1, Conjecture 2.2](https://arxiv.org/abs/math/0312440v2); see also [Balasubramanian, Langevin, Shorey and Waldschmidt (1996), Proposition 1, p. 297](https://doi.org/10.1007/BF01308722) with steps $d=d'=1$), and hence already implies existence of a sufficient length. OpenAI's [abc manuscript](https://github.com/openai/math/tree/main/preprints/The-abc-conjecture-December-11-2026) was dated 11 December and publicly released 12 December 2026, before this note. Its qualitative consequence is not a new historical-question resolution here. [Shorey and Tijdeman (2016), Theorem 9.1](https://arxiv.org/pdf/1612.05438#page=13), exclude three matching terms under Baker’s stronger explicit $abc$ conjecture; [Althöfer and Müller (2026)](https://arxiv.org/abs/2612.20200v1) revisit that case. Here we use the announced weighted progression inequality to give the explicit length 20. The deduction and the exact residue certificate are checked below; the external inequality itself has not been independently verified in this review. [OpenAI's Lean scope statement](https://github.com/openai/math/blob/main/lean/docs/385.md) does not cover the main results of its powerful-progressions paper.

## 1. Lower bound for the later start

Suppose $x<y$ and $k=20$ terms match. Set $R=\operatorname{rad}(\prod_{j=0}^{k-1}(y+j))$, and let $\omega$ count the primes dividing $R$. Each such prime divides both $x+j$ and $y+j$ for some $j$. Therefore $R\mid y-x$ and $y>R$.

Choose, for each $p\mid R$, one index $j_p$ maximizing $v_p(y+j_p)$; delete all indices so chosen. For each surviving index $i$, $v_p(y+i)\le v_p(i-j_p)$. The sum of these valuations for any $p$ is at most $v_p(j_p!(k-1-j_p)!)\le v_p((k-1)!)$. Thus the product of the surviving terms divides $(k-1)!$. At least $k-\omega$ terms survive, so if $\omega<k$ we have $y^{k-\omega}\le (k-1)!$.

Write $B_a$ for the product of the first $a$ primes. The block includes multiples of all eight primes at most 20, so $y>B_8=9699690$. Since $B_8^3>19!$, we have $\omega\ge18$. Then $y>B_{18}>19!$ forces $\omega\ge20$. In particular,
$$
 y>B_{20}=557940830126698960967415390.
$$

## 2. The weighted inequality

For $D=1$, parameter $b=\sqrt3$, and integer $N>1$, OpenAI’s [weighted Progressions theorem, 14 December 2026, pinned source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13000-L13040) states the external input used in this reduction:
$$
 A_0\log W_*(N)<C(v_2(N))+Y_0\log P_1(N)+K_0\log P_1(N^2-1).
$$
Here $P_1(M)=\prod_{v_p(M)=1}p$,
$$
 A_0=2-\frac{19}{6\sqrt3}, \qquad Y_0=2-\frac{2}{\sqrt3},\qquad K_0=\frac{7}{2\sqrt3},
$$
and the values of $C(m)$ for $m=0,1,2,\ge3$ are $15.625,14.22431,13.1952,13.3491$. The product $W_*(N)=\prod_p p^{w(v_p(N))}$ uses $w(m)=m$ for $m\le2$ and $w(m)=m+3.09+1.801(m-3)$ for $m\ge3$.

Use rational relaxations $A=0.1717<A_0$, $Y=0.8454>Y_0$, $K=2.0208>K_0$, and set $a=2.801A$. Since $Aw(m)=am-r_m$ with $(r_0,r_1,r_2,r_{\ge3})=A(0,1.801,3.602,2.313)$, the quoted estimate implies
$$
 a\log N<C(v_2(N))+
 \sum_p\bigl(r_{v_p(N)}+Y\mathbf1_{\{v_p(N)=1\}}\bigr)\log p
 +K\log P_1\big((N-1)(N+1)\big).
$$
Sum this at $N=y+i$ over the interior index set $I=\{1,\ldots,k-2\}$. Let $d_j=\#(\{j-1,j+1\}\cap I)$, and $m_{p,j}=\min(3,v_p(y+j))$. The coefficient of $\log p$ in the sum is
$$
 S_p=\sum_{j\in I}\bigl(r_{m_{p,j}}+Y\mathbf1_{\{m_{p,j}=1\}}\bigr)
     +\mathbf1_{\{p>2\}}K\sum_{j=0}^{k-1}d_j\mathbf1_{\{m_{p,j}=1\}}.
$$
Indeed an odd prime divides at most one of the two neighbors of a center, while 2 is never of exponent one in their product. For $p>k$, at most one term is divisible by $p$, so $S_p\le Q:=r_1+Y+2K=5.1962317$.

For each $p\le k$, and each $b\bmod p^3$, retain the coefficient and the set of positions divisible by $p^2$:
$$
 U_p(b)=S_p\log p+\mathbf1_{\{p=2\}}\sum_{j\in I}C(m_{2,j}),\qquad
 M_p(b)=\{j:0\le j<k,\ p^2\mid b+j\}.
$$
The right sides use the residues of $y$ at the indicated prime. The dyadic sum is used only at $p=2$. Use $M$ for the union of the actual $M_p$ over these primes.

Every $y+j$ is non-squarefree. Otherwise $y+j=\operatorname{rad}(x+j)\le x+j$, which contradicts $x<y$. Thus every position outside $M$ forces a repeated prime $p>k$. These primes are distinct, since no such prime divides two terms. Each forced prime contributes at most $r_2\log p$ rather than $Q\log p$. Let $\rho=Q-r_2=4.5777683$, let $q_1<q_2<\cdots$ be the primes exceeding $k$, and put $\theta(k)=\sum_{p\le k}\log p$. The sum from the large primes is at most
$$
 Q(\log R-\theta(k))-\rho\sum_{\ell=1}^{k-|M|}\log q_\ell .
$$
Let $F(M)$ be the maximum total $\sum_{p\le k}U_p(b_p)$ over all residue choices having union $M$. Since the sum of the left sides is at least $a(k-2)\log y$ and $R<y$, any matching pair satisfies
$$
 (a(k-2)-Q)\log y+Q\theta(k)
 <\max_M\left(F(M)-\rho\sum_{\ell=1}^{k-|M|}\log q_\ell\right). \tag{1}
$$

## 3. Exact evaluation

The rational coefficients have denominator dividing $D=10^7$. Use integer logarithm bounds $\ell_p^-\le T\log p\le\ell_p^+$ at scale $T=10^9$. For $1\le u/v\le2$, set $z=(u-v)/(u+v)$. The sum $2\sum_{j=0}^{15} z^{2j+1}/(2j+1)$ is a lower bound for $\log(u/v)$; its error is at most $2z^{33}/(33(1-z^2))$. Bounds for each $\log p$ follow by scaling $p$ by a suitable power of 2 and then rounding outwards.

For each small prime $p$, tabulate the largest upper bound for $DT\,U_p(b)$ at each identical set $M_p(b)$, using $\ell_p^+$. Starting with bound zero for the empty union, successively adjoin primes: for each old set $M$ and new set $M'$, add the two bounds, and keep the maximum at every union $M\cup M'$. For the eight small primes in order, the table has 4, 36, 498, 3130, 11890, 30786, 58510, and 86855 unions. By induction on the processed primes, its final entries bound $DT\,F(M)$ from above.

After subtracting $D\rho\sum_{\ell=1}^{k-|M|}\ell^-_{q_\ell}$ from each entry, the scaled right side of (1) has upper bound $2871402811576408401$. The lower sums of logarithm numerators at scale $T$ are $16087604469$ for $\theta(20)$ and $61586295094$ for $\log B_{20}$. Since $a(k-2)-Q=3.4605389>0$ and $y>B_{20}$, the left side of (1) exceeds its upper bound by at least
$$
 \frac{34605389\cdot61586295094+51962317\cdot16087604469-2871402811576408401}{10^{16}}
 =9.5764090409047838.
$$
This contradiction proves the theorem.

The residue enumeration, exact inequalities, and primorial comparison are certified by exact arithmetic. The computation enumerates residue sets, not pairs of starting integers.

## Related Work and Subsequent Results

The [18 December 2026 release of Luke Sernau's shorter Lean development](https://math.mit.edu/~drew/abc-lean/) of the Alpöge–Anonymous–Claude results includes the qualitative Erdős–Woods theorem (`erdos_woods`) and three-term finiteness (`erdos_woods_finite`), with independent machine checks reported by Andrew Sutherland. It does not give a sufficient length.

[justin, Hexagon 2612.04228v2 (19 December 2026)](https://hexagonmath.org/2612.04228v2) reports a stronger result: four consecutive positions suffice, even under one-sided prime-support containment. The manuscript derives the claimed radical bound using OpenAI’s independent-orders spectral height theorem and a separate finite computation. Its reported Lean checks do not cover the spectral derivation or execution of the search. If independently verified, this supersedes the conditional block length 20 established by the reduction here. The present note records the earlier proof of 16 December, not a claim about the best current bound. Neither result settles the three-term question.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the argument and wrote the proof and certificate.

## AI Reviewers

A separate OpenAI Dot review checked the source theorem and the mathematical argument and independently replayed the exact certificate.
