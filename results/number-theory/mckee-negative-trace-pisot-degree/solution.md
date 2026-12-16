# The least degree of a negative-trace Pisot number (2000)

## Introduction

A Pisot number is a real algebraic integer $\alpha>1$ all of whose other conjugates lie in the open unit disk. McKee [p. 373](https://matwbn.icm.edu.pl/ksiazki/aa/aa93/aa9345.pdf#page=1) asked for the least degree of a Pisot number of negative trace. McKee and Smyth [§9.1](https://doi.org/10.4153/CJM-2011-051-2) gave an example of degree $16$ and asked if that degree is minimal.

**Theorem 1**. *A negative-trace Pisot number has degree at least $16$. The bound is attained.*

The proof of the lower bound has two steps. First we show that a Pisot polynomial of degree at most $15$ would give two real-rooted polynomials with small degree and trace. We then enumerate and test all such pairs. Our only classification input is the result of McKee and Smyth [2004 trace classification](https://webhomes.maths.ed.ac.uk/~chris/preprints/McKee_Smyth_ANTS.pdf) that a totally positive algebraic integer of degree $d\leq 9$ has trace greater than $2d-2$. In particular a Salem number of degree at most $16$ has trace at least $-1$, by applying the result to $\tau+\tau^{-1}+2$, of degree $\tfrac12[\mathbb Q(\tau):\mathbb Q]$. The least Salem degree for trace $-1$ is $8$ [2004 trace classification](https://webhomes.maths.ed.ac.uk/~chris/preprints/McKee_Smyth_ANTS.pdf).

## Reduction to real-rooted polynomials

Suppose that $P$ is the monic minimal polynomial of a Pisot number $\alpha$ of degree $3\leq n\leq15$ and negative trace $T\leq-1$. Degrees one and two cannot give negative trace. Write the other conjugates as $\beta_i$. Put $q=n-1$ and $u=1+\alpha$. As $P(-1)$ is a nonzero integer, Jensen's inequality gives $$1\leq |P(-1)|
  \leq u\left(2-\frac{2u}{q}\right)^{q/2}.$$ Indeed, $\lvert 1+\beta_i\rvert^2\leq2+2\operatorname{Re}\beta_i$ and $\sum_i\operatorname{Re}\beta_i=T-\alpha\leq-u$. For fixed $u<q$ the right-hand side increases with $q$; at $q=14$ it decreases for $u\geq9$, where at $u=9$ it equals $9(5/7)^7<1$. Hence $$
 \alpha<8,\qquad 0<|P(0)|<8.$$

Write $P^*(z)=z^nP(1/z)$ and $C_\pm=zP\pm P^*$. By Rouché's theorem applied to $zP\pm tP^*$ for $0<t<1$, each $C_\pm$ has at most one exterior root, counted with multiplicity. Any such root is real and occurs with its reciprocal inside the disk. Since $C_+(1)=2P(1)<0$, $C_+$ has an exterior root $>1$.

For a complex number $\gamma$, write $b_\gamma(z)=(z-\gamma)/(1-\overline\gamma z)$ and put $r=1/\alpha$. On the unit circle and away from the poles, the function $$w(z)=\frac{zP(z)}{P^*(z)}=\frac{z}{b_r(z)}\prod_{i} b_{\beta_i}(z)$$ has absolute value one. The polynomials $P,P^*$ have no common root: otherwise irreducibility would make them proportional, contradicting the Pisot modulus condition for $n\geq3$. At an exterior zero of either companion, $|w(z)|=1$, while every factor $|b_{\beta_i}(z)|>1$. The root cannot be $-s$ for $s>1$, since then $|z/b_r(z)|=s(s+\alpha)/(1+s\alpha)>1$. For a positive exterior root $s\geq\alpha$, the inequality $s(s-\alpha)<\alpha s-1$ gives $s+s^{-1}<2\alpha$, and the same bound is immediate if $s<\alpha$. In particular every exterior pair has sum less than $16$.

The irreducible factor containing an exterior root includes its reciprocal: if it has a unit-circle conjugate, that conjugate and its inverse are conjugate to one another, so the factor is reciprocal. Otherwise its degree is at most two. The degree-one case is impossible because the constant coefficient of $C_\pm$ has modulus one. Thus this factor is a Salem polynomial or a positive reciprocal quadratic, which has trace at least $3$. All other factors are cyclotomic.

The derivative of the argument of $w(e^{i\theta})$ is $$
 1-\frac{1-r^2}{|e^{i\theta}-r|^2}
 +\sum_i\frac{1-|\beta_i|^2}{|e^{i\theta}-\beta_i|^2}.$$ It is positive when $\operatorname{Re}(e^{i\theta})\leq0$. In particular every negative-trace cyclotomic factor of either companion is simple, since it has a conjugate with negative real part. A root at $-1$ is simple as well.

If $n$ is odd, remove $z^2-1$ from $C_-$ and nothing from $C_+$. If $n$ is even, remove $z+1$ from $C_+$ and $z-1$ from $C_-$. These factors follow from the reciprocal or antireciprocal identities; a reciprocal polynomial of even degree cannot have a simple root at $-1$. The resulting reciprocal polynomials have no factor $z+1$. Each has trace at least $-3$: in the absence of a trace-$-1$ Salem factor, at most three distinct negative-trace cyclotomic factors can occur in degree at most $16$. Their least possible degrees start with $2,4,6$, with only one negative-trace type in degree two or four. A trace-$-1$ Salem factor uses at least eight degrees, leaving room for at most two negative-trace cyclotomic factors. For odd $n$, the removed factor has trace zero, so the original companion traces are each at least $-3$; their sum $2T$ is at most $-2$, so each is at most $1$. For even $n$, the removed traces are $-1,+1$, giving original lower bounds $-4,-2$ and thus upper bounds $0,2$. In both cases the *reduced* traces are in $[-3,1]$.

Write each degree-$2m$ reduced polynomial as $z^m Q(z+z^{-1})$ and $H(y)=Q(y-2)$, where $Q,H\in\mathbb Z[y]$ are monic. Consequently $m\leq8$; all roots of $H$ belong to $(0,18)$; at most one exceeds $4$; and the trace of $H$ is in $[2m-3,2m+1]$, as well as at least $m$ by the arithmetic--geometric mean. For the plus companion precisely one root exceeds $4$, all others are in $(0,4)$, and $H_+(4)<0$.

## Matching companions

Put $n=2m-e$, $e\in\{0,1\}$. The degree of $H_+$ is $m$ and that of $H_-$ is $m-e$. If $a,b$ are the second coefficients of $Q_+,Q_-$, respectively, the coefficient identities for $P=(C_++C_-)/(2z)$ give $$
 H_+\equiv y^eH_- \pmod{2},\qquad
 a+b\geq2,\qquad
 0<\left|\frac{a-b}{2}+1-e\right|<8.$$ The residue condition follows from the reciprocal transform: when $e=1$, $z^2-1\equiv z(z+z^{-1})\pmod2$; when $e=0$, the factors $z+1$ and $z-1$ agree modulo two. The change $y=x+2$ does not affect these congruences. The other two conditions use the trace and the constant-term bound above.

**Lemma 2**. *Let $y_1<\cdots<y_{m-1}<4$ be the interior roots of $H_+$. For a Pisot polynomial they are simple, and $$
 \operatorname{sign} H_-(y_j)=(-1)^{m-j}\quad(1\leq j\leq m-1),
 \qquad H_+(0)H_-(0)>0\quad\text{if }e=0.$$ Conversely, for a pair of the prescribed root shapes and with simple $H_+$, conditions the parity and trace conditions--the algebraic sign conditions yield a negative-trace Pisot polynomial.*

*Proof.* For a Pisot polynomial the winding degree of $w$ on the unit circle is $n-1$. The preimages of $-1$ are the $n-1$ circle zeros of $C_+$, counted with multiplicity. At each such point the local topological degree is at most its analytic multiplicity, with equality only for a positively oriented simple point. Equality of the sums therefore gives simplicity and positive orientation at every preimage.

For $z=e^{i\theta}$, $x=z+z^{-1}$, the quotient $C_+/C_-=(w+1)/(w-1)$ equals $$-\frac{i}{2\sin\theta}\frac{Q_+(x)}{Q_-(x)}
    \quad(e=1),\qquad
  -i\cot(\theta/2)\frac{Q_+(x)}{Q_-(x)}
    \quad(e=0).$$ At an interior plus zero, differentiation, using $x'=-2\sin\theta$, shows that positive orientation is equivalent to $Q_+'(x)/Q_-(x)>0$. At $z=-1$ when $e=0$, the same calculation gives $Q_+(-2)/Q_-(-2)>0$. These are exactly the algebraic sign conditions.

Conversely, construct $P$ by the stated half-sum. The congruence in the parity and trace conditions makes it monic integral; its trace is $-(a+b)/2$ and its constant has the specified modulus. The strict signs prevent $P$ from having a boundary root, since a boundary root would be shared by $P^*$ and therefore by $C_+,C_-$. They give $n-1$ positively oriented simple preimages of $-1$ and no others, hence winding degree $n-1$. If $k$ roots of $P$ are interior, the argument principle gives winding degree $1+k-(n-k)$. Thus $k=n-1$; its single exterior root is real positive because $P(1)=C_+(1)/2<0$. Irreducibility follows because a monic integral factor with all roots inside the disk and nonzero constant cannot have integral constant. ◻

## Finite enumeration

For a monic $H(y)=\sum_{k=0}^m c_k y^{m-k}$ with $c_0=1$, put $$A_j(y)=\sum_{k=0}^j \binom{m-k}{j-k}c_k y^{j-k}.$$ This is a positive multiple of a derivative of $H$; its constant term is $c_j$. The roots of every valid prefix $A_j$ are positive and at most one is above $4$. If $U$ is the trace of $H$, they are bounded above by $$B_j=\min\bigl(4+14j/m,\; Uj/m\bigr).$$ The trace gives the second bound. For the first, use monotonicity of derivative roots in the ordered roots of a real-rooted polynomial and compare to $(y-4)^{m-1}(y-18)$. The monotonicity follows on simple roots by implicit differentiation of $\sum_i (y-r_i)^{-1}=0$, and extends by continuity.

For fixed $c_1,\ldots,c_{j-1}$, the sign of the nonzero constant $c_j$, the endpoint inequality $A_j(B_j)\geq0$, and the alternating signs at the consecutive roots of $A_{j-1}$ give a bounded integer interval of possible constants. If the last derivative root is above $4$, one also needs $A_j(4)\leq0$: the second-largest zero of $A_j$ is at most $4$ and the largest is larger. We keep every candidate in the conservative interval and isolate all roots, rejecting a prefix only if it fails the required positive-root count or has two roots above $4$. At the leaf we keep the required shapes, pair by the parity and trace conditions, then test the algebraic sign conditions. When $m=8$, one additionally prunes a parity prefix only if it cannot extend to the parity of any compatible, already enumerated mate of degree seven.

The code's initial upper search guard $10^{10}$ is deliberately loose. In a valid degree-$j$ prefix the normalized roots sum to $jU/m$, so $$|c_j|\leq \binom mj (U/m)^j\leq 70\cdot3^8=459270$$ by the arithmetic--geometric mean. Consequently all scaled coefficients from earlier accepted prefixes are integers of modulus at most $70\cdot459270=32148900<2^{25}$, which are represented exactly before Horner evaluation. Each constant trial is additionally checked to be a safely represented integer.

The accompanying [Node.js verifier](verify.js) uses dyadic brackets and certified Horner signs (integer arithmetic when an interval evaluation cannot settle the sign). A Sturm sequence with signed integer pseudo-remainders handles degenerate roots and counts multiplicities via square-free quotients. Bounds on the critical-point values are outward enclosures using a Horner error bound and a Lipschitz bound over the bracket. Ambiguous signs at algebraic roots are resolved by a polynomial gcd and exact bisection. With binary64 unit roundoff (u=2\^-53), a degree-at-most-eight Horner evaluation has error at most (20u) times the absolute-coefficient sum at the bracket endpoint. The enclosure uses (2\^-42=2048u) for the inflation of that sum and the nonnegative derivative bound; rounding the resulting endpoints still preserves the enclosure. A run also records any unresolved cluster of distinct roots at its base grid; none occurred. The [full replay](replay.jsonl) gives the exact node and sign counts for each branch. The final matching counts are $$\begin{array}{lrrr}
 \text{branch}&\text{compatible pairs}&\text{algebraic signs}&\text{accepted}\\\hline
 3\leq n\leq14&113490&166250&0\\
 n=15,\ U_+=13&913&1178&0\\
 U_+=14&10485&16127&0\\
 U_+=15&1668&3326&0\\
 U_+=16&77444&164950&0\\
 U_+=17&120036&276910&0\\
\end{array}$$ This excludes degrees at most $15$. For degree $16$ the example from [§9.1](https://doi.org/10.4153/CJM-2011-051-2) is $$\begin{aligned}
 P(z)={}&z^{16}+z^{15}-z^{14}-4z^{13}-6z^{12}-7z^{11}-7z^{10}-7z^9\\
       &{}-6z^8-4z^7-2z^6-z^5+z^3+2z^2+2z+1.
\end{aligned}$$ The verifier independently confirms the seven interior signs and the endpoint sign for this example; its trace is $-1$. This completes Theorem 1.

## Related Work

McKee [p. 373](https://matwbn.icm.edu.pl/ksiazki/aa/aa93/aa9345.pdf#page=1) formulates the minimum-degree question. The interlacing construction of McKee and Smyth [§9.1](https://doi.org/10.4153/CJM-2011-051-2) supplies the degree-$16$ example without excluding all smaller degrees. We use their degree and trace classification for Salem numbers and totally positive integers [2004 trace classification](https://webhomes.maths.ed.ac.uk/~chris/preprints/McKee_Smyth_ANTS.pdf) to limit the possible reciprocal companions. The new part is the exhaustive lower bound for Pisot numbers. Roy and Yatsyna [2026, Theorem 1.1](https://arxiv.org/abs/2608.00778v1) study the minimal degree for *Salem* numbers of prescribed negative trace; McKee and Smyth [2026, Proposition 2.5](https://arxiv.org/pdf/2605.19013v1#page=5) give the standard exterior-root shape for reciprocal companions in Proposition 2.5 and study short Salem polynomials. Neither result gives the Pisot minimum.

## AI Usage and Review

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the reduction and implemented and ran the verifier. A separate OpenAI Dot (GPT-6.3 Astra, Max reasoning) review checked the reduction, the numerical enclosures and the exact fallback, and independently certified the known degree-$16$ example. The earlier construction and trace classification are due to the authors cited below. This computation is not a Lean formalization.
