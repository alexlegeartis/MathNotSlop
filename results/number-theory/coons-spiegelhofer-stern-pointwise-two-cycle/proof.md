Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1868

# Pointwise two-cycles in the normalized Stern sequence (2017)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 26 December 2026; revised 2 January 2027.

## Abstract

We classify every pointwise parity limit of the Fibonacci-normalized Stern rows. At exactly the non-dyadic fractions with denominator three times a power of two, the two limits are positive and distinct, with ratio equal to the golden ratio. At every other point the full sequence tends to zero. The literal pointwise-convergence conjecture of Coons and Spiegelhofer (2017) is already refuted by their earlier maximum formula at $x=1/3$; the present result gives a full all-point classification, not a new historical disproof.

Let $s(0)=0,s(1)=1,s(2n)=s(n),s(2n+1)=s(n)+s(n+1)$, and let $F_0=0,F_1=1,F_{n+2}=F_{n+1}+F_n$. Coons and Spiegelhofer [2] conjectured that the functions
$$
 f_m(x)=\frac{s(2^m+\lfloor 2^m x\rfloor)}{F_{m+2}},\qquad 0\le x\le1,
$$
converge at every point, with nonzero limit exactly at $x=a/(3\cdot2^t)$ for integers $a\ge1,t\ge0$ ([Conjecture 1.53, p. 32 of the author preprint dated 27 January 2017](https://mcoons-math.github.io/CoonsSpiegelhoferBRchap27Jan2017.pdf#page=32)). All locators refer to the 2017 preprint of the 2018 chapter. Its Proposition 1.46 already refutes pointwise convergence, as shown below. We give the complete classification without a firstness claim.

**Theorem.** For every $x\in[0,1]$, both sequences $f_{2h}(x)$ and $f_{2h+1}(x)$ converge. They have positive distinct limits, with the larger equal to $\varphi=(1+\sqrt5)/2$ times the smaller, precisely when
$$
 x=\frac{a}{3\cdot2^t},\qquad a,t\in\mathbb N,\quad 3\nmid a.
$$
Here the condition $3\nmid a$ forces $a\ge1$, and we take the points in $[0,1]$. At every other point both limits are zero and the full sequence converges to zero. In particular,
$$
 f_{2h}(1/3)=1,\qquad
 f_{2h+1}(1/3)=\frac{F_{2h+2}}{F_{2h+3}}\longrightarrow\varphi^{-1}.
$$
The printed characterization also includes dyadic points such as $1$, where the full sequence has limit zero.

**Proof.**

Write $v(n)=(s(n),s(n+1))^{\mathsf T}$, and put
$$
 L=\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$
The two Stern recurrences say $v(2n)=Lv(n)$ and $v(2n+1)=Rv(n)$.

For $0\le x<1$, define $k_m=\lfloor2^m x\rfloor$, $r_m=2^m x-k_m$, and $d_m=\lfloor2r_m\rfloor\in\{0,1\}$. Then $0\le r_m<1$ and
$$
 k_{m+1}=2k_m+d_m,\quad r_{m+1}=2r_m-d_m.
$$
In particular the remainder convention chooses the terminating expansion at dyadic points. The indices $N_m=2^m+k_m$ satisfy $N_0=1$, $N_{m+1}=2N_m+d_m$. Normalize the Stern pair by writing $u_m=\varphi^{-m}v(N_m)$. Starting from $u_0=(1,1)^{\mathsf T}$, each step applies $L/\varphi$ if $d_m=0$ or $R/\varphi$ if $d_m=1$; both coordinates remain positive. By Binet's formula,
$$
 c_m:=F_{m+2}/\varphi^m\longrightarrow c=\varphi^2/\sqrt5>0.
$$
The desired value is the first coordinate of $u_m$ divided by $c_m$. It therefore suffices to classify the normalized pair along the two parities.

### Equal consecutive digits

 Put $E(a,b)=a^2+b^2$. The identity $\varphi^2=\varphi+1$ gives
$$
 \varphi\big(\varphi^2 E(a,b)-E(L(a,b))\big)=(a-\varphi b)^2.
$$
The corresponding identity for $R$ follows by swapping coordinates. Thus the energy of the normalized pair never increases. For two equal consecutive digits there is a uniform decrease, since
$$
 6E(a,b)-E(L^2(a,b))=(a-2b)^2+b^2\ge0
$$
and the same bound holds for $R^2$. Hence the energy after such a normalized double step is at most $q=6/\varphi^4<1$ times the initial energy (indeed $\varphi^4=3\varphi+2>6$).

If the digits are not eventually alternating, infinitely many positions have $d_j=d_{j+1}$. At least one parity of positions, say $j=t+2i$ with $t\in\{0,1\}$, has infinitely many such equalities. These are disjoint consecutive pairs. Let $D_h$ count the equal pairs among the first $h$ paired positions of this parity. From the energy inequalities,
$$
 E(u_{t+2h})\le E(u_t)q^{D_h}.
$$
Here $D_h\to\infty$, so this upper bound tends to zero. Since $E(u_m)$ is nonincreasing at all times, it tends to zero on the full sequence. The first coordinate of $u_m$ tends to zero, and so does $f_m(x)$.

### Alternating tails

 Suppose instead $d_{m+1}\ne d_m$ for all $m\ge t$. Orient the coordinates by putting $X_m=(u_m)_1,\ Y_m=(u_m)_2$ if $d_m=0$, and exchanging them if $d_m=1$. At every step of the alternating tail the recurrence in these oriented coordinates is the same:
$$
 X_{m+1}=(X_m+Y_m)/\varphi,\qquad Y_{m+1}=X_m/\varphi.
$$
Consequently $U=\varphi X_m+Y_m$ is independent of $m\ge t$, using $\varphi^{-1}=\varphi-1$. It is positive. Write
$$
 A=\frac{U}{2\varphi-1}>0,\qquad \lambda=\frac{1-\varphi}{\varphi}.
$$
Eliminating $Y_m=U-\varphi X_m$ gives
$$
 X_{m+1}-A=\lambda(X_m-A),\qquad |\lambda|<1.
$$
Thus $X_m\to A$ and $Y_m\to U-\varphi A=A/\varphi$. On one parity the first coordinate of the original normalized pair is $X_m$, and on the other it is $Y_m$; a finite prefix does not affect the convergence of either parity subsequence. Dividing by $c_m\to c>0$ gives the two asserted positive limits $A/c,(A/\varphi)/c$, in the order determined by the alternating phase. They differ because $\varphi>1$, so the full sequence does not converge.

To identify the points with an alternating tail, put $b_m=1/3$ for $d_m=0$ and $b_m=2/3$ for $d_m=1$. Once the digits alternate, $b_{m+1}=2b_m-d_m$, whence
$$
 r_{t+h}-b_{t+h}=2^h(r_t-b_t).
$$
The left side has absolute value at most one. Since $2^h$ is unbounded, $r_t=b_t$ must hold, giving $x=(3k_t+1)/(3\cdot2^t)$ or $x=(3k_t+2)/(3\cdot2^t)$. Conversely, for $x=a/(3\cdot2^t)$ with $3\nmid a$, the remainder $r_t$ is $1/3$ or $2/3$, and its recurrence forces the digits to alternate from then on. When $3\mid a$ the fraction is dyadic; a dyadic point has $r_t=0$ for some $t$, and all digits thereafter are zero. This also proves that the displayed rational set is exactly the non-dyadic part of the one printed in the conjecture.

### Endpoints and a concrete two-cycle

 At $x=1$, the numerator is $s(2^{m+1})=1$ and $f_m(1)\to0$ by the Fibonacci asymptotic. The point $x=0$ is included in the nonalternating case. At $x=1/3$ the remainders start at $1/3$ and alternate, so the pair starts at $(1,1)$ and uses the consecutive matrices $L,R,L,R,\ldots$. Induction using the Fibonacci recurrence shows $v(N_{2h})=(F_{2h+2},F_{2h+1})$; since the next step $L$ preserves the first coordinate, the two displayed exact formulas follow. Binet's formula (or the Fibonacci consecutive-ratio limit) gives the odd limit $\varphi^{-1}$. This completes the classification. □

## Related work and scope

The almost-everywhere convergence to zero is [2], Proposition 1.52, p. 31. Furthermore, the particular counterexample $x=1/3$ already follows from the earlier maximum formula [2], Proposition 1.46, preprint p. 29: its maximizing index is $\alpha_m=(2^{m+2}-(-1)^{m+2})/3$ with $s(\alpha_m)=F_{m+2}$. For even $m$, $N_m=\alpha_m$, and for odd $m$, $N_m=2\alpha_{m-1}$, giving the same exact parity formulas. The dyadic zero limits are also immediate from the recurrence. We do not count the literal disproof as a new historical solution. Our proof gives the classification at every individual point, not just almost everywhere.

The separate statistical distribution problem was answered by Bettin, Drappeau and Spiegelhofer [1]; the result here is not a new claim about those statistics or general regular sequences.

Related Lean work predating the original version includes the pair-tree analysis of fourth- and fifth-largest row values ([PR 61533](https://github.com/lefttosolve2/open-math-agents/pull/61533) and [PR 66239](https://github.com/lefttosolve2/open-math-agents/pull/66239), 29 November 2026), including repeated moves in the latter, and a distinct Stern moment-growth question ([PR 348358](https://github.com/lefttosolve2/open-math-agents/pull/348358), 24 December 2026). Earlier work also proves recurrence/frequency and summatory ratio results ([PR 17250](https://github.com/lefttosolve2/open-math-agents/pull/17250) and [PR 33427](https://github.com/lefttosolve2/open-math-agents/pull/33427), 28 November 2026). These proofs were inspected, not replayed or adopted; none of their endpoints is this all-point classification. No claim is made to be the first formalization of the Stern sequence or of its pair tree.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8e38d70a7d27db1306666378774af9ef559f6c2a/results/number-theory/coons-spiegelhofer-stern-pointwise-two-cycle/lean) uses actual natural-number Stern and Fibonacci recurrences, real natural-floor indexing on the entire closed unit interval, and actual sequences and real limits. It proves the normalized pair dynamics, monotonic energy and repeated-digit decay, alternating-tail recurrence and parity limits, exact rational and dyadic classification, endpoint behavior, full convergence iff outside the exceptional set, and exact one-third formulas. The literal original conjecture is represented and refuted, but its historical disproof follows from the prior maximum formula. No external mathematical theorem parameters remain (grade A); all 14 accepted modules were independently replayed, and the 110 audited declarations use only standard Lean axioms or none. 

## AI Usage

OpenAI Dot developed the all-point classification, simplified the matrix argument to explicit energy inequalities and a scalar recurrence, checked source attribution and formalized the stated results.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked the exact original conjecture, earlier maximum formula and related formal work, and independently replayed all 14 accepted modules. This is AI review.

## Revision history

The revised proof preserves the positive Stern-pair and alternating-tail dichotomy, replacing matrix-norm and spectral decompositions by elementary energy inequalities and a scalar linear recurrence. The use of actual floor remainders fixes the binary convention at dyadics. Attribution is corrected because the literal disproof already follows from Proposition 1.46; the distinct all-point classification is retained.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/number-theory/coons-spiegelhofer-stern-pointwise-two-cycle/note.pdf) remains available.

## References

[1] Sandro Bettin, Sary Drappeau, and Lukas Spiegelhofer. Statistical distribution of the Stern sequence. *Commentarii Mathematici Helvetici*, 94(2):241–271, 2019.
[doi:10.4171/CMH/460](https://doi.org/10.4171/CMH/460)  [arXiv:1704.05253v2](https://arxiv.org/abs/1704.05253v2)

[2] Michael Coons and Lukas Spiegelhofer. Number theoretic aspects of regular sequences. In *Sequences, Groups, and Number Theory*, Trends in Mathematics, pp. 37–87. Birkhäuser, 2018.
[doi:10.1007/978-3-319-69152-7_2](https://doi.org/10.1007/978-3-319-69152-7_2)
