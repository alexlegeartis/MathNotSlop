# Two difference-equation questions of Stević (2007): asymptotic increments and generic nontriviality

Note 1783 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 26 December 2026; revised 1 January 2027.

## Abstract

We prove a controlled five-term asymptotic expansion for every positive solution of Stević's critical recurrence (Open Problem 7.1, 2007). We also give a birational proof of generalized Putnam nontriviality (Conjecture 8.2): almost every positive initialization avoids unity forever under both index conventions. Szalkai (2008) stated a more general avoidance result, but its proof has a gap.

Stević [3, pp. 16–18] proposed a five-term asymptotic form with positive coefficients for a critical power recurrence and asked for nontrivial solutions of a generalized Putnam equation. We treat both questions.

## A five-term expansion (Open Problem 7.1)

Open Problem 7.1 in [3, p. 16] asks for actual asymptotics of some unbounded solutions of the recurrence
$$
x_{n+1}=1+\frac{x_n^{1+r}}{x_{n-1}^r},\qquad x_{-1},x_0>0,\quad 0<r<1.
$$
Write
$$
A=\frac1{1-r},\quad C_2=\frac{r(1+r)}2,\quad
C_3^*=\frac{r(1+r)(2+r)}6,\quad B=C_2 A^2,\quad D=-B^2/A.
$$
For a real constant $C$, put $E=A[B+C_2(2B-C)+C_3^*A]$ and $L=B/2-D-E$.

**Theorem.** Every positive initialization gives a solution, which is eventually increasing and tends to infinity. For some $C$ it satisfies
$$
x_n=An+B\log n+C+\frac{-D\log n+L}{n}
+O\!\left(\frac{\log^2n}{n^2}\right).
$$
Here $r$ is fixed. At $r=1/2$ this is
$$
x_n=2n+\frac32\log n+C+
\frac{\frac98\log n+\frac34 C-\frac{37}{8}}n
+O\!\left(\frac{\log^2 n}{n^2}\right).
$$
A sufficiently large fixed time shift produces a solution with all five coefficients strictly positive. This is the five-term form (7.3) proposed in the source.

The key is to view the increments as the solution of a stable, forced recurrence. Accurate increment estimates can then be summed with control of the tail.

**Proof.** The recurrence determines a positive solution by induction. Put $d_n=x_n-x_{n-1}$ and $u_n=x_n/x_{n-1}$. If no increment is ever nonnegative, the sequence decreases to a limit $L_0\ge1$, since every term after the initial pair exceeds one. Passing to the recurrence gives $L_0=1+L_0$, a contradiction. Once $d_n\ge0$, the identity
$$
d_{n+1}=1+x_n(u_n^r-1)
$$
gives $d_{n+1}\ge1$, and hence $x_n\ge n-O(1)$. On this tail $u_n\ge1$, and $u_{n+1}=u_n^r+1/x_n$. Concavity yields
$$
0\le u_{n+1}-1\le r(u_n-1)+1/x_n.
$$

We use two elementary stability estimates. Set $W_{p,q}(n)=(\log n)^p/n^q$ for the nonnegative integer exponents used below. These weights are eventually positive and $W_{p,q}(n+1)/W_{p,q}(n)\to1$. If $|e_{n+1}|\le a|e_n|+C_0 W_{p,q}(n)$ eventually, with $0\le a<1$, then $e_n=O(W_{p,q}(n))$. Indeed, choose $a'$ strictly between $a$ and 1; eventually $W_{p,q}(n+1)\ge a'W_{p,q}(n)$. Choose a constant $K$ covering the initial tail value and with $K(a'-a)\ge C_0$; induction gives $|e_n|\le K W_{p,q}(n)$. The second estimate is a tail bound: if $|f_{n+1}-f_n|\le C_0 W_{p,q+1}(n)$ and
$$
W_{p,q+1}(n)\le 4(W_{p,q}(n)-W_{p,q}(n+1))
$$
eventually, with $q>0$, then $f_n\to c$ and $f_n-c=O(W_{p,q}(n))$. Telescoping between $n$ and $m>n$ bounds $|f_m-f_n|$ by $4C_0(W_{p,q}(n)-W_{p,q}(m))$; the weight tends to zero, proving the Cauchy criterion and the claimed tail. We need this only for $(p,q)=(1,1),(2,2)$. The first follows from $n(\log(n+1)-\log n)\le1$, $\log n\ge2$ and $n+1\le2n$:
$$
\frac{\log n}{n}-\frac{\log(n+1)}{n+1}
\ge \frac{\log n-1}{n(n+1)}\ge\frac{\log n}{4n^2}.
$$
Multiplying by the sum of the two nonnegative weights $\log n/n+\log(n+1)/(n+1)$ proves the second.

The recurrence for $u_n-1$ and the first stability estimate give $u_n-1=O(1/n)$, so $u_n\to1$. Also concavity gives $d_{n+1}\le1+ru_n d_n$. On a sufficiently late tail $ru_n$ is bounded above by a fixed $a<1$, so the same estimate with the constant weight gives $d_n=O(1)$.

Use $u_n=(1-d_n/x_n)^{-1}$ in the exact increment identity. The cubic expansion
$$
(1-z)^{-r}=1+rz+C_2z^2+C_3^*z^3+O(z^4)
$$
holds near zero. For completeness, if $P_r(z)=1+rz+C_2z^2+C_3^*z^3$, the derivative of $1-(1-z)^rP_r(z)$ is
$$
(1-z)^{r-1}\frac{r(1+r)(2+r)(3+r)}6 z^3.
$$
The mean-value estimate on the interval between zero and $z$, followed by multiplication by the bounded $(1-z)^{-r}$, proves the claimed remainder. Since $d_n=O(1)$ and $x_n\ge n-O(1)$, we obtain
$$
d_{n+1}=1+rd_n+C_2 d_n^2/x_n+C_3^*d_n^3/x_n^2+O(n^{-3}). \tag{1}
$$

Subtract $A=1+rA$ in (1). The forcing is $O(1/n)$, so $d_n=A+O(1/n)$. This yields $x_n=An+O(\log n)$: the increment of $\log n$ is at least $1/(n+1)$, so comparison and telescoping give the bound directly. Then
$$
x_n^{-1}-(An)^{-1}=O(\log n/n^2),\qquad
d_n^2/x_n=A/n+O(\log n/n^2).
$$
The first formula follows by subtracting reciprocals, and the second by writing $d_n^2=A^2+(d_n-A)(d_n+A)$. As $(1-r)B=C_2A$, the comparison sequence $w_n^{(1)}=A+B/n$ has the same forcing in (1) up to $O(\log n/n^2)$: indeed $1/(n+1)-1/n=O(n^{-2})$. Stability gives
$$
d_n=w_n^{(1)}+O(\log n/n^2).
$$
The increments of $x_n-An-B\log n$ are now $O(\log n/n^2)$, since $\log(n+1)-\log n=1/n+O(n^{-2})$. Applying the tail estimate with $(p,q)=(1,1)$ yields a constant $C$ and
$$
x_n=An+B\log n+C+O(\log n/n). \tag{2}
$$

For the next comparison put $U_n=x_n-An$, $S_n=B\log n+C$, $v_n=(An)^{-1}$, and $p_n=x_n^{-1}$. The exact identity
$$
p_n-v_n+U_nv_n^2=U_n^2v_n^2p_n
$$
and (2) give $p_n=v_n-S_nv_n^2+O(\log^2n/n^3)$. Similarly
$d_n^2=A^2+2AB/n+O(\log n/n^2)$. Multiplying these expressions (or separating the two constant terms and the product of the errors) gives
$$
\begin{aligned}
d_n^2/x_n&=A/n+(-B\log n+2B-C)/n^2+O(\log^2 n/n^3),\\
d_n^3/x_n^2&=A/n^2+O(\log n/n^3).
\end{aligned}
$$
For the second identity subtract $A^3v_n^2$, use $d_n^3-A^3=O(1/n)$, and factor $p_n^2-v_n^2=(p_n-v_n)(p_n+v_n)$.

Take $w_n=A+B/n+(D\log n+E)/n^2$. The elementary reciprocal shift and log increment bounds give
$$
w_{n+1}-w_n=-B/n^2+O(\log n/n^3).
$$
In fact $1/(n+1)-1/n+1/n^2=1/(n^2(n+1))$, the difference of the squared reciprocals is $O(n^{-3})$, and $\log(n+1)-\log n=O(n^{-1})$. The identities
$$
(1-r)D=-C_2B,\qquad
(1-r)E=B+C_2(2B-C)+C_3^* A
$$
match the forcing in (1). Thus stability gives $d_n=w_n+O(\log^2 n/n^3)$.

Finally let $g_n=An+B\log n+C+(-D\log n+L)/n$. The derivative of $\log(1+t)-t+t^2/2$ is $t^2/(1+t)$; the mean-value theorem bounds the absolute remainder by $t^3$ for $t\ge0$. With $t=1/n$ and the reciprocal shift identity this gives
$$
g_{n+1}-g_n=A+B/n+
\frac{D\log n+E-B}{n^2}+O(\log n/n^3)
=w_{n+1}+O(\log n/n^3),
$$
where the constant in the numerator is $-B/2-D-L=E-B$. Consequently the increments of $x_n-g_n$ are $O(\log^2 n/n^3)$. This difference tends to zero by (2). The second tail estimate, with $(p,q)=(2,2)$, proves the theorem.

The specialization at $r=1/2$ follows by substitution. For a fixed integer shift $m\ge0$, $\log(n+m)=\log n+m/n+O(n^{-2})$ and $1/(n+m)=1/n+O(n^{-2})$ (iterate the single-step identities a fixed number of times). Hence the constant coefficient increases by $Am$ and the constant numerator coefficient by $Bm$; equivalently $L(r,C+Am)=L(r,C)+Bm$. Since $A,B,-D>0$, take $m$ sufficiently large that $C+Am,L+Bm>0$. The shifted sequence still solves the same recurrence.
$\square$

Stević's article [5, Theorems 2.4 and 2.7, pp. 5, 7] establishes divergence for initially increasing solutions and the ratio limit for divergent positive solutions at $0<r<1$. This article was accepted in November 2007, after the April acceptance of [3]. The reference [34] in Section 7 of [3] is to the different equal-exponent recurrence [4], not [5]. The source's $r=1/2$ leading coefficient calculations and its Remark 7.2 explicitly distinguish formal asymptotics from an actual solution with the stated expansion. Here the remainder is controlled for every positive initialization and fixed $r$; neither all-orders nor uniform-in-$r$ estimates are asserted.

## Generic nontriviality (Conjecture 8.2)

For $k\ge0$, $j<l$, $s<t$ in $\{0,\ldots,k+1\}$, $s+t<j+l$, and $A_0\ge0$, consider
$$
x_{n+1}=\frac{A_0+\sum_{i\in H\setminus\{j,l\}}x_{n-i}+x_{n-j}x_{n-l}}
{A_0+\sum_{i\in H\setminus\{s,t\}}x_{n-i}+x_{n-s}x_{n-t}}. \tag{3}
$$
Allow either the literally printed $H=\{0,\ldots,k\}$ in [3, Eq. (8.4), p. 18] or the full range $H=\{0,\ldots,k+1\}$. The initial values $x_{-k-1},\ldots,x_0$ are positive. When $k=0$ the strict condition on the sums admits no distinct pair choices; the assertion is then vacuous.

> Does (8.4) admit a solution that is not eventually equal to one?
>
> [Stević, Conjecture 8.2, p. 18 (2007), paraphrased](https://downloads.hindawi.com/journals/ddns/2007/056813.pdf#page=18)

The conclusion claimed in the more general forbidden-sequence theorem of Szalkai [6, Theorems 2.9 and 3.2] includes this avoidance problem. Its proof, however, invokes Lemma 3.3, which claims finiteness of the zeros of a multivariate polynomial outside finite coordinate exception sets. The polynomial $x+y$ has infinitely many zeros outside any such sets. We give an independent birational proof for the present family.

**Theorem.** There is a dense $G_\delta$ set of full Lebesgue measure in $\mathbb R^{k+2}$ such that every positive initialization in it gives a positive solution of (3) with no term equal to one. In particular such initializations exist; their intersection with the positive orthant is relatively dense and of full measure there.

Solving the state transition for the oldest effective lag makes algebraic independence invariant, so generic initial values can never reach the rational constant one.

**Proof.** Denote the numerator and denominator by $N$ and $Q$; both are positive for positive lag variables. Write $h$ for the oldest effective lag: $h=k+1$ unless the smaller base is used and neither pair uses $k+1$, in which case $h=k$. On the effective state let $z=u_h$, let $v_i=u_i$ for $0\le i<h$, and put $T=A_0+\sum_{i<h}v_i$. Write $b=1$ if the oldest effective variable is in the base sum, and $b=0$ otherwise. Every younger variable is in the base. For any unordered distinct pair $P$, the corresponding polynomial is $a_P z+c_P$, with exact coefficients
$$
(a_P,c_P)=
\begin{cases}
(v_i,T-v_i),& P=\{h,i\},\\
(b,T-v_i-v_j+v_iv_j),&P=\{i,j\},\ i,j<h.
\end{cases}
$$
The two pairs are distinct by the hypothesis on their sums. Let
$\Delta=a_Pc_{P'}-c_Pa_{P'}$.
To see that this is a nonzero polynomial in the younger variables, it suffices to find one evaluation at which it is nonzero.

If neither pair uses the oldest, then $b=1$. Assign 2 to the two younger variables of the first pair and 1 to all others. The first constant term is $T$, the second is $T-1$ (at least one of its variables is outside the first pair), and both leading coefficients equal 1. Thus $\Delta=-1$.

Otherwise arrange, exchanging the two pairs if necessary, that the first uses the oldest. Give value 2 to its younger partner and 1 to all others. Here $T\ge2$. The first polynomial is $2z+T-2$. If the other also uses the oldest, its partner is different and its polynomial is $z+T-1$, so the determinant is $T$. If it does not, it is $bz+T-1$, since its two younger indices are distinct and at least one has value 1. The determinant is $2(T-1)-b(T-2)>0$ for $b=0,1$. This proves nonvanishing in every case.

Put $a=a_P,c=a_{P'},d=c_{P'},e=c_P$. If the current state is algebraically independent over a field containing $A_0$, then the nonzero determinant polynomial cannot vanish on its younger coordinates. The fraction $y=(az+e)/(cz+d)$ is defined, and
$$
a-yc=\Delta/(cz+d)\ne0,\qquad
z=(yd-e)/(a-yc). \tag{4}
$$
Write $K$ for the countable real subfield generated by $A_0$ (it is countable because elements are obtained by finite sums, differences, products and inverses starting from $0,1,A_0$). Suppose the younger variables and the oldest $z$ are algebraically independent over $K$. Then $z$ is transcendental over the field generated by the younger variables and $K$. The four coefficients in (4) belong to that field. If $y$ were algebraic over it, (4) would make $z$ algebraic as well, a contradiction. Therefore replacing the oldest by $y$ preserves algebraic independence. Reordering the coordinates into $(y,u_0,\ldots,u_{h-1})$ also preserves independence. Induction shows that no effective coordinate ever equals 1. If $H$ is the smaller base and the unused oldest coordinate is appended, the effective initial coordinates are still algebraically independent (a subfamily), and their transition is unaffected by the unused coordinate. The extra coordinate initially is not one and subsequently is a previous effective coordinate. Hence every term remains positive and different from one for both conventions.

To finish, the algebraically independent vectors over $K$ have full measure and form a dense $G_\delta$. The zero-set fact is classical; Mityagin [1, Proposition 0] gives its general real-analytic form. For the polynomial case the following direct proof suffices. If $P$ is a nonzero real polynomial on $\mathbb R^d$, choose $u$ with $P(u)\ne0$, possible over the infinite field $\mathbb R$. For each $x$, the polynomial in one variable $t\mapsto P(u+tx)$ is nonzero by its value at zero, and so has only finitely many roots. Fubini gives that for almost every $t$, $P(u+tx)\ne0$ for almost every $x$. Choose such $t\ne0$. The invertible affine map $x\mapsto u+tx$ and its inverse preserve Lebesgue null sets, proving that the zero set of $P$ is null. It is also closed by continuity. The coefficient map from $K$ into $\mathbb R$ is injective, so each nonzero polynomial over $K$ is still nonzero over $\mathbb R$. There are countably many polynomials in finitely many variables over this countable field. Intersect their open conull nonzero sets; the intersection is a conull $G_\delta$, hence dense since every nonempty open set has positive Lebesgue measure. Its intersection with the open positive orthant is relatively dense, and in particular nonempty. This proves the theorem.
$\square$

As reported in [3, Section 8], the convergence result of Yang [7] for generalized Putnam equations is compatible with approaching unity without ever attaining it. Earlier nontrivial solutions of the narrower equation (8.1) are already given in [3, Theorem 8.1] and [2]. We assert no convergence or convergence-rate result for the smaller printed base.


## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0fe57628aa07d4d3e7e938b628228565c95b42cc/results/analysis/stevic-difference-equation-increment-expansion-and-putnam-birationality/lean) verifies both theorems without additional mathematical hypotheses, including the positive initializations, eventual monotonicity and divergence, the five-term expansion with actual remainder, the indexing shift and the all-positive coefficient construction. It also checks the nonvanishing determinants, preservation of algebraic independence, the actual rational recurrence for both base-sum conventions and the dense conull set of initial values. The proof of polynomial zero-set nullity uses line restriction and Fubini, not an external theorem input. All twenty-six modules were independently replayed and the thirteen reported conclusions use only standard Lean axioms.

The multivariate-polynomial extensionality modules are taken from Mathlib, with one import relocated. The general polynomial zero-set nullity theorem has also been formalized separately in [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/MeasureTheory/Constructions/PolynomialZeroSet.lean#L113) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/1c761abf339ca65af9ac3885da14b8ddf178363e/TauCeti/MeasureTheory/Measure/MvPolynomialZeroLocus.lean#L108); neither development is imported to establish the recurrence results here.

## AI Usage

OpenAI Dot developed the two arguments, searched the related literature and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source questions, proof, formal statements and dependencies, independently replaying the modules. This is not human peer review.

## Revision history

The same increment argument now uses a cubic expansion at the current iterate and explicit telescoping bounds; the nontriviality proof gives uniform determinant witnesses and a direct polynomial-null-set argument. The conclusions are unchanged, and the earlier forbidden-sequence result and its proof gap are identified. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/0516e3a8385ecdca4fb5ad12744fa6ed235f3b32/results/analysis/stevic-difference-equation-increment-expansion-and-putnam-birationality/note.pdf).

## References

**[1]** B. S. Mityagin. The zero set of a real analytic function. *Mathematical Notes*, 107(3–4):529–530, 2020. [doi:10.1134/S0001434620030189](https://doi.org/10.1134/S0001434620030189) · [arXiv:1512.07276v1](https://arxiv.org/abs/1512.07276v1)

**[2]** S. Stević. Nontrivial solutions of a higher-order rational difference equation. *Mathematical Notes*, 84(5–6):718–724, 2008. [doi:10.1134/S0001434608110138](https://doi.org/10.1134/S0001434608110138)

**[3]** Stevo Stević. Asymptotics of some classes of higher-order difference equations. *Discrete Dynamics in Nature and Society*, 2007:56813, 2007. [doi:10.1155/2007/56813](https://doi.org/10.1155/2007/56813)

**[4]** Stevo Stević. On the recursive sequence $x_{n+1}=A+x_n^p/x_{n-1}^p$. *Discrete Dynamics in Nature and Society*, 2007:34517, 2007. [doi:10.1155/2007/34517](https://doi.org/10.1155/2007/34517)

**[5]** Stevo Stević. On the recursive sequence $x_{n+1}=A+x_n^p/x_{n-1}^r$. *Discrete Dynamics in Nature and Society*, 2007:40963, 2007. [doi:10.1155/2007/40963](https://doi.org/10.1155/2007/40963)

**[6]** István Szalkai. [Avoiding forbidden sequences by finding suitable initial values](https://campus.mst.edu/ijde/contents/v3n2p7.pdf). *International Journal of Difference Equations*, 3(2):305–315, 2008.

**[7]** Xiaofan Yang. Global asymptotic stability in a class of generalized Putnam equations. *Journal of Mathematical Analysis and Applications*, 322(2):693–698, 2006. [doi:10.1016/j.jmaa.2005.09.049](https://doi.org/10.1016/j.jmaa.2005.09.049)
