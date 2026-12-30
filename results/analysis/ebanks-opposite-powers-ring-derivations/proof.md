# Additive functional equations with opposite powers (2014)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Let $K$ be a field of characteristic zero and $m,n$ positive integers. If additive maps $A,B:K\to K$ satisfy $A(x^m)+x^{m+n}B(x^{-n})=0$ for every nonzero $x$, then $A(x)=cx-nD(x)$ and $B(x)=-cx-mD(x)$ for a constant $c\in K$ and a derivation $D$ of $K$. A bivariate polynomial interpolation on a rational grid gives the proportionality of the two normalized additive maps without any regularity assumption. The result completes the remaining opposite-power cases in Ebanks's Problem 3.7 and Conjecture 3.8.

## Original problem

Bruce Ebanks, [*Characterizing ring derivations of all orders via functional equations: results and open problems*](https://doi.org/10.1007/s00010-014-0256-8), *Aequationes Mathematicae* 89 (2015), 685–718, published online on 11 March 2014, asks in [Problem 3.7, p. 701](https://link.springer.com/content/pdf/10.1007/s00010-014-0256-8.pdf#page=17):

> Let $j-1>-k>1$. Find the general solution of
> $$
>  A(x^{j+k})+x^jB(x^k)=0,\qquad x\in K\setminus\{0\},
> $$
> among additive maps $A,B:K\to K$.

In [Conjecture 3.8, p. 702](https://link.springer.com/content/pdf/10.1007/s00010-014-0256-8.pdf#page=18), he proposes that whenever $j,k,j+k$ are nonzero the solutions of (23) are precisely those in his equation (24),
$$
 A(x)=cx+kD(x),\qquad B(x)=-cx-(j+k)D(x),
$$
with $c\in K$ and $D$ a derivation. Here $K$ is a commutative field of characteristic zero. A derivation is an additive map obeying $D(xy)=xD(y)+yD(x)$.

The real-field case is known by [Kannappan–Kurepa (1970)](https://doi.org/10.1007/BF01817757) (Theorem 1); their opposite-sign argument uses roots of positive reals, as Ebanks notes on p. 695. [Halter–Koch (2000)](https://doi.org/10.1007/s000100050129) (Theorem 2) solves the arbitrary-field cases in which one unsigned exponent divides the other, including equal exponents. Ebanks's Propositions 3.3–3.5 settle the same-sign and specified unit-power cases. We prove the remaining opposite-power assertion for arbitrary fields.

## The opposite-power equation
**Theorem.**
Let $K$ be a field of characteristic zero, and let $m,n$ be positive integers. Additive maps $A,B:K\to K$ satisfy
$$
A(x^m)+x^{m+n}B(x^{-n})=0\qquad(x\in K^\times)\tag{1}
$$
if and only if there are $c\in K$ and a derivation $D:K\to K$ such that
$$
A(x)=cx-nD(x),\qquad B(x)=-cx-mD(x)
 \quad(x\in K).\tag{2}
$$


**Proof.**
Putting $x=1$ in (1) gives $A(1)+B(1)=0$. Subtract the solution $x\mapsto cx$, $x\mapsto-cx$ with $c=A(1)$. Write $A,B$ for the resulting normalized maps for the rest of the proof, so that $A(1)=B(1)=0$. Since $K$ has characteristic zero, its additive maps are $\mathbb Q$-linear.

### Proportionality of the normalized maps.
Put $J=m+n$ and fix $y\in K$. The set $S=\{t\in\mathbb Q:y+t\ne0\}$ is infinite. Substituting $x=(y+u)/(y+v)$ in (1) for $u,v\in S$, then multiplying by $(y+v)^J$, gives by rational linearity and the binomial theorem
$$
\begin{aligned}
 T(u,v)
 &= (y+v)^J\sum_{r=1}^{m}\binom mr
       (u-v)^r A((y+v)^{-r})\\
 &= -(y+u)^J\sum_{s=1}^{n}\binom ns
       (v-u)^s B((y+u)^{-s}).
\end{aligned}\tag{3}
$$
The constant terms vanish by normalization. Thus $T$ is a polynomial of degree at most $m$ in $u$ on every fixed row $v$, and of degree at most $n$ in $v$ on every fixed column $u$.

Choose distinct $u_0,\dots,u_m\in S$. For each $i$, let $p_i(v)\in K[v]$ be the polynomial of degree at most $n$ given by the second line of (3) with $u=u_i$. Let $\ell_i(u)$ be the Lagrange basis polynomials for the $u_i$. Then
$$
 P(u,v)=\sum_{i=0}^m\ell_i(u)p_i(v)
$$
has degrees at most $m,n$ in its respective variables. For every $v\in S$, $P(u,v)$ and the first line of (3), viewed as polynomials in $u$, agree at the $m+1$ points $u_i$ and hence identically. Thus $P=T$ on $S\times S$. Likewise, for fixed $u\in S$, $P(u,v)$ and the second line of (3) agree identically as polynomials in $v$, since they agree on the infinite set $S$.

For $t\in S$, (3) gives $P(t,t)=0$. The polynomial $t\mapsto P(t,t)$ vanishes identically since $S$ is infinite. Taking its formal derivative yields
$$
 (\partial_uP)(t,t)+(\partial_vP)(t,t)=0.
$$
Using the two polynomial expressions in (3) along the row and column through $(t,t)$, the only nonzero contribution to these partial derivatives at the diagonal is the term of degree one in the difference:
$$
\begin{aligned}
 (\partial_uP)(t,t)&=m(y+t)^J A((y+t)^{-1}),\\
 (\partial_vP)(t,t)&=-n(y+t)^J B((y+t)^{-1}).
\end{aligned}
$$
Cancelling $(y+t)^J\ne0$ gives $mA((y+t)^{-1})=nB((y+t)^{-1})$. For any $z\in K^\times$, choose $y=z^{-1}$ and $t=0$. At $z=0$ the identity holds by additivity. Consequently
$$
B=(m/n)A.\tag{4}
$$
Only polynomials were differentiated; neither additive map has been assumed differentiable.

### Unequal exponents.
Suppose $m\ne n$. Define $H(x)=A(x)/x$ for $x\ne0$. Combining (1) and (4) and dividing by $x^m$ gives
$$
 nH(x^m)+mH(x^{-n})=0.
$$
Applying this equality at $x^m$ and $x^{-n}$ respectively gives
$$
\begin{aligned}
 nH(x^{m^2})+mH(x^{-mn})&=0,\\
 nH(x^{-mn})+mH(x^{n^2})&=0.
\end{aligned}
$$
Eliminating $H(x^{-mn})$ gives $n^2H(x^{m^2})=m^2H(x^{n^2})$. With $p=\max(m^2,n^2)$ and $q=\min(m^2,n^2)$, this becomes
$$
qA(x^p)-px^{p-q}A(x^q)=0.\tag{5}
$$
It holds at $x=0$ as well because $p>q>0$ and $A(0)=0$. The exponent-squaring idea is already used by [Gselmann (2013)](https://arxiv.org/abs/1307.0634) (Lemma 7) for a single real additive map. The positive-power identity (5), with $A(1)=0$, then implies that $A$ is a derivation by [Ebanks (2015)](https://doi.org/10.1007/s00010-014-0256-8) (Corollary 2.8 and Remark 2.9).

For completeness, this last implication can be seen by putting $x=1+tw$, $t\in\mathbb Q$, in (5) and comparing polynomial coefficients of $t^2$. The binomial theorem and rational linearity yield
$$
 q\binom p2 A(w^2)
 =p\binom q2 A(w^2)+pq(p-q)wA(w).
$$
Since $pq(p-q)\ne0$ in $K$, we get $A(w^2)=2wA(w)$. Apply this at $w=u+v$ and subtract the identities at $u$ and $v$. Additivity and division by $2$ give $A(uv)=uA(v)+vA(u)$.

### Equal exponents.
When $m=n$, (1) reads
$$
 B(x^{-m})=x^{-2m}(-A(x^m)).
$$
This is the known case of [Halter–Koch (2000)](https://doi.org/10.1007/s000100050129) (Theorem 2, pp. 298–299 and proof pp. 304–305), with his $l=m$, power $-1$, zero constant and functions $f=-A$, $g=B$. That theorem applies to additive functions on fields containing $\mathbb Q$ without injectivity; it gives that $A,B$ are derivations.

### Normalization and converse.
In both cases $A$ is a derivation and (4) holds. Hence $D=-A/n$ is a derivation, and adding the opposing linear terms back gives (2). Conversely, the Leibniz rule and inversion give $D(x^h)=hx^{h-1}D(x)$ for every integer $h$ and $x\ne0$. Substituting (2) into (1) gives
$$
 cx^m-nm x^{m-1}D(x)-cx^m+mnx^{m-1}D(x)=0.
$$
$\square$

## Ebanks's conjecture

When $j+k>0>k$, set $m=j+k$ and $n=-k$ in the theorem. The formula (2) is exactly Ebanks's (24). If $j+k<0<k$, replace the argument by $x^{-1}$ to negate both powers, and apply the same result with $-j,-k$, reversing the sign of the resulting derivation. When $j+k$ and $k$ have the same sign, use Ebanks's Propositions 3.3(1) and 3.4 (and inversion when needed). These cases exhaust all $j,k,j+k\ne0$. Problem 3.7, which has $m,n>1$, and the linked Conjecture 3.8 therefore both follow. No new claim is made for the excluded zero powers, for fields of positive characteristic, or for higher-order derivations.

## Related work and scope

Besides the real and divisible cases noted above, Ebanks's later work on [polynomial links (2017)](https://doi.org/10.1007/s00010-016-0449-4) excludes negative exponents (p. 318), while the linked-pair and field-equation results [2017](https://doi.org/10.1007/s00010-017-0514-7) (Proposition 2.4 and Lemma 5.1) and [2019](https://doi.org/10.1007/s00025-019-1063-2) (Equation (3) and Theorem 9) treat links including the unit negative power. The synthesis of [Ebanks (2018)](https://doi.org/10.1007/s00025-018-0881-y) (Section 1, Equation (1)) and the multivariate methods of [Gselmann–Kiss–Vincze (2018)](https://arxiv.org/abs/1709.03038) address equations with nonnegative exponents. Ebanks's [later class (2025)](https://doi.org/10.1007/s00010-024-01105-w) likewise imposes nonnegative powers. The December 2026 report of [Takeyama (2026)](https://doi.org/10.5281/zenodo.25473677) ([Section 1](https://raw.githubusercontent.com/sntntHb/form-20163-ring-derivations-fe-lean4/v1.0.0/REPORT.md)) addresses distinct open problems of Gselmann and explicitly excludes Ebanks's Problem 3.7 and Conjecture 3.8.

The contribution here is the proportionality argument for two independent additive maps with opposite powers on an arbitrary characteristic-zero field. The positive-power characterization, exponent-squaring reduction and previously solved cases have been credited above.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers
An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope.
