# Two Exceptional Values in the Bremner–Xuan Equation (2018)

**Alexey Kravatskiy** · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

**Abstract.** Bremner and Xuan (2018) found positive rational representations by the product of four numbers' sum and their reciprocal sum for every $n=4m^2<20000$ with $m\equiv2\pmod4$, except $n=10000$ and $15376$. We prove that neither missing value has such a representation. A Hilbert-symbol lemma of Bremner and Xuan forces a primitive positive representation to have four odd entries, and an elementary $2$-adic discriminant argument rules out that parity.

## 1. The statement

**Theorem.** Neither $n=10000$ nor $n=15376$ can be written as
$
    (w+x+y+z)\left(\frac1w+\frac1x+\frac1y+\frac1z\right),
    \qquad w,x,y,z\in\mathbb Q_{>0}.
$
Consequently, Appendix B, Table B.1 of [Bremner–Xuan (2018)](https://mathpost.asu.edu/~tnguyenx/paper1.pdf#page=17) is complete: within its range, exactly these two entries have no positive representation. The smaller value $n=16$ has the representation $(1,1,1,1)$.

Bremner, Guy and Nowakowski [1] raised the four-variable question in 1993. Bremner and Xuan [2] disproved their suggested general assertion. Their obstruction did not cover $n=4m^2$ for $m\equiv2\pmod4$; the two values here are the unresolved entries noted in their table and on [Xuan's problem list](https://mathpost.asu.edu/~tnguyenx/research.html). We do not address arbitrary $n$ in the class.

## 2. Parity of primitive positive representations

**Lemma 1.** If $n=16M^2$ for a positive integer $M$, every primitive positive integer representation at $n$ consists of four odd entries.

**Proof.** For $M=1$, equality in Cauchy–Schwarz forces all four entries to be equal, so the primitive tuple is $(1,1,1,1)$. For $M>1$, a tuple with three equal entries would scale to $(1,1,1,u)$ and give $3u^2+(10-n)u+3=0$. Its discriminant $(n-10)^2-36$ is strictly between $(n-11)^2$ and $(n-10)^2$ for $n\ge 29$, so no such rational $u$ exists here.

Now suppose the tuple has mixed parity. We may choose $y,z$ of opposite parity and arrange that $w\ne x$. For a $2+2$ parity split the remaining entries automatically have opposite parity; for a $1+3$ split use the entry of the minority parity and one of the majority that leaves an unequal pair. Such a pair exists because the three majority entries are not all equal.

Put $p=wx,\ q=yz,\ h=w+x,\ t=y+z,\ H=h+t$. Then $npq=H(hq+tp)$, so $D=nq-t^2>0$. Define
$
 X=-4npqt/H,\qquad Y=(x-w)t(X-4nq^2).
$
In particular $X<0$ and $Y\ne0$. This is the point in [2, Eq. (3.3)]. For direct verification, $ht(X-4nq^2)=XD$ by the identity for $npq$, and
$
 \begin{aligned}
 Y^2-X^2D^2
  &=-4pt^2(X-4nq^2)^2\\
  &=X(X-4nq^2)(X-4qt^2).
 \end{aligned}
$
The second equality follows by substituting $X=-4npqt/H$ and $npq=H(hq+tp)$. Hence $Y^2=X(X^2+AX+B)$ on the curve [2, Eq. (3.1)], with $A=D^2-4nq^2-4qt^2$ and $B=16nq^3t^2$.

Since $n=4(2M)^2$, [2, Lemma 2](https://mathpost.asu.edu/~tnguyenx/paper1.pdf#page=6) gives $(X,-D)_\ell=1$ at every odd prime $\ell$. The real symbol is $-1$ because $X<0$ and $-D<0$, hence Hilbert reciprocity forces $(X,-D)_2=-1$. But $y,z$ have opposite parity, so $-D=(y+z)^2-nyz\equiv1\pmod8$ and is a square in $\mathbb Q_2$. This contradiction excludes mixed parity. Primitivity excludes an all-even tuple. $\square$

## 3. The discriminant for four odd entries

Scale a primitive positive representation to $(1,a,b,c)$; Lemma 1 makes all of $a,b,c$ units of $\mathbb Z_2$. Write $S=1+a+b,\ T=ab+a+b,\ B=ab$. The defining equation gives
$
   Tc^2+\bigl(ST+(1-n)B\bigr)c+SB=0.
$
Let $\Delta$ be its discriminant. With $R=ST/B$,
$
   \frac{\Delta}{B^2}=(R+1-n)^2-4R=(R-1-n)^2-4n.
$
Let $\alpha=(a+1)/2$, $\beta=(b+1)/2$, and
$
    g=\frac{\alpha\beta(\alpha+\beta-1)}
            {(2\alpha-1)(2\beta-1)},\qquad d=g-2M^2 .
$
Here $g\in\mathbb Z_2$ and $R-1=(a+1)(b+1)(a+b)/(ab)=8g$. Therefore
$
  \frac{\Delta}{64B^2}=d^2-M^2.
$
A root $c$ in $\mathbb Q_2$ implies that $d^2-M^2$ is a square in $\mathbb Q_2$, possibly zero.

For odd $M$, if $g$ is even then $d^2-M^2$ is $3$ or $7\bmod8$, so it is not a square. If $g$ is odd, then $\alpha,\beta$ are both odd. With $u=\alpha-1,\ v=\beta-1$ we have
$
    G:=g-1=\frac{u^2-uv+v^2+uv(u+v)}
                       {(1+2u)(1+2v)} .
$
Since $u,v$ are even, a common power of $2$ can be factored out of the numerator, and the quadratic $U^2-UV+V^2$ has no nontrivial zero over $\mathbb F_2$. Consequently $v_2(G)=2\min(v_2(u),v_2(v))$ if $(u,v)\ne(0,0)$, and $G=0$ otherwise. In particular, the valuation is an even integer at least $2$, or $+\infty$. Also $d\equiv3\bmod4$.

*For $M=25$.* We have $d+25=G-1224$, where $1224=8\cdot153$, and $v_2(d-25)=1$ by the congruence of $d$. If $v_2(G)=2$, then $v_2(d^2-25^2)=3$, impossible for a square. Otherwise $v_2(G)\ge4$, and $(d-25)/2\equiv3\pmod8$. If $v_2(G)=4$, then $(d+25)/8\equiv2(G/16)-1\in\{1,5\}\pmod8$; if $v_2(G)\ge6$, it is $7\bmod8$. In either case the unit of $d^2-25^2$ is $3$, $7$, or $5\bmod8$, not a square.

*For $M=31$.* We have $d-31=G-1952$, where $1952=32\cdot61$, and $v_2(d+31)=1$. If $v_2(G)=2$ or $4$, the valuation of $d^2-31^2$ is odd. Otherwise $v_2(G)\ge6$, and $(d+31)/2\equiv7\pmod8$. If $v_2(G)=6$, then $(d-31)/32\equiv2(G/64)-5\in\{1,5\}\pmod8$; if $v_2(G)\ge8$, it is $3\bmod8$. Again the unit of $d^2-31^2$ is $7$, $3$, or $5\bmod8$.

In both cases the factors are nonzero by the fixed odd valuation of $1224$ or $1952$ and the even valuation of $G$ (or $G=0$). This rules out a square discriminant and finishes the proof. $\square$

## AI usage

OpenAI Dot assisted with derivation, independent residue checks, and drafting. The proof in the note does not require an exhaustive numerical search.

## References

1. Andrew Bremner, Richard K. Guy, and Richard J. Nowakowski, *Which integers are representable as the product of the sum of three integers with the sum of their reciprocals?*, Math. Comp. **61** (1993), 117–130. [DOI](https://doi.org/10.1090/S0025-5718-1993-1189516-5).
2. Andrew Bremner and Tho Nguyen Xuan, *The equation $(w+x+y+z)(1/w+1/x+1/y+1/z)=n$*, Int. J. Number Theory **14** (2018), 1229–1246. [DOI](https://doi.org/10.1142/S1793042118500768); [author copy](https://mathpost.asu.edu/~tnguyenx/paper1.pdf#page=17).

