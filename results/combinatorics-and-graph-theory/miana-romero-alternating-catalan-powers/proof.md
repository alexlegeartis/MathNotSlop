# The question

Let $C_n=\binom{2n}{n}/(n+1)$. Miana and Romero [@mianaromero2020
Section 5, pp. 13--14] conjecture that $(n+1)C_n/2$ divides the
alternating sum of the $2m$-th powers of
$B_{n,k}=\frac{k}{n}\binom{2n}{n-k}$, and that $(n+1)C_n$ divides the
alternating sum of the $(2m-1)$-st powers of
$A_{n,k}=\frac{2k-1}{2n+1}\binom{2n+1}{n+1-k}$, for all positive
integers $m,n$. The defined columns start at $1$, as in their equation
(59); a zero padding at index $0$ does not change the sum. For the $A$
row, the assertion is [@guowang2019 Theorem 1.3, equation (1.10)] at
$q=1$ with $r=0,\ s=2m-1$, after shifting the column index by one.

# Even powers

**Theorem.** For every $m,n\ge1$ and $P\in\mathbb Z[X]$,
$$\frac12\binom{2n}{n}\;\bigg|\;
 \sum_{k=1}^n(-1)^k P(k^2)B_{n,k}^{2m}.$$ *Proof.* Write
$[u]=(1-q^u)/(1-q)$ for every integer $u$, and $G(N,j)={N\brack j}_q$,
with the usual zero convention. In Laurent polynomials put
$$D(n,k)=\frac{[k]}{[n]}G(2n,n-k)
       =G(2n-1,n-k)-q^kG(2n-1,n-k-1).$$ The equality follows by dividing
the last two terms by $G(2n,n-k)$: their weighted difference has
numerator $(1-q^k)(1+q^n)$ over $1-q^{2n}$. In particular $D(n,k)$ is
integral Laurent and specializes to $B_{n,k}$, with $B_{n,-k}=-B_{n,k}$
and $B_{n,0}=0$.

We show $G(2n,n)$ divides $$F(q)=\sum_{j=0}^{2n}(-1)^j q^{\binom{j}{2}}
                P([n-j]^2)D(n,n-j)^{2m}.$$ From the factorial product
the exponent of $\Phi_d(q)$ in the Gaussian central coefficient is
$\lfloor 2n/d\rfloor-2\lfloor n/d\rfloor$, hence is $0$ or $1$. For a
factor of exponent $1$, write $n=ad+b$, $d/2\le b<d$, so $2n=d(2a+1)+c$
with $c=2b-d$. If $\zeta$ is primitive of order $d\ge2$, then for
$j=dt+r$, $0\le r<d$, the $q$-Lucas identity is
$$G(2n,dt+r)(\zeta)=\binom{2a+1}{t}G(c,r)(\zeta).$$ For clarity, this
follows from the finite $q$-binomial theorem and the factorization
$\prod_{i=0}^{2n-1}(1-x\zeta^i)=(1-x^d)^{2a+1}\prod_{i=0}^{c-1}(1-x\zeta^i)$:
shifting $j$ by $d$ changes $(-1)^j\zeta^{\binom j2}$ by the factor
$(-1)^d\zeta^{d(d-1)/2}=-1$.

Here $[n](\zeta)\ne0$; the terms with $r>c$ vanish. For any other $r$,
$t$ ranges from $0$ to $2a+1$; all factors except the alternating phase
and the ordinary upper-digit binomial are constant in $t$. Its
contribution is thus a constant times
$\sum_{t=0}^{2a+1}(-1)^t\binom{2a+1}{t}^{2m}=0$, by pairing $t$ with
$2a+1-t$. The distinct cyclotomic factors give divisibility in
$\mathbb Z[q,q^{-1}]$. At $q=1$, take $k=n-j$; the sum $F(1)$ is
$(-1)^n$ times twice the claimed sum, by the symmetry in $k$. The
specialized divisor is $\binom{2n}{n}$, as required. $\square$

#### Related work.

Calkin [@calkin1998] proved the unweighted alternating binomial-power
congruence and a monomial-weighted $q$-congruence for the odd part. Guo,
Jouhet and Zeng [@gjz2007] obtained full central divisibility for cyclic
Gaussian products with the signed quadratic phase above. Here the
root-of-unity pairing permits the power of the $q$-integer and the
additional column polynomial. We make no claim about the neighboring
conjectures on nonalternating moments.
