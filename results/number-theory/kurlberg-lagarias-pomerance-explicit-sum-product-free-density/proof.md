::: slopquestion
Can one give a numerical example of a modulus with a simultaneously sum-free and product-free subset of density greater than two fifths?
:::

::: theorem
**Theorem 1**. *Let $x=10^{300000}$, $n=2\prod_{3\le p\le x}p^{20}$ over primes, and let $A$ be the odd residues for which $10\le\sum_{3\le p\le x}\min(v_p(a),20)\le19$. Then $A$ is sum-free and product-free, $|A|/n>0.40002$, and $n<10^{10^{300002}}$.*
:::

This is a finite integer given in factored notation, not a practical decimal expansion or full factor listing. No minimality is claimed. The source proved existence asymptotically [@klp]; Pomerance's later talk gives an illustrative scale $10^{10^{500000}}$ [@p14]. Parity gives sum-freeness. For products the truncated valuations add coordinatewise up to saturation at 20. If any saturation occurs their total is at least 20; otherwise the total is the sum of the two totals, also at least 20. Hence the product is not in $A$. Rosser--Schoenfeld's bound $\pi(x)<1.25506x/\log x$ gives $\log_{10}n<11x<10^{300002}$ [@rs (3.6)].

# Explicit density certificate

Conditioned on a uniform residue being odd, the Chinese remainder theorem gives independent truncated geometric variables $\min(G_p,20)$, with $\Pr(G_p\ge j)=p^{-j}$. Their sum is in $[10,19]$ iff the untruncated sum is. Separate the primes $3\le p\le1000$ from the others. Coupling $G_p$ to its indicator of positivity has mismatch probability $p^{-2}$; the total variation between Bernoulli$(q)$ and Poisson$(q)$ is $q(1-e^{-q})\le q^2$. Thus the remaining sum differs from Poisson$(\lambda)$, $\lambda=\sum_{1000<p\le x}1/p$, by total variation at most $2\sum_{p>1000}p^{-2}$. Summation by parts gives $$\sum_{p>1000}p^{-2}=-\frac{168}{10^6}+2\int_{1000}^\infty\frac{\pi(t)}{t^3}\,dt
< -\frac{168}{10^6}+\frac{2\cdot1.25506}{1000\cdot6.9}.$$ Call twice the right side $V<0.000391572$. For $\lambda$ use [@rs (3.17)--(3.18)], giving error at most $1/\log^2 x$ from $\log\log x+B-\sum_{p\le1000}1/p$, where $B=\gamma_E+\sum_p(\log(1-1/p)+1/p)$. The exact rational certificate below establishes $L<\lambda<U$ for $L=11.50898$, $U=11.508995$. It bounds the Mertens constant using the Euler--Maclaurin estimate for $\gamma_E$ with $N=10000$, $$0<\gamma_E-(H_N-\log N-1/(2N))<1/(12N^2),$$ positive logarithm series truncated at degree 30 for $p\le100000$, and the tail bound $\sum_{m>M}1/(2m(m-1))=1/(2M)$. The remaining series tail at small primes is bounded by $(2/31)(2^{-31}+2^{-30}/30)$. All logarithms are enclosed by scaling to $[1,2]$ and using 40 terms of $2\operatorname{arctanh}((t-1)/(t+1))$ with geometric remainder bound. If $D_j$ are the exact probabilities for the sum of small-prime geometric variables, each convolution uses $D'_j=(1-1/p)D_j+D'_{j-1}/p$, starting at $D_0=1$, $D'_{-1}=0$. Therefore $$P_0=e^{-U}\sum_{k=10}^{19}\sum_{j=0}^k D_j\frac{L^{k-j}}{(k-j)!}$$ is a lower bound before the coupling error. The exponential is bounded above by its Taylor polynomial through degree 100 plus the first omitted term divided by $1-U/102$. The certificate computes a rational lower bound on $P_0$, strictly above $0.80044$; after $V$ and the odd probability $1/2$, the resulting rigorous lower bound exceeds $0.40002$.

# Reproducible rational check

The following standard-library Python code certifies all numerical comparisons without floating-point assumptions; the final printed decimal is for display only. It sieves through $100000$ rather than the enormous cutoff.

    from fractions import Fraction as F
    from math import isqrt, factorial
    def log_unit(t):
        z=(t-1)/(t+1)
        s=sum(2*z**(2*j+1)/(2*j+1) for j in range(40))
        return s,s+2*z**81/(81*(1-z*z))
    L2,U2=log_unit(F(2))
    def log_interval(t):
        n=0
        while t>=2: t/=2; n+=1
        while t<1: t*=2; n-=1
        a,b=log_unit(t)
        return a+min(n*L2,n*U2),b+max(n*L2,n*U2)
    S=10**15
    N=10000
    H=sum(S//j for j in range(1,N+1))
    a,b=log_interval(F(N))
    Glo=F(H,S)-b-F(1,2*N)
    Ghi=F(H+N,S)-a-F(1,2*N)+F(1,12*N*N)
    M=100000
    sieve=bytearray(b'\x01')*(M+1)
    sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(M)+1):
        if sieve[p]:
            sieve[p*p:M+1:p]=b'\x00'*((M-p*p)//p+1)
    P=[p for p in range(2,M+1) if sieve[p]]
    J=sum(S//(a*p**a) for p in P for a in range(2,31))
    Clo=F(J,S)
    Chi=F(J+29*len(P),S)+F(2,31)*(F(1,2**31)+F(1,30*2**30))+F(1,2*M)
    Blo,Bhi=Glo-Chi,Ghi-Clo
    L10,U10=log_interval(F(10))
    Lx=300000*F((L10*S)//1,S)
    Ux=300000*F((U10*S)//1+1,S)
    Llog,_=log_interval(Lx)
    _,Ulog=log_interval(Ux)
    small=sum(F(1,p) for p in P if p<=1000)
    err=1/Lx**2
    lo,hi=Llog+Blo-small-err,Ulog+Bhi-small+err
    L,U=F(1150898,100000),F(11508995,1000000)
    assert L<lo<hi<U
    Q=[p for p in P if 3<=p<=1000]
    assert len(Q)==167
    D=[F(1)]+[F(0)]*19
    for p in Q:
        E=[F(0)]*20
        for j in range(20):
            E[j]=F(p-1,p)*D[j]+(E[j-1]/p if j else 0)
        D=E
    T=F(1); E=T
    for j in range(1,101):
        T*=U/j; E+=T
    E+=(T*U/101)/(1-U/102)
    P0=sum(D[j]*L**(k-j)/factorial(k-j) for k in range(10,20) for j in range(k+1))/E
    V=2*(2*F(125506,100000)/(1000*F(69,10))-F(168,1000000))
    assert P0>F(80044,100000)
    assert (P0-V)/2>F(40002,100000)
    print(float((P0-V)/2))

This returns a lower bound approximately $0.4000265608610811$. The explicit certificate is the contribution, rather than a new asymptotic density theorem.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the explicit cutoff, tail coupling and rational interval certificate. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the original numerical question, the cited explicit prime estimates, the exact recurrence and all rational assertions by running the certificate.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
