::: slopquestion
Does Rayleigh quotient iteration always succeed when all of the zeros of the characteristic polynomial are real?
:::

::: theorem
**Theorem 1**. *For every $n\ge4$, a nonempty open set of real $n\times n$ matrices with simple real spectrum admits an attracting period-four orbit for ordinary Rayleigh quotient iteration on real projective space.*
:::

::: proof
*Proof.* Use coordinates $e_0,\dots,e_3$ (indices modulo four). Set $$s=(-999,-1001,999,1001)/1000,\qquad c=(1/4,14/5,1/4,14/5),$$ and $$A e_{i+1}=s_i e_{i+1}+c_i e_i,\qquad
 G=\begin{pmatrix}
 1&-1/125&101/500&-5/7\\
 -1/125&1&5/7&-5/28\\
 101/500&5/7&1&1/125\\
 -5/7&-5/28&1/125&1
 \end{pmatrix}.$$ The real symmetric matrix $G$ is positive definite by strict diagonal dominance. Choose nonsingular $S$ with $S^TS=G$. Ordinary Euclidean RQI for $SAS^{-1}$ is conjugate by $S$ to $$F([x])=[(A-r(x)I)^{-1}x],\qquad
 r(x)=\frac{x^TGAx}{x^TGx}.$$ The characteristic polynomial $\det(tI-A)=\prod_i(t-s_i)-49/100$ has alternating signs $+,-,+,-,+$ at $-2,-1,0,1,2$. Hence all four roots are distinct and real, and $s_i$ is never an eigenvalue.

The metric was chosen to satisfy $G_{i,i+1}=(s_{i+1}-s_i)/c_i$. Thus $r(e_i)=s_i$ and $F([e_i])=[e_{i+1}]$. Each of these four distinct lines is a noneigenvector.

We calculate the return derivative in projective affine charts with coordinate $i$ fixed to $1$ near $[e_i]$. Write $B_i=A-s_iI$, $j=i+1$, and $d_i=e_i^T(B_i^TG+GB_i)$. Differentiation of the quotient gives $Dr(e_i)=d_i$. As $B_i^{-1}e_i=e_j/c_i$, the derivative before chart normalization sends $h$ to $B_i^{-1}(h+e_jd_i h/c_i)$. Normalization then gives the $3\times3$ derivative $$D_i=\left[c_i B_i^{-1}(I+e_jd_i/c_i)\right]_{\widehat j,\widehat i},$$ where the indicated row and column are deleted, retaining increasing order. The characteristic polynomial of $D_3D_2D_1D_0$ is $t^3+a t^2+b t+d$, with exact rational coefficients given by the short verifier below. In particular, $$-0.745<a<-0.744,\qquad -0.017<d<-0.016,$$ and its values at $499/500$ and $999/1000$ have signs $-$ and $+$, respectively. All displayed decimals here are exact rational bounds. There is a root $r_0\in(0.998,0.999)$. The other two roots $u,v$ satisfy $$|u+v|=|-a-r_0|<0.255,\qquad |uv|=|-d/r_0|<0.018.$$ Every zero $z$ of $(t-u)(t-v)$ therefore satisfies $|z|^2\le0.255|z|+0.018$, implying $|z|<0.4$. Thus all return multipliers have modulus strictly less than one.

The cycle is an attracting fixed point of the fourth iterate, with a nonempty open basin. All four stages are smooth near the cycle since the corresponding shifts are nonspectral. The implicit function theorem applied to $F^4-\mathrm{id}$ preserves the attracting cycle under sufficiently small perturbations; the four cycle points remain distinct. Simultaneously, the characteristic polynomial keeps its sign changes in four disjoint real intervals. The real-spectrum counterexample family is therefore open.

In higher dimension, adjoin distinct real eigenvalues $\lambda\ge3$ in an orthogonal diagonal block. The cycle is unchanged, with each new transverse return multiplier $\prod_i c_i/\prod_i(\lambda-s_i)$ of modulus less than one. The same persistence argument applies. ◻
:::

# Exact certificate {#exact-certificate .unnumbered}

    import sympy as S
    Q=S.Rational
    s=list(map(Q,["-.999","-1.001",".999","1.001"]))
    c=[Q(1,4),Q(14,5),Q(1,4),Q(14,5)]
    A=S.diag(*[s[(i-1)%4] for i in range(4)])
    G=S.eye(4)
    for i in range(4):
        j=(i+1)%4
        A[i,j]=c[i]
        G[i,j]=G[j,i]=(s[j]-s[i])/c[i]
    G[0,2]=G[2,0]=Q(101,500)
    G[1,3]=G[3,1]=-Q(5,28)
    assert all(sum(abs(G[i,j]) for j in range(4)
                   if j!=i)<1 for i in range(4))
    q=A.charpoly()
    assert [S.sign(q.eval(t)) for t in [-2,-1,0,1,2]] == [1,-1,1,-1,1]
    P=S.eye(3)
    for i in range(4):
        j=(i+1)%4
        ei=S.eye(4)[:,i]
        ej=S.eye(4)[:,j]
        B=A-s[i]*S.eye(4)
        assert B*ej==c[i]*ei
        assert (ei.T*G*A*ei)[0]==s[i]
        di=ei.T*(B.T*G+G*B)
        D=c[i]*B.inv()*(S.eye(4)+ej*di/c[i])
        D=D.extract([k for k in range(4) if k!=j],
                    [k for k in range(4) if k!=i])
        P=D*P
    p=P.charpoly()
    assert p.all_coeffs()==[1,
        -Q(13366635060673287333637769321,
           17951812744140625000000000000),
        -Q(33384747157369967963102208751,
           140742211914062500000000000000),
        -Q(6261082129,375156250000)]
    assert p.eval(Q(499,500))<0<p.eval(Q(999,1000))
    _,a,b,d=p.all_coeffs()
    assert -Q(745,1000)<a<-Q(744,1000)
    assert -Q(17,1000)<d<-Q(16,1000)
    print('PASS')

# Related work and scope {#related-work-and-scope .unnumbered}

Batterson and Smillie's Theorem B establishes strong failure of real RQI with examples that have nonreal conjugate eigenvalues. Their 1990 paper expressly asks the remaining all-real question, and defines success in an almost-everywhere sense. Our open basin fails even their weaker notion of convergence to a generalized eigenspace. Hu and Cai [@hu1997rqi] revisit the real-spectrum problem and report eigenvector attraction and two-period orbit analysis; their abstract leaves higher periods open. The accessible primary pages do not include their entire later discussion, so we do not claim a complete literature exclusion. The earlier 1989 announcement [@batterson1989fails] and Batterson's 1993 survey [@batterson1993dynamics] are related; their full texts were not accessible in this check. We make no claim about the separate complex RQI or positive-measure chaos questions, or the minimum counterexample dimension.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent developed the prescribed-shift cyclic construction, investigated its Gram parameters numerically, and produced the rational proof and verifier. Numerical search selected the witness only. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently replayed the exact certificate and checked the projective derivative, simple real spectrum, attraction and persistence argument.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
