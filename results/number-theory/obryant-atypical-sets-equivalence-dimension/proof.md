::: slopquestion
Do there exist distinct $\theta,\tau>1$ with $A_\theta,A_\tau$ both infinite and finite symmetric difference? Find the Hausdorff dimension of the set of parameters $\theta>1$ for which $A_\theta$ is finite.
:::

The atypical index set $A_\theta$ consists of exceptions to $$\left\lfloor\frac{1}{\{\theta^{1/n}\}}\right\rfloor
 =\left\lfloor\frac{n}{\log\theta}-\frac12\right\rfloor$$ for integers $n>\log_2\theta$, where $\{\cdot\}$ denotes fractional part. One may equivalently use the source's auxiliary function with denominator $\theta^{1/n}-1$, since the two functions differ only at finitely many indices. In the empty-set construction below, $\log_2\theta<1$, so these conventions coincide for every positive integer.

Put $L=\log\theta$, $\alpha=2/L$, and $$f(t)=\frac{1}{e^t-1}-\frac1t+\frac12.$$ Lemmas 7 and 8 of [@obryant] give $$n\in A_\theta\quad\Longleftrightarrow\quad
 \tfrac12-f(L/n)\le\{n/L\}<\tfrac12 .$$ Equivalently, there is an odd integer $P$ such that $$0<P-n\alpha\le2 f(L/n).$$ Since $f(t)=t/12+O(t^3)$ as $t\to0$, and $0<f(t)<t/12$ for $0<t<1$, the exact threshold for the approximation coefficient is $$2n f(L/n)=\frac{1}{3\alpha}+O_\alpha(n^{-2}),
 \label{eq:threshold}$$ strictly smaller than $1/(3\alpha)$ for sufficiently large $n$.

# Eventually identical infinite sets

Take $$\alpha=[1;\overline{1,12}]=4\sqrt3-5,\qquad
 \alpha'=\alpha+2,\qquad
 \theta=e^{2/\alpha},\quad\tau=e^{2/\alpha'}.$$ These are distinct. Here $1<\alpha<2<3<\alpha'<4$, so both limiting thresholds in the threshold formula lie strictly between $1/12$ and $1/3$. The algebraic expression for $\alpha$ follows from the quadratic equation $12t^2-12t-1=0$ for $t=[\overline{1,12}]$, with $\alpha=1+1/t$.

Write $p_j/q_j$ for the convergents of $\alpha$. Every upper convergent has odd index $j$, and its approximation coefficient satisfies $$\frac1{14}
 < q_j(p_j-\alpha q_j)
 =\frac{1}{[a_{j+1};a_{j+2},\ldots]+[0;a_j,\ldots,a_1]}
 <\frac1{12},$$ because $a_{j+1}=12$ at every such index. The shift from $\alpha$ to $\alpha'$ changes each numerator to $p_j+2q_j$ and leaves denominators, numerator parity, signs, and approximation coefficients unchanged.

Suppose $n$ is a sufficiently large atypical index for either parameter. Write the associated odd numerator and denominator as $P=cp$, $n=cq$, with $\gcd(p,q)=1$. Then $c$ is odd, and $$0<q(p-\alpha q)=c^{-2}n(P-\alpha n)<1/3<1/2$$ for parameter $\theta$ (and identically with $\alpha'$ for $\tau$). By Legendre's criterion $p/q$ is an upper convergent. If $c\ge3$, however, the lower coefficient bound shows that $n(P-\alpha n)>9/14>1/3$, a contradiction. Thus $c=1$ and $n$ is the denominator of an upper convergent with odd numerator. Conversely every sufficiently large denominator of such an upper convergent is atypical for both parameters, since its approximation coefficient is less than $1/12$ and both exact thresholds tend to constants strictly larger than $1/12$.

There are infinitely many of these denominators: $p_0=1$, $p_1=2$, and the recurrence gives modulo two $$p_{2k+2}=p_{2k}=1,\qquad p_{2k+3}=1+p_{2k+1}.$$ Thus infinitely many odd-indexed numerators are odd, and their denominators tend to infinity. In particular both atypical sets are infinite and agree outside a finite initial segment.

# Hausdorff dimension

For an integer $M\ge2$ let $E_M$ be the set of irrational $\beta\in(0,1)$ whose partial quotients are all at most $M$. For every $\beta\in E_M$ and integer $p,q$ with $q>0$, $$q^2|\beta-p/q|>\frac1{M+2}.$$ For a reduced rational not a convergent this follows from Legendre's criterion; for a convergent it follows from the continued-fraction expression for the approximation coefficient, whose denominator is less than $M+2$. The inequality is preserved upon replacing a reduced fraction by an unreduced representation. It is also preserved upon adding an integer to $\beta$.

Fix $\varepsilon>0$. Choose an integer $N_M$ large enough that $$\frac1{3N_M}<\frac1{M+2},\qquad \frac2{N_M}<\log2,\qquad
 e^{2/N_M}<1+\varepsilon .$$ For every $\beta\in E_M$, set $\alpha=N_M+\beta$ and $\theta=e^{2/\alpha}$. Then $1<\theta<1+\varepsilon$. Any atypical index would yield an odd $P$ satisfying $$0<n(P-n\alpha)<\frac1{3\alpha}<\frac1{M+2},$$ contradicting the uniform bound. Here $L/n<\log2<1$ for every positive $n$, so the strict upper estimate for the exact threshold applies at every index. Thus $A_\theta$ is empty.

The map $\beta\mapsto e^{2/(N_M+\beta)}$ is bi-Lipschitz on $[0,1]$: its derivative is continuous and its absolute value is bounded above and separated from zero. The constructed set of parameters has dimension $\dim_H E_M$. By Hensley's classical theorem [@hensley], $\dim_HE_M\to1$ as $M\to\infty$. Hence $$\dim_H\{\theta\in(1,1+\varepsilon):A_\theta=\varnothing\}=1$$ for every $\varepsilon>0$. The finite-exception parameter set consequently has dimension one. This does not claim full dimension on arbitrary intervals bounded away from one.

Seff [@seff] addressed the source's other questions and reported partial results for the symmetric-difference and dimension questions in Sections 4.1 and 4.2. The two results proved above concern precisely those remaining questions.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the explicit periodic-continued-fraction parameter pair and the full-dimension construction, and checked the original questions, Seff's subsequent dissertation, and relevant literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original Questions 2 and 4, parity and continued-fraction approximation estimates and the Hausdorff dimension argument.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
