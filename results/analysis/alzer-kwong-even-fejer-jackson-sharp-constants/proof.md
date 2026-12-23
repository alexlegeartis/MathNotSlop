# The problem and result

Alzer and Kwong (Alzer and Kwong 2019, sec. 4(iv), p. 120) ask for the smallest $\beta_c$ such that $$\beta_c+\sum_{k=1}^n\frac{\sin((ck+1)x)}{(ck+1)\sin x}\ge0
 \quad(n\ge1,\ 0<x<\pi).$$ The remaining case is even $c\ge6$. Denote the sum by $S_n(x)$. Symmetry under $x\mapsto\pi-x$ allows restriction to the first half-interval. Write $I=\operatorname{Si}(\pi)$ and $A=(\pi-I)/(4\pi^2)>0$, where the sine and cosine integrals have their usual conventions.



**Theorem 1**. *For every even $c\ge6$, an explicit integer $N(c)$ defined in Section 2 satisfies $$\beta_c=-\min_{1\le n\le N(c)}\min_{-1\le y\le1}
             \sum_{k=1}^n\frac{U_{ck}(y)}{ck+1},$$ where $U_j$ is the Chebyshev polynomial of the second kind. Thus every $\beta_c$ is an exactly computable algebraic number. Through even $c\to\infty$, $$\beta_c=\frac{I}{2\pi}-\frac{\log c}{c}
       +\frac{-\log A-\operatorname{Ci}(\pi)-1}{c}+o(c^{-1}).$$ Every maximizing pair $(n_c,x_c)$ with $0<x_c\le\pi/2$ satisfies $$n_c/c\longrightarrow\pi A,\qquad
 c(2\pi-cx_c)\longrightarrow A^{-1}.$$*



The finite cutoff is a theoretical exact determination, not a claim of an efficient algorithm or a simple elementary formula.

# Finite algebraic determination

Set $x_0=1/(10000c)$, $\sigma=x_0/2$, $M_0=2^{\lceil64/\sigma^2\rceil}$, $\delta_0=\sigma/(4M_0)$ and $d=\delta_0/2$. First $S_n(x)\ge0$ near either endpoint, uniformly in $n$. For $0<x\le x_0$, put $\theta=cx$. If $n\theta\le1$, all summands are positive. Otherwise, $c$ times the unnormalized sum is $\theta\sum_{k=1}^n q(k\theta+x)$ with $q(u)=\sin u/u$. Since $q(u)=\int_0^1\cos(tu)\,dt$, we have $|q'|\le1/2$. When $1<n\theta\le16$, the error relative to $\operatorname{Si}(n\theta)$ is at most $12\theta$: on each interval $[(k-1)\theta,k\theta]$ the argument displacement is at most $1.5\theta$. For $z\ge1$, $\operatorname{Si}(z)\ge17/18-2/\pi>5/18$, by integrating $q\ge1-u^2/6$ on $[0,1]$, using positivity to $\pi$, then Abel summation with bounded primitive of $\sin u$ on $[\pi,z]$. If $n\theta>16$, take $m=\lfloor16/\theta\rfloor$. The tail of $c$ times the unnormalized sum is bounded in absolute value by $$\frac{c}{(c(m+1)+1)\sin(\theta/2)}
 \le\frac{\pi}{(m+1)\theta}<\frac{\pi}{16}.$$ These bounds prove positivity. The other endpoint follows from even $c$.

In the interior $x_0\le x\le\pi-x_0$, $\sin x\ge\sigma$. Write $\delta$ for the signed distance of $cx$ to a multiple of $2\pi$. If $|\delta|\le\delta_0$ and $n\ge M_0$, take $m=\min(n,\lfloor\sigma/(4|\delta|)\rfloor)\ge M_0$ (for $\delta=0$ all summands are positive). The first $m$ sine values $\sin(x+k\delta)$ are at least $3\sigma/4$. The unnormalized prefix is at least $3\sigma\log(m+1)/(4(c+1))\ge24/((c+1)\sigma)>4\pi/(c\sigma)$. A remaining tail has absolute value at most $\pi/(c(m+1)|\delta|)<4\pi/(c\sigma)$. Hence all sufficiently long sums are nonnegative here as well.

On the remaining compact region $K$, set $\theta=cx\bmod 2\pi$, $b=|1-e^{i\theta}|\ge d$, $a_j=(cj+1)^{-1}$ and $D=2/(c\sigma d)$. Dirichlet summation gives $|S_\infty-S_n|\le D/n$. Two summations by parts give $$\sum_{k=j}^\infty a_k e^{ik\theta}
 =\frac{a_j e^{ij\theta}}{1-e^{i\theta}}+E_j,\qquad
 |E_j|\le\frac{2(a_j-a_{j+1})}{b^2}\le\frac{2}{cj^2b^2}.$$ Let $M=\lceil32/(\sigma d^2)\rceil$, $e_0=\min(\delta_0,\sigma/(4(M+1)))$, and $L=\lceil\max(4/e_0,16/d)\rceil$. For every $x\in K$ there is $j\in[M,M+L]$ with $$s_j=\operatorname{Im}\bigl(e^{i(x+j\theta)}
                \overline{1-e^{i\theta}}/b\bigr)\ge\sigma/2.$$ Indeed, if $\theta=\pi+\epsilon$ and $|\epsilon|\le\sigma/(4(M+1))$, the expression is $(-1)^j\sin(x+(j-1/2)\epsilon)$, and the even one of $M,M+1$ suffices. Otherwise $|1-e^{2i\theta}|\ge e_0$; over $L$ consecutive indices the mean of $s_j^2$ is at least $1/2-1/(Le_0)\ge1/4$ and the mean of $s_j$ at least $-2/(Ld)\ge-1/8$. Since $|s_j|\le1$, the mean positive part is at least $(1/4-1/8)/2=1/16$. This proves the claim.

For such $j$ the imaginary part of the leading tail (after multiplication by $e^{ix}$) is at least $\sigma/(8cj)$, while the error is at most $\sigma/(16cj)$. Thus uniformly on $K$, $$S_\infty(x)-S_{j-1}(x)\ge g:=\frac{\sigma}{16c(M+L)}>0.$$ Take $N(c)=\max(M_0,M+L,\lceil2D/g\rceil)$. For $n\ge N(c)$ the sum is either nonnegative outside $K$, or exceeds $S_{j-1}(x)$ at the same point. A negative value exists already for $n=1$, $x=3\pi/(2(c+1))$. Consequently the global minimum is attained with $1\le n\le N(c)$. Substitution $y=\cos x$ gives the displayed finite polynomial formula. Rational polynomial derivative roots and endpoints determine each inner minimum exactly.

# A uniform bound for the ordinary sine sums

Let $H_n(a)=\sum_{k=1}^n\sin(ka)/k$ for $0\le a\le\pi$. Classical Fejér–Jackson positivity gives $H_n\ge0$ (see the discussion in (Alzer and Kwong 2019)). We require the stricter upper bound $$H_n(a)\le (1-a/(2\pi))I-\eta a,\quad
 \eta=\tfrac12-I(0.105+1/(2\pi))>0.$$ In fact $F_n(a)=H_n(a)+a/2$ has derivative $\sin((n+1/2)a)/(2\sin(a/2))$. Since the denominator is increasing on $(0,\pi]$, every positive lobe after the first is dominated by the preceding negative lobe, including a possible partial final lobe. Therefore the maximum occurs at $a_n=\pi/(n+1/2)\le2\pi/3$. For $a\le a_n$ the integral representation yields $F_n(a)\le I r(a)$, where $r(a)=a/(2\sin(a/2))$; for $a\ge a_n$ use $F_n(a_n)\le I r(a_n)$. The function $r$ is increasing and convex: with $z=a/2$, convexity follows from $z(1+\cos^2z)-2\sin z\cos z\ge0$, whose derivative is $3\sin^2z-2z\sin z\cos z\ge0$. Hence on $[0,2\pi/3]$, $r(a)-1\le a(1/\sqrt3-3/(2\pi))<0.105a$. The asserted bound follows. The alternating Taylor series for $\operatorname{Si}(\pi)$ gives $I<1.86$, so $\eta>0$; also $I>\pi/2$ by the strictly decreasing alternating lobes after $\pi$.

# Asymptotic analysis

For $x\le\pi/2$, write $cx=2\pi j+\delta$, $-\pi\le\delta\le\pi$. Define $$\widetilde H_n(a)=\sum_{k=1}^n\frac{\sin(ka)}{k+1/c},
 \quad C_n(a)=\sum_{k=1}^n\frac{\cos(ka)}{k+1/c}.$$ Then $S_n(x)=[C_n(\delta)+\cot x\,\widetilde H_n(\delta)]/c$. Uniformly $\widetilde H_n-H_n=O(1/c)$. Also $C_n\ge-O(1)$, and for $0<a\le1$, $C_n(a)\ge\log\min(n,1/a)-O(1)$. To see the latter, truncate at $\min(n,\lfloor1/a\rfloor)$, use $\cos(ka)\ge1-k^2a^2/2$ for bounded prefix loss, and Dirichlet summation for bounded tail. For $a\ge1$ apply the same summation directly. All constants here are independent of $c,n,a$.

If $\delta\ge0$, outside the positive endpoint regime $\cot x/c\le10^4$, and positivity of $H_n$ yields $-S_n=O(1/c)$ as an upper bound. If $\delta=-a<0$, then $cx\ge2\pi-a$, and the preceding sine bound gives $$-S_n\le I/(2\pi)-\eta a/(2\pi)-C_n(a)/c+O(1/c).$$ The cases $a\ge1$ or $na\le1$ lose a fixed positive amount relative to $I/(2\pi)$; for the latter use $H_n\le na$ and $a<1$. Otherwise the cosine bound applies with $\log(1/a)$. Minimizing $\eta a/(2\pi)+\log(1/a)/c$ yields the upper bound $I/(2\pi)-\log c/c+O(1/c)$. For a matching lower bound set $a=1/c$, choose $n$ nearest $\pi/a$ and $x=(2\pi-a)/c$. The Riemann sum gives $\widetilde H_n(a)=I+O(1/c)$ and $C_n(a)\le\log c+O(1)$, while $\cot x/c=1/(2\pi)+O(1/c)$.

At any maximizing pair, comparison of these bounds forces $t=ac$ to stay in a compact subinterval of $(0,\infty)$, since $\eta t/(2\pi)-\log t\le O(1)$. Necessarily $j=1$, as $j\ge2$ halves the limiting upper bound. Also $z=na$ is bounded: if $z\to\infty$, the ordinary Fourier identity $H_\infty(a)=(\pi-a)/2$ and Dirichlet tail $O(1/(na))$ would give a limiting upper bound $1/4<I/(2\pi)$. We already have $z>1$. On these compact ranges, the trapezoid rule and smooth Riemann sums give $$\begin{aligned}
 H_n(a)&=\operatorname{Si}(z)+\tfrac a2(\operatorname{sinc}(z)-1)+O(a^2),\\
 \widetilde H_n(a)-H_n(a)&=O(a\log n/c),\\
 C_n(a)&=\log(1/a)+\operatorname{Ci}(z)+O(1/c),\\
 \cot x/c&=(2\pi-a)^{-1}+O(c^{-2}).
\end{aligned}$$ For the cosine identity, separate the harmonic sum and apply the Riemann approximation to $(\cos u-1)/u$; for the sine difference use $\sum_{k\le n}\min(ka,1)/k^2$. Consequently the objective equals $$\frac{\operatorname{Si}(z)}{2\pi}-\frac{\log c}{c}
 +\frac{\log t-\operatorname{Ci}(z)+
 t[\operatorname{Si}(z)/(4\pi^2)+(\operatorname{sinc}(z)-1)/(4\pi)]}{c}
 +O(\log c/c^2).$$ The sine integral has its unique global maximum at $\pi$, by alternating lobes of decreasing size; thus $z\to\pi$. Subtract $I/(2\pi)-\log c/c$ and multiply by $c$. The limsup is at most the maximum of $\log t-\operatorname{Ci}(\pi)-At$, namely $-\log A-\operatorname{Ci}(\pi)-1$. Taking $a=1/(Ac)$ and $n$ nearest $\pi/a$ attains this bound to $o(1)$ because $\operatorname{Si}'(\pi)=0$. Strict concavity in $t$ forces all maximizing $t\to1/A$, and $n/c=z/t\to\pi A$, proving the theorem.

# AI Usage

An OpenAI Dot mathematical research agent developed the explicit cutoff, uniform tail separation, first-peak bound, and asymptotic expansion. OpenAI Dot prepared the manuscript.

# AI Reviewers

An independent OpenAI Dot mathematical review checked the endpoint and resonance estimates, Abel tail argument, finite algebraic minimization, compactness of maximizers, and asymptotic coefficients. No human or proof-assistant review is claimed.





Alzer, Horst, and Man Kam Kwong. 2019. “New Inequalities of Fejér–Jackson-Type.” *Publicationes Mathematicae Debrecen* 94 (1–2): 109–21. <https://doi.org/10.5486/PMD.2019.8277>.




