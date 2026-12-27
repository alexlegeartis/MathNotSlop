::: slopquestion
After stating the analyticity hypothesis, Yanev and Chakraborty ask: "It is an open question if this assumption can be weakened."
:::

Let $n\ge2,\ 1\le m<n$ be fixed, $X_1,\ldots,X_n$ iid with nonnegative density $f$, and $M_j=\max_{i\le j}X_i$. The source studies the identity $$M_m+\sum_{j=m+1}^n X_j/j\ \stackrel d=\ M_n.                 \label{eq:id}$$ Define $c=(n+1)/2$, $C=2n(1-c/n)^{-(n-1)}$, and $K=\max\{2,\lceil\log C/\log c\rceil-1\}$, so $c^{K+1}\ge C$.

# Theorem {#theorem .unnumbered}

Suppose $f$ has a $C^K$ representative in some right neighborhood of zero, with $f_0=f(0)>0$. Put $a=f'(0)/f_0$ and $g(x)=f_0e^{ax}$. Suppose $f-g$ has constant weak sign in a possibly smaller neighborhood of zero. No regularity beyond that neighborhood is required. Then the distributional identity implies $$f(x)=f_0e^{-f_0x}\quad\text{for a.e. }x\ge0.$$ Every originally admissible analytic density satisfies these hypotheses: its analytic difference from $g$ is either zero near zero or has a fixed sign there. The hypothesis class is strictly larger even locally, for example the normalized densities proportional to $e^{-x}(1+x^{K+1/2})$ or $e^{-x}(1+e^{-1/x^2})$, the flat factor being zero at $x=0$. These are examples of the assumptions, not of solutions. For $n=2$ one may take $K=6$; no optimality claim is made.

# 1. A convex-order certificate {#a-convex-order-certificate .unnumbered}

Write $Q=[0,1]^n$ and $$D=\{u\ge0:\max_{i\le m}u_i+\sum_{j=m+1}^n u_j/j\le1\}.$$ Both domains have volume one. Indeed, the $m$-variable domain is a cube, and adjoining variable $u_d=t$ for $d>m$ scales its preceding cross-section by $1-t/d$ in each of $d-1$ dimensions; $\int_0^d(1-t/d)^{d-1}dt=1$. In particular the last-coordinate density of uniform $D$ is $(1-t/n)^{n-1}{\bf1}_{[0,n]}(t)$. For both domains $B$, let $\Phi_B(w)=\int_B e^{w\sum_i u_i}\,du$. The classical exponential order-statistic spacing representation gives the distributional identity for exponential rate $-w$ when $w<0$, hence $\Phi_D(w)=\Phi_Q(w)$ there by evaluating the event at threshold $1$. These integrals are entire functions of $w$ because the domains are bounded. They coincide for all real $w$, and differentiating at zero gives $\int_D\sum_i u_i\,du=n/2$.

Let $\rho$ be the average of the coordinate densities of uniform $D$. Each marginal density is nonincreasing by coordinatewise downward closure; the last is strictly decreasing on $(0,1)$. Also $\rho>0$ on $(1,n)$. Thus $\kappa(t)=\rho(t)-{\bf1}_{[0,1]}(t)$ has zero mass and first moment and the sign pattern $+,-,+$, changing at some $b\in(0,1)$ and at $1$. Indeed, there must be a negative region inside $[0,1]$ because of the positive tail. If there were no positive region inside $[0,1]$, then $\int(t-1)\kappa(t)dt>0$, a contradiction. Monotonicity then supplies the first sign change. For strictly convex continuous $\varphi$, subtract its affine chord through $b$ and $1$; the residual has the same sign as $\kappa$ and is strictly positive on $(1,n)$. Therefore $$\int\varphi(t)\kappa(t)\,dt>0.$$ In particular $\int_D\sum_i u_i^kdu>\int_Q\sum_i u_i^kdu$ for every integer $k>1$.

# 2. Every available Taylor coefficient agrees {#every-available-taylor-coefficient-agrees .unnumbered}

Changing variables in the two probabilities in the distributional identity at threshold $z>0$ gives $$\int_D\prod_i f(zu_i)\,du=\int_Q\prod_i f(zu_i)\,du.             \tag{2}$$ The same is true with $g$ in place of $f$, by the identity for $\Phi_B(az)$; indeed $g$ need not yet be a probability density. The orders zero and one of $f$ and $g$ agree by definition. Assume induction through order $k-1$ for $2\le k\le K$. Write $f(t)-g(t)=\xi t^k+o(t^k)$. Uniformly for $u_i\in[0,n]$, telescoping the products and using the continuous common value $f_0$ gives $$\prod_i f(zu_i)-\prod_i g(zu_i)
   =\xi f_0^{n-1}z^k\sum_i u_i^k+o(z^k).$$ Subtract the two equalities (2), divide by $z^k$, and apply the strict convex-moment gap of Section 1: $\xi=0$. Hence $f(t)-g(t)=o(t^K)$. This provides a geometric proof of the source's jet rigidity that works with finitely many derivatives.

# 3. Excluding a nonanalytic one-sided remainder {#excluding-a-nonanalytic-one-sided-remainder .unnumbered}

Let $h(t)=|f(t)-g(t)|$ and $H(t)=\int_0^t h(v)dv=o(t^{K+1})$ at zero. For small $z$, all the factors in (2) lie between $l=(1-\varepsilon)f_0$ and $u=(1+\varepsilon)f_0$ with $(u/l)^{n-1}\le2$. The sign hypothesis and telescoping give $$l^{n-1}\sum_i h(zu_i)\le
 |\prod_i f(zu_i)-\prod_i g(zu_i)|
 \le u^{n-1}\sum_i h(zu_i).$$ The absolute product differences have equal integrals in (2), because the original product differences have the same weak sign throughout both domains. Retaining just the last coordinate on $D$ and all on $Q$ gives $$\int_0^n h(zt)(1-t/n)^{n-1}dt\le2n\int_0^1 h(zt)dt.$$ Restrict the left side to $t\le c$, where its weight is at least $(1-c/n)^{n-1}$; then $H(cz)\le CH(z)$. For sufficiently small fixed $t>0$ this iterates as $$H(t)\le C^jH(t/c^j)
 =o(1)t^{K+1}(C/c^{K+1})^j\longrightarrow0.$$ Consequently $f=g$ on a neighborhood of zero. Alternatively, if $f$ belongs locally to a quasianalytic class containing the analytic germs, Section 2 applied at every order gives equality of the germs directly, without the sign assumption.

# 4. Propagating the germ {#propagating-the-germ .unnumbered}

Put $F(x)=\int_0^x f$, $G(x)=\int_0^x g$; define $h_d=dF^{d-1}f$, $k_j(x)=jf(jx)$ and their baseline counterparts $h_d^0=dG^{d-1}g,\ k_j^0(x)=jg(jx)$. Differentiating the distribution identities gives the half-line convolutions $$h_n=h_m*k_{m+1}*\cdots*k_n,\qquad
 h_n^0=h_m^0*k_{m+1}^0*\cdots*k_n^0$$ a.e., the latter valid locally even if $g$ is not normalized. Suppose $f=g$ a.e. up to $A>0$. Put $B=A/(n-1)$. All convolution factors preceding $k_n$, and the left sides, agree on $[0,B]$ since every occurring $f$-argument is at most $(n-1)B$. Thus $$R*(k_n-k_n^0)=0\quad\text{a.e. on }[0,B],\qquad
 R=h_m^0*k_{m+1}^0*\cdots*k_{n-1}^0.$$ The latter kernel is smooth, with a zero of exact order $n-2$ at zero and positive derivative $L=R^{(n-2)}(0)$: $h_m^0(x)\sim m f_0^m x^{m-1}$, each subsequent factor has positive value at zero, and each convolution increases the vanishing order by one. This includes $n=2$ with $R(0)>0$. Writing $\Delta=k_n-k_n^0$, differentiate the zero convolution $n-1$ times in the distributional sense: $$L\Delta(z)+\int_0^z R^{(n-1)}(z-v)\Delta(v)dv=0 \quad\text{a.e.}$$ The only boundary term comes from the first nonzero trace $L$. The derivative kernel is bounded on $[0,B]$, so $|\Delta(z)|\le C_B\int_0^z|\Delta(v)|dv$; elementary Gronwall gives $\Delta=0$ there. Therefore $f=g$ a.e. up to $nB=nA/(n-1)>A$. Iterate to cover the half-line. Normalization of $f=g$ finally gives $a=-f_0$, completing the proof.

# Scope and earlier work {#scope-and-earlier-work .unnumbered}

The 2013 adjacent-maxima theorem [@chakrabortyyanev2013] already imposes analyticity in a neighborhood of zero. The 2004 and 2012 random-translation literature [@wesolowskiahsanullah2004; @castano2012] is related (the 2012 full text was not accessible in the priority check). The original 2016 jet induction and the exponential spacing representation are credited. The affirmative answer here is a strict weakening to finite differentiability with a one-sided residual, not unrestricted $C^K$ or $C^\infty$ uniqueness, nor a sharp differentiability order. It applies to all translator counts in the original theorem.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot. The geometric comparison, finite-jet, dilation and continuation arguments were developed and checked algebraically with an AI research agent. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original open question, the strict weakening of analyticity, the convex-order certificate, Taylor rigidity, remainder inequality, and Volterra propagation.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
