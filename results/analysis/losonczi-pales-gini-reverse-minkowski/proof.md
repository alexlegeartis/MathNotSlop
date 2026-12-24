# Proof

# Statement

For $a\ne b$ define the Gini mean $S_{a,b}(x,y)=((x^a+y^a)/(x^b+y^b))^{1/(a-b)}$, using its continuous extension for coincident parameters. The reverse Minkowski inequality is superadditivity on pairs of positive variables. Losonczi--Páles [@lp Theorems 2 and 3] already proved that, up to swapping parameters, necessity is $a\ge0\ge b$ and $a+b\le1$, and sufficiency holds throughout this region except potentially $a>2,b<-a$. Their Conjectures 1 and 3 propose a region including a strip of width about $15.3$; Conjecture 2 proposes several boundary properties.

In the residual quadrant write $a=p>2$, $b=-q<-p$, $d=q-p$, $\delta=(q-p)/(p+q)\in(0,1)$. Define $$A(s)=s\tanh(s/2)-2,\qquad
 M_0=\max_{x>0}(x\tanh x-1)\operatorname{sech}^2x,\quad D_0=M_0^{-1}.$$

::: theorem
The sharp universal strip is $0\le q-p\le D_0$, where $13.5448341<D_0<13.5448850$. More generally there is a unique continuous threshold $Q(p)>p$ for $p>2$: the residual reverse Minkowski inequality holds exactly for $p\le q\le Q(p)$. It satisfies $Q(p)\to\infty$ as $p\downarrow2$ and $Q(p)-p\to D_0$ as $p\to\infty$. The exact threshold is given by the scalar equation below, not an empirical fit.
:::

This corrects the full admissible region when combined with the prior necessary and sufficient regions. The original numerical strip and hence Conjecture 3 with that strip are false.

# Curvature and the sharp constant

Positive homogeneity makes superadditivity equivalent to concavity. With $t=\tfrac12\log(x/y)$ write $S_{p,-q}(x,y)=\sqrt{xy}\exp(g(t))$, where $g(t)=[\log\cosh(pt)-\log\cosh(qt)]/(p+q)$. By twice differentiating $S(x,1)$ and using the perspective formula, concavity is equivalent to $g''+g'^2\le1$. Since $|g'|<1$, this amounts to $dK_\delta(s)\le1$ for all $s>0$, where, with $X=pt,Y=qt,s=X+Y$, $$k=\log\frac{X\cosh Y}{Y\cosh X},\qquad
 K_\delta(s)=\frac{\sinh k}{\delta(\cosh s+\cosh k)} .$$ Indeed put $U(v)=v\tanh v$, $W(v)=v^2\operatorname{sech}^2v$. Then $g''/(1-g'^2)=d(W(X)-W(Y))/[(Y^2-X^2)(1-(U(Y)-U(X))^2/s^2)]$. Factoring $v\pm U(v)=ve^{\pm v}/\cosh v$ gives the stated $K$.

We show $\sup_{\delta,s} K_\delta(s)=M_0$. Only $k>0$ matters. Concavity of $\tanh$ gives $$k=\int_X^Y (\tanh v-1/v)\,dv
 \le \delta A(s)-2(\operatorname{atanh}\delta-\delta).$$ For $s\le15/4$, if $A>0$ then $A^3\le4$ (monotonicity and an endpoint bound). Since $z-\operatorname{asinh}z\le z^3/6$ and $\operatorname{atanh}\delta-\delta\ge\delta^3/3$, we have $k\le\operatorname{asinh}(\delta A)$. Thus $K\le A/(\cosh s+1)\le M_0$.

For $15/4\le s\le5$ put $u=\delta^2$, $B=A-2u/3>0$ when $k>0$. The elementary bound $\sinh z/z\le e^{z^2/6}$ (Euler product for $\sinh$) yields $$K\le\frac{B\exp(u B^2/6)}{\cosh s+1}.$$ On the $125\times100$ rectangular mesh of width $1/100$ in $(s,u)$, upper-bound $A$ at the upper $s$ endpoint, $B$ at the lower $u$ endpoint, the exponential using the upper $u$ endpoint and that upper $B$, and the denominator at the lower $s$ endpoint. The companion rational checker proves all bounds $<73/1000$ (largest $<0.072213$), whereas $A(7/2)/(\cosh(7/2)+1)>73/1000$. All exponential evaluations use directed rounding of the first twenty terms of the Taylor series to multiples of $10^{-12}$, with remainder at most twice the first omitted term for arguments in $[0,5]$. This is a finite exact certificate, not a sampled test of the inequality.

For $s\ge5$, $\delta\le1/2$, use $k\le\delta(s-2)$ and monotonicity of $\sinh(z)/z$ to obtain $K\le2\sinh((s-2)/2)/(\cosh s+1)\le2e^{-1-s/2}<0.073$. For $\delta\ge1/2$ put $v=1-\delta\le1/2$. Then $k\le\delta s+\log(v/(2-v))$ and $K\le ve^{-vs}/[(1-v)(2-v)]$. Split $v$ into $[0,.3],[.3,.4],[.4,.5]$; maximizing $ve^{-5v}$ and minimizing the denominator gives bounds $0.06183,0.06973,0.07218$ (strictly below $0.073$ by the rational checker). Thus $K\le M_0$ throughout. At fixed $s$, $\delta\downarrow0$ gives $K\to A(s)/(\cosh s+1)$, whose maximum is $M_0$. Hence the bound is sharp, and for every fixed $d>D_0$ sufficiently large $p$ gives failure. The unique positive maximizer of $(x\tanh x-1)\operatorname{sech}^2 x$ solves $x=3\tanh x/(3\tanh^2 x-1)$ where the right side is strictly decreasing from infinity to $3/2$. The checker brackets it in $(1.717920,1.717921)$ and certifies the stated interval for $D_0$.

An explicit counterexample in the conjectured strip is $p=20,q=35,t=\log(16/15)$. Substitution using rational powers $(16/15)^{40},(16/15)^{70}$ in the codiagonal curvature gives $g''+g'^2-1>0.04693$ exactly, as verified in the checker.

# Exact connected residual region

Set $$J_\delta(s)=\frac{\delta K_\delta(s)}{1-\delta},\qquad
 P(\delta)=\frac{1}{2\max_{s>0}J_\delta(s)}.$$ We prove $P$ is strictly decreasing and continuous from infinity to two. Fix $k>0$ and parameterize $x=X,y=Y$ by $L(y)-L(x)=k$ with $L(z)=\log(\cosh z/z)$, $y>\max(x,x_c)$, $x_c\tanh x_c=1$. Write $u=\tanh x,v=\tanh y$, $U=xu,V=yv$, $r=x/y$. Implicit differentiation gives $y'=(u-1/x)/(v-1/y)$ and $r'=(V-U)/(y(V-1))>0$. As $x$ increases from zero to infinity, $r$ increases from zero to one, hence $\delta=(1-r)/(1+r)$ decreases strictly.

The function $z\mapsto e^z\tanh(e^z)-1$ is convex: writing $t=e^z$, its second derivative is $t[\tanh t(1-2t^2\operatorname{sech}^2t)+3t\operatorname{sech}^2t]>0$ since $\cosh t\ge1+t^2/2\ge\sqrt2t$. Its integral from $\log x$ to $\log y$ equals $k>0$; the trapezoidal upper bound implies $U+V>2$. Therefore $x+y>2$ and $r'/(1+r)=(V-U)/[(x+y)(V-1)]<1$.

Put $D=e^k\cosh^2x(1+uv)$, so $\cosh(x+y)=D/r$ and $$J=\frac{\sinh k}{2(D+r\cosh k)/(1+r)}.$$ We show $D'/D>1$. If $x\ge x_c$, then $y'\ge0$ and $D'/D\ge2u>1$. Otherwise $U+V>2$ gives $|y'|\le1/r$ and $k>0$ gives $1-v^2\le r^2(1-u^2)$. Hence $$D'/D\ge 2u+\frac{(1-u^2)(v-ru)}{1+uv}>2u.$$ For $u\ge1/2$ this suffices; for $u<1/2$, $x/u\le\log3<x_c<y$ yields $r\le u$ and $1-v\le r^2(1-u^2)$. The numerator of the displayed lower bound minus one after multiplication by $1+uv$ equals $u+u^2-(1+u^2-u)(1-v)-ru(1-u^2)$, at least $u+u^2-2u^2(1-u^2)>0$. Thus $D'/D>1>r'/(1+r)$, and differentiation of $(D+r\cosh k)/(1+r)$ proves it is strictly increasing in $x$. It follows that $J$ is strictly increasing with $\delta$ at fixed positive $k$.

For every $0<\delta<1$ the maximum of $J_\delta(s)$ is positive and attained: $k<0$ near zero, positive eventually, and $J\to0$ for large $s$. The large-$s$ bound is uniform on compact $\delta$ subintervals. Thus the maximum is continuous and strictly increasing (use the maximizing $k$ of any smaller $\delta$). As $\delta\downarrow0$, the sharp strip and pointwise limit give $\max K_\delta\to M_0$, hence $P\to\infty$. As $\delta\uparrow1$, at fixed $k>0$ the parameterization gives $x\to0,y\to\infty,r\to0,D\to e^k$, so $J\to(1-e^{-2k})/4$. Send $k\to\infty$ for a lower limit $1/4$ of the maximum. The prior $p=2$ sufficient region gives $J\le1/4$ for all $\delta$. Hence $P\to2$.

The criterion $dK_\delta\le1$ is $p\le P(\delta)$, proving the claimed unique threshold: solve $P(\delta_p)=p$, then $Q(p)=p(1+\delta_p)/(1-\delta_p)$. Continuity and both endpoint limits follow; specifically $Q(p)-p=1/\max K_{\delta_p}\to D_0$ as $p\to\infty$. The original graph $g_*(p)=-Q(p)$ is continuous, tends to minus infinity at both ends and attains its maximum.

#### Scope and prior.

Conjecture 1's numerical strip and the resulting original Conjecture 3 are refuted; the corrected complete parameter region is proved using the earlier necessary and sufficient regions. The continuity, connectedness and endpoint behavior in Conjecture 2 follow with corrected constant, but concavity and its suggested numerical maximum are not established.

#### AI Usage.

OpenAI Dot derived the sharp curvature estimate, finite rational certificate and monotone threshold proof.

#### AI Reviewers.

Independent mathematical and primary-source review checked the identities, inequalities and exact rational checker.
