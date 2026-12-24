# Ger stability and Páles separation

Throughout, an additive map on a semigroup $S$ satisfies $a(xy)=a(x)+a(y)$. Neither an identity nor commutativity is assumed. Following Badora [@badora2021 §3], property (G) means that for every $F:S\to\mathbb R$ and $\rho:S\to[0,\infty)$ satisfying $$|F(xy)-F(x)-F(y)|\le\rho(x)$$ there is an additive $a$ with $|F(x)-a(x)|\le\rho(x)$. Property (P) means that whenever $f,\varphi,\psi:S\to\mathbb R$ satisfy $$\varphi(x)\le f(xy)-f(y)\le\psi(x)\quad(x,y\in S),$$ there is an additive $a$ with $\varphi\le a\le\psi$. The other direction is immediate by taking $f=a$. Badora's Theorem 3.1 proves $(P)\Rightarrow(G)$ and asks about the converse. His group-case Theorem 3.2 provides relevant earlier results.

::: theorem
**Theorem 1**. *Every semigroup with property (G) also has property (P).*
:::

::: proof
*Proof.* Put $\Delta_x(y)=f(xy)-f(y)$, $$g(x)=\inf_y\Delta_x(y),\qquad h(x)=\sup_y\Delta_x(y).$$ These are finite, $\varphi\le g\le h\le\psi$, and $g$ is superadditive while $h$ is subadditive, by $\Delta_{xy}(z)=\Delta_x(yz)+\Delta_y(z)$.

Suppose there is no additive map $a$ with $g\le a\le h$. The box $\prod_{x\in S}[g(x),h(x)]$ is compact in the product topology. The additivity equations define closed subsets, so some finite set of equations is inconsistent with the box. On the finitely many variables involved these equations have integer coefficients. Let $L$ be their real row span. By strict separation of the compact finite box from the common kernel of the equations, there is a vector in $L$ whose minimum over the box is positive. Since $L$ is a rational subspace, rational approximation in $L$ followed by scaling gives integer coefficients $(\ell_x)$ of finite support such that $$\sum_{\ell_x>0}\ell_x g(x)+
 \sum_{\ell_x<0}\ell_x h(x)>0.\label{eq:sep}$$ Every additive real map annihilates this coefficient vector.

First suppose both signs occur. Form a word $u$ of the positively weighted elements, repeated with multiplicity $\ell_x$, and a word $v$ from the negatively weighted elements, repeated with multiplicity $-\ell_x$. Choose any fixed orders. For every additive $a$, one has $a(u)=a(v)$; by super- and subadditivity, [\[eq:sep\]](#eq:sep){reference-type="eqref" reference="eq:sep"} gives $g(u)>h(v)$.

Let $m=(g+h)/2$. The elementary inequalities $$\sup_y(\Delta_u(y)-\Delta_v(y))
 \ge\max\{h(u)-h(v),g(u)-g(v)\}
 \ge m(u)-m(v)$$ follow by separately approaching the supremum for $u$ and the infimum for $v$. Choose $\epsilon>0$ with $4\epsilon<g(u)-h(v)$ and $y_0$ realizing the last inequality within $\epsilon$. There is a scalar $c$ such that $$F(x)=f(xy_0)-f(y_0)+c
 \quad\text{satisfies}\quad F(u)\ge m(u)-\epsilon,\quad F(v)\le m(v)+\epsilon.$$ For every $x,y$, $g(x)\le F(xy)-F(y)\le h(x)$, so $$|F(xy)-F(x)-F(y)|\le\rho(x)
 :=\max\{F(x)-g(x),h(x)-F(x)\}.$$ Property (G) supplies an additive $a$ with $|a(x)-F(x)|\le\rho(x)$. At $u$ its lower bound is $\min(g(u),2F(u)-h(u))\ge g(u)-2\epsilon$. At $v$ its upper bound is $\max(h(v),2F(v)-g(v))\le h(v)+2\epsilon$. Thus $a(u)>a(v)$, a contradiction.

If only positive coefficients occur, then the corresponding word $u$ satisfies $a(u)=0$ for every additive $a$ and $g(u)>0$. Shift $F$ as above to make $F(u)=m(u)$, which forces $a(u)\ge g(u)$ by (G), a contradiction. If only negative coefficients occur, the analogous word $v$ satisfies $a(v)=0$ and $h(v)<0$; center $F(v)$ at $m(v)$ to obtain $a(v)\le h(v)$. All cases contradict [\[eq:sep\]](#eq:sep){reference-type="eqref" reference="eq:sep"}. Hence the desired additive map exists. ◻
:::

# The vector Yost--Kranz converse

In Badora's [@badora2021 §4, p. 1049] definition, (Yv) is quantified over every normed space $Y$, not merely Banach spaces. It requires an additive $a:S\to Y$ within $\gamma$ of $f:S\to Y$ whenever $\gamma\ge0$ and $$\|f(xy)-f(x)-f(y)\|\le\gamma(x)+\gamma(y)-\gamma(xy).
 \label{eq:yost}$$ Property (Kv) requires an additive selection of every nonempty-valued subadditive multifunction $A:S\to2^Y$, where $A(xy)\subset A(x)+A(y)$. Theorem 4.2 proves $(Kv)\Rightarrow(Yv)$; the reverse is asked both without and with bounded, closed, convex values.

::: theorem
**Theorem 2**. *The unrestricted converse is false. If the values of $A$ are nonempty, bounded, closed and convex, then (Yv) implies (Kv) in this restricted sense.*
:::

::: proof
*Proof.* On the one-element semigroup $S=\{e\}$, $e^2=e$, condition [\[eq:yost\]](#eq:yost){reference-type="eqref" reference="eq:yost"} is just $\|f(e)\|\le\gamma(e)$, so the zero map establishes (Yv). But $A(e)=\{-2,-1,1,2\}\subset\mathbb R$ is contained in $A(e)+A(e)$ and does not contain the only possible additive value, zero. This refutes the unrestricted implication even with bounded closed values.

For the positive result, first show that (Yv) forces every real additive function $H$ on $S$ to vanish. Otherwise choose an incomplete normed real space $Y$ with completion $\overline Y$ and a vector $v\in\overline Y\setminus Y$. For each $x$ choose $f(x)\in Y$ within $1/3$ of $H(x)v$. Then its defect is at most $1$, so [\[eq:yost\]](#eq:yost){reference-type="eqref" reference="eq:yost"} holds with $\gamma\equiv1$. An additive $a:S\to Y$ within $1$ of $f$ must satisfy, in the completion, $$a(x)=\lim_{n\to\infty}\frac{f(x^n)}{n}=H(x)v.$$ For an $x$ with $H(x)\ne0$, this contradicts $a(x)\in Y$.

Now take any nonempty bounded closed convex subadditive multifunction $A$ into a normed $Y$. For each continuous linear functional $\ell\in Y^*$ set $$p(x)=\sup_{z\in A(x)}\ell(z),\qquad
 q(x)=\inf_{z\in A(x)}\ell(z).$$ Then $p$ is subadditive, $q$ is superadditive, and $q\le p$. The functions $f=(p+q)/2$ and $\gamma=(p-q)/2$ satisfy the scalar condition [\[eq:yost\]](#eq:yost){reference-type="eqref" reference="eq:yost"}, directly by the two inequalities for $p,q$. Property (Yv) with $Y=\mathbb R$ yields an additive function between $q,p$, necessarily zero. Thus $q(x)\le0\le p(x)$ for every $\ell$. Since $A(x)$ is closed and convex, Hahn--Banach separation gives $0\in A(x)$. The zero map is an additive selection. ◻
:::

The proof uses the original universal quantifier over incomplete normed spaces. It does not settle the differently formulated Banach-space-only question. The scalar Yost--Kranz equivalence and closed-ball case were already established in [@badora2021 Theorem 4.1 and Remark 4.3].

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the finite separation argument, the shifted stability application, and the vector counterexample and restricted converse.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the exact primary definitions, the rational separation and all sign cases, and the incomplete-space argument and closed convex selection proof.
