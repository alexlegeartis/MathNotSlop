# The original question

In a remark at the Twenty-Fourth International Symposium on Functional Equations (South Hadley, 1986; conference report published 1987), Alsina asked for the continuous decreasing involutions $f:(0,\infty)\to(0,\infty)$ satisfying $$\label{eq:alsina}
 f(x+y)+f(f(x)+f(y))
 =f(f(x+f(y))+f(f(x)+y)),\qquad x,y>0.$$ Matkowski and Sablik (Matkowski and Sablik 1986, 2001) studied this equation. The latter paper states: *However, the original problem remains open.* Its stronger parameterized equation and results for geometrically convex or concave functions do not settle the original equation. Remark 3.4 asks about the ordinary convex subclass. We require neither convexity nor differentiability in advance.



**Theorem 1**. *Every continuous decreasing involution satisfying <a href="#eq:alsina" data-reference-type="eqref" data-reference="eq:alsina">[eq:alsina]</a> is $f(x)=c/x$ for some $c>0$, and each such function satisfies the equation.*



A decreasing involution is strictly decreasing and onto. It has a unique fixed point $a>0$; rescaling by $F(x)=f(ax)/a$ preserves the equation. We may assume $f(1)=1$.

# The equation forces convexity

For $x,y,c>0$, set $$d_y(c)=y-f(f(y)+c)>0,\quad
 z=f(f(x)+y)<x,\quad D_y f(x)=f(x+y)-f(x).$$ Using $f(z)=f(x)+y$, equation <a href="#eq:alsina" data-reference-type="eqref" data-reference="eq:alsina">[eq:alsina]</a> gives $$\label{eq:key}
 D_y f(x)-D_y f(z)
 =d_y(f(x))+f(z+y-d_y(x))-f(z+y)>0.$$

To prove local Lipschitz continuity, fix a compact positive interval $I$ and choose a differentiability point $x_0$ of the monotone function $f$ to its left. For $x\in I$ put $d=f(x_0)-f(x)>0$. When $y>0$ is sufficiently small uniformly on $I$, let $n=\lfloor d/y\rfloor$ and $s=d/n\in[y,2y]$. The map $q\mapsto f(f(q)+s)$, iterated $n$ times, takes $x$ to $x_0$. Thus <a href="#eq:key" data-reference-type="eqref" data-reference="eq:key">[eq:key]</a> implies $D_s f(x)\ge D_s f(x_0)$ and $$0\le -D_y f(x)\le-D_s f(x)\le-D_s f(x_0)\le C s\le 2Cy.$$ The constant is available at the differentiability point; larger differences follow by partitioning into small increments. Hence $f$ is locally Lipschitz and absolutely continuous.

For arbitrary differentiability points $x_0<x$, repeat with $s_n=(f(x_0)-f(x))/n$. Divide by $s_n$ and pass to the limit to obtain $f'(x)\ge f'(x_0)$. The almost-everywhere derivative is nondecreasing, which by absolute continuity proves convexity. Finite left and right derivatives exist at every positive point and are strictly negative: a nonnegative right derivative of a decreasing convex function would force a constant tail.

# Removal of corners and second derivative

For fixed $c>0$, choose a differentiability point $x$ with $f(x)>c$. Local Lipschitz continuity gives $z-x=O(y)$. Differentiability at $x$ gives $D_y f(x)-D_y f(z)=o(y)$, so by <a href="#eq:key" data-reference-type="eqref" data-reference="eq:key">[eq:key]</a> and monotonicity in $c$, $$d_y(c)\le d_y(f(x))=o(y)\quad(y\downarrow0).$$ At an arbitrary $x$, let $\ell=f'_-(x)<0$ and $r=f'_+(x)<0$. The one-sided inverse derivative for the involution gives $(x-z)/y\to-1/\ell=:A>0$. One-sided linear expansions then imply $$\frac{D_yf(x)-D_yf(z)}y\longrightarrow (r-\ell)\min(A,1).$$ The right side of <a href="#eq:key" data-reference-type="eqref" data-reference="eq:key">[eq:key]</a>, divided by $y$, tends to zero by the bound on $d_y$ and local Lipschitz continuity. Thus $r=\ell$ everywhere, and the convex function is $C^1$. Write $u=-f'>0$, so involution gives $u(f(x))=1/u(x)$.

Set $T_y(c)=d_y(c)/y^2$. These functions are nonnegative, increasing and concave. For fixed $c$, choose $x$ with $f(x)>c$ at which the monotone function $f'$ has a finite derivative. Since $x-z=O(y)$, the left side of <a href="#eq:key" data-reference-type="eqref" data-reference="eq:key">[eq:key]</a> is $$\int_0^y\big(f'(x+s)-f'(z+s)\big)\,ds=O(y^2).$$ It follows that $T_y(c)$ is bounded as $y\downarrow0$; monotonicity extends this to compact ranges of positive $c$.

Conversely on a compact interval $I$, continuity and strict negativity of $f'$ on the inverse argument range give $x-z\ge A_0 y$ for a constant $A_0>0$, uniformly for sufficiently small $y>0$. The right side of <a href="#eq:key" data-reference-type="eqref" data-reference="eq:key">[eq:key]</a> is at most $C_I y^2$ by the bound on $T_y$ and local Lipschitz continuity. Choose $0<\lambda\le\min(A_0/2,1/2)$. For $0\le s\le\lambda y$, monotonicity of $f'$ gives $$C_I y^2\ge \int_0^y(f'(x+s)-f'(z+s))\,ds
 \ge\lambda y\big(f'(x)-f'(x-\lambda y)\big).$$ Therefore $f'$ too is locally Lipschitz and absolutely continuous.

Since $T_y$ are concave and locally uniformly bounded, a sequence of positive $y$ tending to zero has a locally uniformly convergent subsequence with continuous concave limit $D(c)$ for $c>0$. At every differentiability point of $f'$, the integral expression above and $(x-z)/y\to1/u(x)$ give $$\frac{D_yf(x)-D_yf(z)}{y^2}\longrightarrow\frac{f''(x)}{u(x)}.$$ Indeed the difference of the two values of $f'$ is $f''(x)(x-z)+o(y)$ uniformly for $0\le s\le y$. Along the subsequence the right side of <a href="#eq:key" data-reference-type="eqref" data-reference="eq:key">[eq:key]</a>, divided by $y^2$, tends to $D(f(x))+u(x)D(x)$ by the mean value theorem. Thus the a.e. derivative of the absolutely continuous function $f'$ is the continuous function $$\label{eq:second}
 f''(x)=u(x)\big(D(f(x))+u(x)D(x)\big).$$ Integration proves that $f$ is $C^2$ and <a href="#eq:second" data-reference-type="eqref" data-reference="eq:second">[eq:second]</a> holds everywhere.

# Determining the limit and the solution

Substituting $x=1$ in <a href="#eq:alsina" data-reference-type="eqref" data-reference="eq:alsina">[eq:alsina]</a> yields $f(1+y)+f(1+f(y))=1$, since the sum equals its image under $f$ and $1$ is the unique fixed point. Differentiating the involution at $1$ gives $f'(1)=-1$. Hence $$T_y(1)=\frac{y+f(1+y)-1}{y^2}\longrightarrow k:=\tfrac12 f''(1)\ge0.$$ The maps $g_c(y)=f(f(y)+c)=y-d_y(c)$ form a semigroup: $g_{c+d}=g_d\circ g_c$. Therefore $$d_y(c+d)=d_y(c)+d_{g_c(y)}(d),\qquad g_c(y)/y\to1.$$ Induction yields $T_y(m)\to mk$ for every positive integer $m$. The concave limit $D$ thus has $D(m)=mk$. Between consecutive positive integers the lower chord and the slope of the next interval force $D(c)=kc$. On $(0,1)$, the same upper bound follows from the slope on $[1,2]$, and $T_y(0)=0$ gives $T_y(c)\ge cT_y(1)$. Hence $D(c)=kc$ for every $c>0$. Equation <a href="#eq:second" data-reference-type="eqref" data-reference="eq:second">[eq:second]</a> reduces to $u'=-ku(f+xu)$.

Set $t=\log x$ and define $H(t)=xf(x)$, $V(t)=xu(x)/f(x)$. Then $$\dot H=H(1-V),\qquad
 \dot V=V(1+V)(1-kH),\qquad H(0)=V(0)=1.$$ If $k<1$, initially $\dot V>0$; the region $H\le1,V\ge1$ is invariant and the inequalities become strict for positive $t$. If $k>1$, the opposite region $H\ge1,V\le1$ is invariant and its inequalities become strict. Both are impossible: <a href="#eq:alsina" data-reference-type="eqref" data-reference="eq:alsina">[eq:alsina]</a> at $x=y=1$ gives $2f(2)=f(2f(2))$, whence $2f(2)=1$ by the unique fixed point, so $H(\log2)=1$. Consequently $k=1$. The polynomial autonomous system then has the equilibrium $(H,V)=(1,1)$; uniqueness of the initial value problem implies that it is the solution. Thus $f(x)=1/x$ for $x\ge1$ and also for $x<1$ by involution. Undo normalization. Direct substitution of $f(x)=c/x$ verifies the equation.

# Related work

Matkowski and Sablik establish a normalized involution lemma and solve subclasses under geometric convexity or stronger parameterized identities (Matkowski and Sablik 1986, 2001). Here no such extra regularity is assumed. The convex subclass question in Remark 3.4 is subsumed, not a separate independent result. Targeted author, title and equation searches located no matching later solution; no absolute priority claim is made.

# AI Usage

OpenAI Dot mathematics research agent discovered the lattice-difference identity, automatic regularity and normalized differential system. Coordinating OpenAI Dot checked the steps, including the direct Lipschitz argument for $f'$, and prepared the note.

# AI Reviewers

Coordinating AI review checked the identity, limiting arguments, original scope and differential system. An additional independent OpenAI research reviewer verified the exact 2001 equation, the lattice difference, both regularity steps, the semigroup limit and autonomous-system conclusion. No human or formal proof-assistant verification claimed.





Matkowski, Janusz, and Maciej Sablik. 1986. “Some Remarks on a Problem of c. Alsina.” *Stochastica* 10 (3): 199–212.





———. 2001. “On a Problem of Alsina Again.” *Journal of Mathematical Analysis and Applications* 254: 627–35. <https://doi.org/10.1006/jmaa.2000.7268>.




