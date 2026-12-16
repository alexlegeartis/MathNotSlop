# Almost Isometric Hölder Extensions between Banach Spaces (2005)

Alexey Kravatskiy · [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · December 16, 2026

## Abstract

Lancien and Randrianantoanina asked whether the almost isometric Hölder extension exponents form the closure of the isometric ones. We construct a separable real Banach space $Y$ such that every exponent is almost isometric for extension from the Euclidean plane into $Y$, but isometric extension fails throughout an open interval. The closure identity thus fails even when both spaces are Banach.

## 1. The question

Let $\mathcal A(X,Y)$ denote the exponents $\alpha\in(0,1]$ for which every map $f:A\to Y$ from a subset $A\subset X$ satisfying $\|f(x)-f(y)\|\le Kd(x,y)^\alpha$ extends to $X$ with the same bound. Let $\widetilde{\mathcal A}(X,Y)$ be the exponents for which such extensions exist with constant $\lambda K$ for every $\lambda>1$. All closures are relative to $(0,1]$.

In [Problem 5.1, p.56](https://matematicas.unex.es/~extracta/Vol-20-1/20J1Masly.pdf#page=6), Lancien and Randrianantoanina ask whether $\widetilde{\mathcal A}$ is closed and whether it equals $\overline{\mathcal A}$. They explicitly distinguish metric pairs and Banach pairs. The [companion note](https://github.com/alexlegeartis/MathNotSlop/tree/052b307b7bfb17856c691309f53d36dd65a3bdc3/results/analysis/holder-almost-isometric-exponents) proves closedness for all metric pairs and gives a non-Banach domain refuting the closure identity. This note gives a Banach domain refuting it as well.

**Theorem 1.** There is a separable real Banach space $Y$ such that, for the Euclidean plane $X=\mathbb R^2$,
$$
\widetilde{\mathcal A}(X,Y)=(0,1],\qquad
\mathcal A(X,Y)\cap\left(\frac{\log(3/2)}{\log\sqrt3},1\right)=\varnothing.
$$
In particular $\overline{\mathcal A(X,Y)}\ne\widetilde{\mathcal A}(X,Y)$.

## 2. A separable Banach extension space

Write $c$ for the real convergent sequences, with supremum norm, and $\ell:c\to\mathbb R$ for the limit functional.

**Lemma 2.** Let $\varnothing\ne A\subseteq B$ be finite metric spaces and let $\lambda>1$. If $f:A\to c$ is $1$-Lipschitz and $h:B\to\mathbb R$ is $\lambda$-Lipschitz with $h|_A=\ell f$, then $f$ extends to a $\lambda$-Lipschitz $g:B\to c$ with $\ell g=h$.

*Proof.* Form the coordinate envelopes
$$
L_n(x)=\max_{a\in A}\bigl(f_n(a)-\lambda d(x,a)\bigr),\qquad
U_n(x)=\min_{a\in A}\bigl(f_n(a)+\lambda d(x,a)\bigr).
$$
These are ordered by the triangle inequality, are $\lambda$-Lipschitz, and agree with $f_n$ on $A$. Clip $h$ between them by setting $g_n=\max(L_n,\min(h,U_n))$. Each $g_n$ has the same Lipschitz bound and agrees with $f_n$ on $A$. Since $A$ is finite, $f_n\to h|_A$ uniformly there. The limiting envelopes bracket $h$ by its Lipschitz bound; hence $g_n(x)\to h(x)$ for each $x$. This gives the desired map into $c$. $\square$

**Proposition 3.** Let $Y_0$ be a separable real Banach space and let $Q_0:Y_0\to c_0$ be a contraction. There exists a separable real Banach space $Y$ containing $Y_0$ isometrically such that:

1. Every $1$-Lipschitz map $f:A\to Y$ for finite metric spaces $A\subseteq B$ extends to $B$ with constant at most $\Lambda$ for every $\Lambda>1$.
2. Every $L\in Y^*$ with $\|L\|\le1$ and $L|_{Y_0}=0$ lifts to a contraction $Q:Y\to c$ extending $Q_0$ and satisfying $\ell Q=L$.

*Proof.* For a pointed finite metric space $(B,p)$ its real Lipschitz-free space $F(B,p)$ has generators $\delta_x$ for $x\in B\setminus\{p\}$ and $\delta_p=0$. The norm of $\sum_x a_x\delta_x$ is the supremum of $|\sum_x a_x\varphi(x)|$ over scalar $1$-Lipschitz $\varphi$ with $\varphi(p)=0$. The evaluation map is isometric by testing distance functions. The linearization of a pointed Banach-valued map has norm equal to its Lipschitz constant, by testing all scalar norm-one functionals. If $p\in A\subseteq B$, scalar McShane extension identifies $F(A,p)$ isometrically with the subspace of $F(B,p)$ spanned by evaluations of $A$.

Build an increasing sequence of separable Banach spaces $Y_j$, beginning with $Y_0$. At stage $j$ fix a countable dense set $D_j\subset Y_j$ containing $0$ and put $\lambda_j=1+2^{-j-1}$. Let $T$ be all tuples $t=(A_t,B_t,p_t,f_t)$ where $B_t$ is a finite rational metric space labelled by consecutive integers, $p_t\in A_t\subseteq B_t$, and $f_t:A_t\to D_j$ is $1$-Lipschitz with $f_t(p_t)=0$. This family is countable. Set $F_t=F(B_t,p_t)$, $E_t=F(A_t,p_t)$, and let $T_t:E_t\to Y_j$ be the linearization of $f_t$. Let $W=\bigoplus_t^{\ell_1}F_t$, $W_0=\bigoplus_t^{\ell_1}E_t$, and $T_0v=\sum_tT_tv_t$ for $v\in W_0$. This is a contraction. Form
$$
Y_{j+1}=(Y_j\oplus W)/\{(-T_0v,v):v\in W_0\},\qquad
\|(y,u)\|=\|y\|+\lambda_j\|u\|_W
$$
on the prequotient. The denominator is closed. The old space embeds isometrically since $\|y-T_0v\|+\lambda_j\|v\|_W\ge\|y\|+(\lambda_j-1)\|v\|_W$, with the reverse bound at $v=0$. If $\iota_t$ is the coordinate inclusion, $\widehat f_t(x)=[0,\iota_t\delta_x]$ extends $f_t$ to $B_t$ with constant at most $\lambda_j$. The completion $Y$ of the union is separable.

For item 1 normalize $f(p)=0$ by translation, where $p\in A$ (empty data and $|B|\le1$ are immediate). Let $m=\min_{x\ne y}d(x,y)>0$. For a positive rational $a$ put $d'(x,x)=0$ and
$$
d'(x,y)=a\bigl(1+\lceil d(x,y)/a\rceil\bigr)\quad(x\ne y).
$$
Subadditivity of the ceiling function makes $d'$ a rational metric, with $d+a\le d'\le d+2a$ off the diagonal. For arbitrarily large $j$, choose $z_b\in D_j$ for $b\in A$ with $\|z_b-f(b)\|\le a/2$, keeping $z_p=0$. Finiteness of $A$ and the increasing dense union make this possible. The new datum is $1$-Lipschitz for $d'$ since each range distance increases by at most $a$. After relabelling it is one of the stage-$j$ tuples, so it extends with bound $\lambda_j$ for $d'$. Replace the approximate values on $A$ by the exact $f(b)$. Every pair of distinct points has image distance at most $\lambda_j d(x,y)+(2\lambda_j+1)a$, hence the resulting Lipschitz constant is at most $\lambda_j+(2\lambda_j+1)a/m$. Choose $a$ small and $j$ sufficiently large. Undo the initial translation.

For item 2 fix $L$ on the completed $Y$. View the given $Q_0$ as a map into $c$, so $\ell Q_0=L|_{Y_0}=0$. Given a contraction $Q_j:Y_j\to c$ with $\ell Q_j=L|_{Y_j}$, apply Lemma 2 to $Q_jf_t$ and the scalar prescription $h_t=L\widehat f_t$. They agree in the limit on $A_t$, and their Lipschitz constants are at most $1$ and $\lambda_j$, respectively. The resulting $c$-valued map vanishes at $p_t$ and linearizes to $R_t:F_t\to c$ of norm at most $\lambda_j$. It agrees with $Q_jT_t$ on $E_t$ and has $\ell R_t(v)=L([0,\iota_tv])$, first on generators and then on $F_t$. Consequently
$$
Q_{j+1}([y,u])=Q_j(y)+\sum_t R_tu_t
$$
descends to the quotient, since it annihilates the denominator. The series converges absolutely, and its bound $\|y\|+\lambda_j\|u\|_W$ on the prequotient makes the descended map a contraction. It extends $Q_j$ and satisfies the limit identity. The compatible maps extend to the completion. $\square$

## 3. From finite data to proper metric domains

**Lemma 4.** Let $Y$ be complete and satisfy property 1 of Proposition 3. If $M$ is a proper metric space, $D\subseteq M$, and $f:D\to Y$ is $K$-Lipschitz, then $f$ extends to $M$ with constant $\Lambda K$ for every $\Lambda>1$.

*Proof.* For nonempty $D$ fix $o\in D$. Consider adding a $\delta$-separated set $S\subseteq\overline B(o,R)$ all of whose points are at distance at least $\delta>0$ from $D$. The set $S$ is finite by properness. Fix a desired cost $c>1$, choose $1<\lambda<c$ and $h>0$ with $\lambda+(\lambda+1)h/\delta\le c$. Set $L>2cR/(c-1)$. Choose a finite $h$-net $N\subseteq D\cap\overline B(o,L)$ of that set containing $o$. Property 1, applied to the finite metric $Kd$ if $K>0$, gives an extension $g$ of $f|_N$ to $N\cup S$ of constant at most $\lambda K$. For $K=0$ use a constant. Keep $f$ on $D$ and $g$ on $S$.

If $x\in S$ and $y\in D\cap\overline B(o,L)$, use $z\in N$ with $d(y,z)\le h$ to bound
$$
d_Y(g(x),f(y))\le \lambda Kd(x,y)+(\lambda+1)Kh\le cK d(x,y).
$$
For $y\in D\setminus\overline B(o,L)$ write $\rho=d(o,y)>L$. The bound with $o$ and the old data give
$$
d_Y(g(x),f(y))\le cKR+K\rho\le cK(\rho-R)\le cK d(x,y)
$$
by the choice of $L$. This proves the required bound for the layer.

Repeat with $R=n$, $\delta=2^{-n}$, and $c_n=\Lambda^{2^{-n}}$, taking a maximal separated set among the eligible points in each ball. Each set is finite and exists by total boundedness. By maximality the new domain is within $2^{-n}$ of every point in the $n$-th ball. The resulting domain is dense and the consistent maps on it cost at most $\prod_n c_n=\Lambda$; completeness of $Y$ gives the extension by continuity. Empty data extend by constants. $\square$

Because $(M,d^\alpha)$ is proper for every $0<\alpha\le1$ when $M$ is proper, the proposition and lemma give $\widetilde{\mathcal A}(M,Y)=(0,1]$ for every proper metric domain.

## 4. The obstruction to exact extension

Use Proposition 3 with
$$
U=\{w\in\mathbb R^3:\textstyle\sum_iw_i=0\},\quad
\|w\|_U=\|w\|_1,\qquad
Y_0=U\oplus_\infty c_0 ,
$$
and with $Q_0$ the projection to $c_0$. The domain here is $X=\mathbb R^2$ with the Euclidean norm. Fix $\alpha$ in the interval in Theorem 1. Choose three equally spaced unit-circle vertices $b_i$; their pairwise distances are $D=\sqrt3$. Set $f(b_i)=(w_i,0)$ with $w_i=s(e_i-e_1)$ and $s=D^\alpha/2$.

Let $\varepsilon_n=2^{-n}$ and fix a unit vector $u$. Recursively choose $R_n\to\infty$ increasing, with $R_0=1$, so that $p_n=R_n^\alpha-\varepsilon_n$ is increasing, $p_n>\max_i\|w_i\|_1$, and
$$
(R_n-\max(1,R_{n-1}))^\alpha\ge p_n.
$$
This is possible since $R^\alpha-(R-H)^\alpha\to0$ for fixed $H$ when $0<\alpha<1$. Put $a_n=R_nu$ and $f(a_n)=(0,(-1)^n p_ne_n)$, where $e_n$ is the $c_0$ coordinate vector. A pair of vertices has image distance $D^\alpha$; a pair consisting of $a_n$ and an earlier $a_m$ or a vertex has image distance $p_n$ and source distance at least $R_n-\max(1,R_{n-1})$. Thus all these data are $\alpha$-Hölder with constant $1$.

If $z$ were an exact extension value at $0$, then for any $L$ as in Proposition 3 its associated $Q$ gives
$$
\bigl|(Qz)_n-(-1)^n p_n\bigr|\le\|z-f(a_n)\|\le R_n^\alpha.
$$
The even coordinates of $Qz$ are at least $-\varepsilon_n$, and the odd coordinates at most $\varepsilon_n$. They tend to the common value $L(z)$, so $L(z)=0$. Hahn–Banach on $Y/Y_0$ gives $z\in Y_0$.

Writing $z=(w,v_0)$, the three vertices require $\|w-w_i\|_1\le1$ for all $i$. But $v=w+se_1$ has $\sum_j v_j=s$, and
$$
\sum_{i=1}^3\|w-w_i\|_1
=\sum_{j=1}^3(2|v_j|+|v_j-s|)\ \ge\ \sum_{j=1}^3(s+v_j)=4s.
$$
The largest distance is at least $4s/3=2D^\alpha/3>1$, a contradiction. The same $Y$ works for all exponents in the stated interval, proving Theorem 1. $\square$

## Related Work

- [Lancien–Randrianantoanina (2005)](https://arxiv.org/abs/math/0405565) exhibit $\mathcal A=(0,1)$ and $\widetilde{\mathcal A}=(0,1]$ between Banach spaces. This distinguishes two sets, but not $\widetilde{\mathcal A}$ from the closure of $\mathcal A$. [Kalton (2007), Proposition 8.2](https://kaltonmemorial.missouri.edu/assets/docs/isrjm2007.pdf#page=37) shows that exact and almost exact extension agree at each $0<\alpha<1$ for $c_0$ and $C(K)$ with $K$ compact metrizable.
- [Godefroy–Kalton (2003)](https://doi.org/10.4064/sm159-1-6) describe the free-space linearization. [Avilés et al. (2011), §3](https://arxiv.org/abs/1103.6065) and [Martínez Vañó–Rueda Zoca (2026)](https://doi.org/10.1007/s13163-026-00572-w) give antecedents for linear push-out and transfinite constructions. Here strict dilation on the free-space summands preserves separately prescribed limit functionals. These are then used to rule out exact extension. At each step there are only countably many finite rational metric pairs; the range stays separable. No priority claim is made.

## AI Usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the construction, checked the mathematical sources, and drafted the note.
