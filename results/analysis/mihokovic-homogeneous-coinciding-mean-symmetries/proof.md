# Homogeneous means with coinciding symmetries (2021)

Alexey Kravatskiy  
Research led by OpenAI Dot

## Original question

Farhi ([2010 preprint](https://arxiv.org/abs/1002.4757); [2013, p. 143](https://doi.org/10.4064/cm132-1-11)) introduced two symmetries on the set of strict symmetric means and asked for which means they coincide. He established coincidence for the harmonic, geometric and arithmetic means. Mihoković's [2021 Conjecture 1, p. 15](https://arxiv.org/pdf/2112.07489v1#page=15) asks whether a symmetric homogeneous mean with an asymptotic power series expansion satisfying Farhi's requirement 

> necessarily has the same coefficients as mean $L_c$, $c\in\mathbb R$.

The journal version ([2023, §4, Hypothesis 1](https://doi.org/10.3390/axioms12030238)) repeats the question. Mihoković had already constructed and verified coincidence for the whole family $L_c$ in 2021 Theorem 7 and Eq. (50), and 2023 Theorem 3 and Eq. (15). We prove necessity, without a regularity assumption, and thus establish the stronger identity of the means. The broader nonhomogeneous case of Farhi's question is not addressed.

## 1. Definitions and statement

A strict symmetric mean $M:(0,\infty)^2\to(0,\infty)$ satisfies $M(x,y)=M(y,x)$, $M(x,x)=x$, and $\min(x,y)<M(x,y)<\max(x,y)$ when $x\ne y$. These are exactly the relevant axioms in the original (Farhi/Mihoković) class, since symmetry and the property that $M(x,y)=x$ only if $x=y$ exclude both endpoints. Homogeneity means $M(\lambda x,\lambda y)=\lambda M(x,y)$ for every $\lambda>0$.

For each strict symmetric mean $N$ define the real-valued antisymmetric map


$$
\phi_N(x,y)=\log\frac{N(x,y)-x}{y-N(x,y)}\quad (x<y),
$$


extend by antisymmetry when $x>y$, and set $\phi_N(x,x)=0$. This is Farhi's coordinate, with the same sign as the original ratio $-[N(x,y)-x]/[N(x,y)-y]$. The group operation satisfies $\phi_{N_1*N_2}=\phi_{N_1}+\phi_{N_2}$. The group symmetry $S_M(N)$ has


$$
\phi_{S_M(N)}=2\phi_M-\phi_N.
$$


A functional complement of $N$ with respect to $M$ is a strict symmetric mean $K$ satisfying $M(N(x,y),K(x,y))=M(x,y)$ for every $x,y>0$. In the source the functional symmetry is denoted $\sigma_M(N)$ when it exists. We need only the consequence of coincidence


$$
M(N(x,y),S_M(N)(x,y))=M(x,y)\qquad
 \text{for all strict symmetric means }N,\ \ x,y>0.                 \tag{1}
$$


Coincidence $S_M=\sigma_M$ implies (1), without requiring a general uniqueness theorem for functional complements. For the classified means, uniqueness is proved below. No separate monotonicity of the unknown $M$ is assumed.

**Theorem.** A strict symmetric homogeneous mean satisfies (1) if and only if a real constant $c$ exists such that, for $x\ne y$, $m=M(x,y)$ is the unique root strictly between $x$ and $y$ of


$$
2(1+c)m^2-(1+2c)(x+y)m+2cxy=0.                                  \tag{2}
$$


These are precisely Mihoković's already-known means $L_c$, with the harmonic mean at $c=-1$, the geometric mean at $c=-1/2$, and the arithmetic mean at $c=0$. They indeed have a unique functional complement for every input mean $N$. Thus the theorem classifies the exact homogeneous coincidence class, not merely its asymptotic coefficients.

## 2. Level curves forced by group symmetry

Fix $0<x<y$, and put $m=M(x,y)$. Given any $u\in(x,y)$, choose a test strict symmetric mean $N$ with $N(x,y)=u$. This is allowed because the original set of means has no continuity assumption: use the arithmetic mean at all other unordered pairs and the value $u$ at $\{x,y\}$. Even a homogeneous strict symmetric test mean can be obtained, if desired, by setting a prescribed value at this ratio and extending by homogeneity. We use only the full class in the original definition.

Let $v=S_M(N)(x,y)$. Since $S_M$ is the group symmetry, the defining identity in the log ratio coordinates gives


$$
\frac{u-x}{y-u}\frac{v-x}{y-v}
   =\left(\frac{m-x}{y-m}\right)^2.                                \tag{3}
$$


For any $u\in(x,y)$ the positive ratio on the left determines a unique $v\in(x,y)$, since $v\mapsto(v-x)/(y-v)$ is strictly increasing from $0$ to $+\infty$. For $u<m$, it follows that $v>m$. By (1), $M(u,v)=m$.

Write $a=m-x>0$, $b=y-m>0$, $r=u-m$, $s=v-m$. Equation (3) is


$$
b^2(a+r)(a+s)=a^2(b-r)(b-s).
$$


Subtracting the two sides and dividing by $a+b>0$ yields


$$
ab(r+s)+(b-a)rs=0.
$$


For $u\ne m$ (hence $v\ne m$), this is equivalent to


$$
\frac1{u-m}+\frac1{v-m}=\kappa,
 \qquad
 \kappa:=\frac1{x-m}+\frac1{y-m}
        =\frac{a-b}{ab}.                                          \tag{4}
$$


The entire inward part of this level curve is therefore forced, not just its tangent or formal expansion.

More explicitly, take a distance $d$ with $0<d<a$, set $u=m-d$, and solve (4) for $v$:


$$
v=m+\frac{d}{1+\kappa d}.                                        \tag{5}
$$


The denominator is positive throughout this range: at $d=0$ it is $1$, and at $d=a$ it equals $a/b>0$. The function $d/(1+\kappa d)$ is strictly increasing with derivative $1/(1+\kappa d)^2$, and has value $b$ at $d=a$. Hence for $0<d<a$ we have $x<u<m<v<y$; (4) is equivalent to (3) with all factors nonzero. The group symmetry rule and (1) now give


$$
M\left(m-d,\ m+\frac{d}{1+\kappa d}\right)=m
       \qquad (0<d<a).                                           \tag{6}
$$



## 3. Homogeneity makes the level-curve parameter constant

First normalize any unequal pair $(x,y)$ by its positive mean $m$. By homogeneity $M(x/m,y/m)=1$. Take two arbitrary normalized unequal pairs $(x_i,y_i)$, $i=1,2$, with $0<x_i<1<y_i$ and $M(x_i,y_i)=1$. Write


$$
a_i=1-x_i,\quad b_i=y_i-1,\quad
 k_i=\frac1{x_i-1}+\frac1{y_i-1}.
$$


Equation (6) provides a continuous arc of pairs with mean one:


$$
u_i(d)=1-d,\qquad
 v_i(d)=1+\frac{d}{1+k_i d},\qquad 0<d<a_i.
$$


On each arc $u_i$ is strictly decreasing and positive, $v_i$ is strictly increasing and positive, and $v_i(d)/u_i(d)$ increases continuously from $1$ to $y_i/x_i>1$. Select a common ratio


$$
1<\rho<\min\{y_1/x_1,y_2/x_2\}.
$$


There are $d_i\in(0,a_i)$ such that $v_i(d_i)=\rho u_i(d_i)$. By (6), both resulting pairs have mean one. Homogeneity gives


$$
1=M(u_i(d_i),\rho u_i(d_i))=u_i(d_i)\,M(1,\rho).
$$


Because $M(1,\rho)>0$, the two values $u_i(d_i)$ are identical and so are the two $v_i(d_i)$. Substituting this common pair into (4) yields $k_1=k_2$.

Since the initial normalized pairs were arbitrary, there is a single real number $k$ independent of the unequal input pair. For every $x<y$, $m=M(x,y)$, its normalized parameter is


$$
k=\frac1{x/m-1}+\frac1{y/m-1}
  =\frac{m}{x-m}+\frac{m}{y-m}.                                   \tag{7}
$$


Set $c=k/2$. Multiplying (7) by $(x-m)(y-m)\ne0$ yields exactly (2).

This is the decisive step: at every level normalized to mean one, the inward arcs realize overlapping ratios near one; homogeneity makes the mean-one pair at a given ratio unique. Therefore their reciprocal-offset constants cannot differ. No continuity of $M$ was invoked.

## 4. Unique root, identification, and converse

For fixed $0<x<y$, define


$$
H_{x,y}(m)=\frac{m}{x-m}+\frac{m}{y-m},\qquad x<m<y .
$$


This is continuous, with derivative


$$
H'_{x,y}(m)=\frac{x}{(x-m)^2}+\frac{y}{(y-m)^2}>0 ;
$$


its limits are $-\infty$ as $m\downarrow x$ and $+\infty$ as $m\uparrow y$. Thus every real $k$ gives exactly one interior solution of (7). This also removes any ambiguity about the algebraic root, including the case $k=-2$.

For $c\ne-1$, the solution of (2) is


$$
L_c(x,y)=
 \frac{(1+2c)(x+y)+\sqrt{(x+y)^2+4c(1+c)(y-x)^2}}{4(1+c)} .        \tag{8}
$$


Indeed the discriminant inside the square root is at least $4xy>0$, because $4c(1+c)\ge-1$. The quadratic polynomial in (2) has value $x(x-y)<0$ at $x$ and $y(y-x)>0$ at $y$, so its interior root changes sign from negative to positive and has positive derivative there. The root with the plus square root is precisely this positive-derivative root, even for $c<-1$. At $c=-1$ the equation becomes linear, with solution $2xy/(x+y)$. For $x=y$ define $L_c(x,x)=x$; (8) agrees with this value. This is the known family in the 2021 arXiv Eq(50)/Theorem7 and journal Eq(15)/Theorem3. It is strict symmetric and homogeneous by uniqueness of the solution of (7), not by an extra regularity assumption.

For completeness the entire coincidence, including uniqueness of the functional complement, follows directly from (7). Fix this $M=L_c$, $x<y$, $m=M(x,y)$, and a test mean $N$ with $u=N(x,y)\in(x,y)$. Let $v=S_M(N)(x,y)$, which solves (3). When $u=m$, (3) gives $v=m$; hence $M(u,v)=m$. Otherwise $u$ and $v$ lie on opposite sides of $m$, and (4) gives


$$
\frac{m}{u-m}+\frac{m}{v-m}=m\kappa=k.
$$


For the unordered pair $(u,v)$, the unique interior root characterization (7) implies $M(u,v)=m$. Consequently $S_M(N)$ is a functional complement. If another strict mean $K$ gives $M(u,K(x,y))=m$, then when $u=m$, strictness forces $K(x,y)=m$. Otherwise strictness places $K(x,y)$ on the opposite side of $m$ from $u$, so (7) forces


$$
\frac1{K(x,y)-m}=\frac{k}{m}-\frac1{u-m}.
$$


The right side is fixed, nonzero (there is a finite solution $v$), so $K(x,y)=v$. On the diagonal this is automatic. This proves actual uniqueness and full equality of both symmetry maps on these means. The converse was already known from Mihoković's theorem; the above is an elementary alternate verification, not a novelty claim.

## 5. Original asymptotic coefficients

For $z>|t|$ let $x=z-t,\ y=z+t$, and put $M(x,y)=z+\delta$. Equation (2) reduces to


$$
(1+c)\delta^2+z\delta-ct^2=0.
$$


Write $w=t^2/z^2,\ d=\delta/z$. The branch with $d(0)=0$ solves $d+(1+c)d^2=cw$. For fixed $t$, the branch is analytic at $w=0$, either by its explicit square root or because the linear coefficient in $d$ is one. Writing $d(w)=\sum_{n\ge1}d_nw^n$, the usual Catalan generating series gives


$$
d(w)=\sum_{n\ge1}(-1)^{n-1} C_{n-1}c^n(1+c)^{n-1}w^n,\qquad
 C_j=\frac1{j+1}\binom{2j}{j}.
$$


This formula also holds at $c=0$ (zero series) and $c=-1$ (only $n=1$). It can be verified without a named generating function by recursion: the coefficient of $w$ is $c$; for $n\ge2$ it is $-(1+c)\sum_{j=1}^{n-1}d_jd_{n-j}$, which gives the displayed coefficients by the Catalan recursion. Therefore


$$
M(z-t,z+t)=z+\sum_{n\ge1}(-1)^{n-1}C_{n-1}c^n(1+c)^{n-1}
                      t^{2n}z^{1-2n}
$$


for sufficiently large $z$, with the full asymptotic expansion stated by Mihoković. This establishes the original coefficient conjecture; the exact equality of means is stronger. Since $c$ is the coefficient of $t^2/z$, it is unique.

## Related Work

The group log-ratio coordinate and basic examples are due to [Farhi (2010/2013)](https://doi.org/10.4064/cm132-1-11). Mihoković's [2021](https://arxiv.org/abs/2112.07489v1) and [2023](https://doi.org/10.3390/axioms12030238) papers give the whole positive family, its quadratic identity and Catalan coefficients. Her abstract in the [2025 conference report, p. 119](https://studmath.uken.krakow.pl/article/download/12751/11408/49069#page=13) repeats the known positive family in the discussion of further properties of means. [Farhi (2026), p. 68](https://doi.org/10.2478/tmmp-2026-0008) describes the 2023 result as a partial solution of his question and treats other properties of diagonal expansions. [Raïssouli–Chergui (2022)](https://doi.org/10.2478/ausm-2022-0010) use the logarithmic coordinate to study metric topology; [Burić–Mihoković–Milas (2026)](https://arxiv.org/abs/2608.00070) concern nonsymmetric compound mean recursions. The result here classifies exactly the homogeneous coincidence class, not all means.

## AI Usage

OpenAI Dot developed the level-curve and homogeneity argument, checked the algebra and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot agent independently checked the original 2021 and 2023 statements, the full proof, source attribution and scoped priority.
