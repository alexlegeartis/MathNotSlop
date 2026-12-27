# A Strongly Pseudoconvex Domain with No Finite Minimizing Kobayashi Chain (1994–1995)

Krantz conjectured that distances in strongly pseudoconvex domains can be realized by analytic-disc chains of uniformly bounded finite length. We give a bounded smooth strongly pseudoconvex domain in $\mathbb C^3$ where pairs on a real interior interval admit no finite minimizing chain at all. The projection to the unit disc gives a lower bound achieved in the limit by chains that switch between two sheets of complex geodesics. The boundary conditions rigidly classify every projection-extremal disc, making any exact finite switch impossible. Compactness gives a strict gap for each fixed number of links. The same example also gives nonattainment of the unconvexified Kobayashi–Royden length by any absolutely continuous curve, answering the question of Nikolov and Ökten (2022).


Does strong pseudoconvexity guarantee a finite bound on the number of analytic discs needed to realize the integrated Kobayashi distance between every pair of points?

Source: Krantz's conjecture, recorded by Pang, p. 124 of  ([Pang (1994)](https://doi.org/10.2140/pjm.1994.162.121)), and Prize Problem 1, p. 23 of the [1995 problem list](https://arxiv.org/pdf/math/9509202v1#page=23)  ([Buzzard et al. (1995)](https://arxiv.org/abs/math/9509202v1)). Pang allows the bound to depend on the domain and attributes the conjecture to  ([Krantz (1991)](https://doi.org/10.1090/pspum/052.1/1128519)).

Write $\Delta$ for the unit disc and

$$

 \rho(a,b)=\operatorname{arctanh}\left|\frac{a-b}{1-\bar a b}\right|.

$$

For a domain $D$, let $d_m$ be the infimum of total Poincaré link lengths over analytic-disc chains with at most $m$ links, let $d_\infty=\inf_m d_m$, and denote the integrated Kobayashi–Royden distance by $d^{\mathrm{int}}$.

## Theorem.
There is a bounded domain $D\subset\mathbb C^3$ with $C^\infty$ strongly pseudoconvex boundary, containing the real segment $p_t=(t,0,0)$, $t\in I=[-1/8,1/8]$, such that for every $u<v$ in $I$,

$$

 d^{\mathrm{int}}(p_u,p_v)=d_\infty(p_u,p_v)=\rho(u,v),
 \qquad d_m(p_u,p_v)>\rho(u,v)\quad(m\ge1).

$$

For each fixed pair, $d_m(p_u,p_v)-\rho(u,v)=O(m^{-1})$ as $m\to\infty$.

## Construction of the domain.
Use coordinates $(z,w,\xi)\in\mathbb C^3$ and put $x=\operatorname{Re}(w\bar z)$. Choose $C^\infty$ real functions $h,s$ such that $h\ge0$, $h>0$ exactly on $(-1,1)$, $\|h''\|_\infty\le1/2$, and $|s|\le1$ with $s(x)=1$ for $x\ge1$ and $s(x)=-1$ for $x\le-1$. Choose a smooth convex nondecreasing $G:[0,\infty)\to[0,\infty)$ that vanishes on $[0,64]$, satisfies $G'>0$ on $(64,\infty)$, and has $G(81)>2$. Such functions are obtained from smooth bumps and integrals of positive smooth functions. With sufficiently small $\eta>0$ followed by sufficiently small $\epsilon>0$, set

$$\begin{aligned}
 \Psi&=|w|^2-\operatorname{Re}(w^2\bar z^2)+h(x)
       +\eta|\xi-i s(x)w^2|^2,\\
 R&=|z|^2-1+G(|w|^2+|\xi|^2)+\epsilon\Psi .
\end{aligned}$$

Let $D_0=\{|z|<1,\ R<0\}$ and $D$ be its component containing $p_0$. On $|z|\le1$ we have $\Psi\ge0$ because the first difference is at least $(1-|z|^2)|w|^2$. Thus $\overline{D_0}\subset\{|z|\le1,\ \|(w,\xi)\|\le9\}$. In particular, if $(z,w,\xi)\in\overline{D_0}$ and $|z|=1$, all the nonnegative terms in $R$ vanish. The first difference equals $2(\operatorname{Im}(w\bar z))^2$ there, yielding

$$
 w\bar z\in\mathbb R,\quad |w\bar z|\ge1,\quad
 \xi=i\,\operatorname{sign}(w\bar z)\,w^2.
 
$$


We verify that $R$ is a smooth strictly plurisubharmonic defining function near the boundary. All derivative bounds below are taken on the fixed compact neighbourhood

$$

 Q=\{|z|\le1.01,\ \|(w,\xi)\|\le9.1\}.

$$

For fixed $z$ the $(w,\xi)$-Levi form of the first three summands in $\Psi$ is at least $(1-|z|^2/8)|a|^2\ge3|a|^2/4$ on $(a,b)\in\mathbb C^2$. Indeed, the second is pluriharmonic in $w$ and the third contributes $h''(x)|z|^2/4$. The last squared term has $\xi\bar\xi$ entry one, and its remaining entries are bounded by some $M\ge1$ on $Q$. Its Levi form is therefore bounded below by

$$

 -(M+2M^2)|a|^2+\tfrac12|b|^2.

$$

Choose $\eta(M+2M^2)\le1/4$. Then the $(w,\xi)$-block of $L_\Psi$ is bounded below by $cI$, where $c=\min(1/2,\eta/2)>0$. For a full vector $(\alpha,\beta)\in\mathbb C\times\mathbb C^2$, boundedness of the remaining blocks gives

$$

 L_\Psi[\alpha,\beta]\ge -M'|\alpha|^2
   -2M'|\alpha|\|\beta\|+c\|\beta\|^2

$$

for a fixed $M'$. The $G$ term is plurisubharmonic, so

$$

 L_R\ge (1-\epsilon[M'+2(M')^2/c])|\alpha|^2+
 \tfrac{\epsilon c}{2}\|\beta\|^2.

$$

This is strictly positive on nonzero vectors for small $\epsilon$.

Near $\overline{D_0}$, the condition $|z|<1$ is redundant in $R<0$: on $Q$ with $|z|>1$,

$$

 R\ge (|z|^2-1)(1-\epsilon|w|^2)>0

$$

when $\epsilon(9.1)^2<1$, and $R\ge0$ when $|z|=1$. At a boundary point with $|z|\ge1/2$, the radial $z$ derivative is at least $1/2-\epsilon C_1>0$. If $|z|<1/2$, put $S=|w|^2+|\xi|^2$. The equation $R=0$ gives $G(S)\ge1/2$ for small $\epsilon$. On $\{S\le81,\ G(S)\ge1/2\}$, the continuous function $2SG'(S)$ has strictly positive minimum $c_G$. The radial $(w,\xi)$ derivative of $R$ is at least $c_G-\epsilon C_2>0$. Thus $dR\ne0$ on the boundary. Every boundary point of $D$ belongs to $\partial D_0$. The implicit function theorem gives a connected local negative side of $R$, which belongs to $D$ because it meets $D$. This proves the claimed smooth strong pseudoconvexity of $\partial D$. Finally, $R(p_t)=t^2-1+\epsilon h(0)<0$ for all $t\in I$, so the entire segment lies in $D$.

## Two families of projection-extremal discs.
For $t\in I$ let

$$

 P_t(\zeta)=2\zeta-\frac{2t}{1+t^2}(1+\zeta^2)
 =\frac{2(\zeta-t)(1-t\zeta)}{1+t^2},
\qquad
 F_t^\sigma(\zeta)=(\zeta,\sigma P_t(\zeta),i\sigma P_t(\zeta)^2),
 \quad\sigma=\pm1.

$$

These discs pass through $p_t$ at $\zeta=t$. On the unit circle,

$$

 e^{-i\theta}P_t(e^{i\theta})
    =2-\frac{4t}{1+t^2}\cos\theta \in[3/2,5/2].

$$

The maximum modulus principle gives $|P_t|\le5/2$ on the closed disc, hence the norm of the last two coordinates is less than $7$, and the $G$ term vanishes. The boundary identities imply that $\Psi(F_t^\sigma(e^{i\theta}))=0$. A uniform bound $M''$ on radial derivatives of these smooth composites on the compact parameter set gives

$$

 |\Psi(F_t^\sigma(\zeta))|\le M''(1-|\zeta|^2).

$$

With the further choice $\epsilon M''<1$ this yields $R(F_t^\sigma(\zeta))<0$ throughout $\Delta$. The discs thus lie in $D_0$, and connectedness together with $p_t\in D$ places them in $D$. All the restrictions on $\epsilon$ have positive upper bounds fixed after $\eta$ is chosen. The projection $f(z,w,\xi)=z$ maps $D$ to $\Delta$ and satisfies $f\circ F_t^\sigma=\mathrm{id}_\Delta$.

## The distance between points of the real segment.
Contractivity of $f$ for both the infinitesimal and chain definitions gives $d^{\mathrm{int}},d_\infty\ge\rho(u,v)$. Partition $[u,v]$ into $N$ equal intervals $[t,t+\delta]$ with midpoint $b=t+\delta/2$. For each interval, go from $p_t$ along $F_t^+$ to $A=F_t^+(b)$, join $A$ to $B=F_{t+\delta}^-(b)$ by an affine analytic disc, and follow $F_{t+\delta}^-$ to $p_{t+\delta}$. The first and last parameter lengths sum to $\rho(t,t+\delta)$. The middle link can be chosen to have length $O(\delta^2)$ uniformly in $t$. Indeed,

$$

 P_t(b)=\delta\frac{1-tb}{1+t^2},\qquad
 -P_{t+\delta}(b)=\delta\frac{1-(t+\delta)b}{1+(t+\delta)^2}.

$$

The difference is $O(\delta^2)$ by bounded derivatives on $I^2$; both third coordinates are $O(\delta^2)$. Thus $\|A-B\|=O(\delta^2)$, and both points are $O(\delta)$ from $p_b$. A fixed positive radius Euclidean ball about each $p_b$ is contained in $D$, by compactness of the segment. For small $\delta$ an affine disc of uniform radius about $A$ in the direction $B-A$ stays in that ball; the parameter of $B$ has modulus $O(\delta^2)$. Its link length is $O(\delta^2)$.

The resulting $3N$-link chain has total length at most $\rho(u,v)+O(N^{-1})$, since the real segment is a Poincaré geodesic. Images of the parameter geodesics give piecewise smooth paths whose integrated Kobayashi–Royden lengths are bounded by the same sum, by infinitesimal contractivity. Taking $N\to\infty$ proves the equality of both distances and, with $N=\lfloor m/3\rfloor$, the asserted upper estimate for the fixed-chain gap.

## Rigidity of an exact extremal disc.
Let $H$ be an analytic disc in $D$ whose projection is an automorphism of $\Delta$. Reparametrize so that $H(\zeta)=(\zeta,W(\zeta),V(\zeta))$. The functions $W,V$ are bounded holomorphic, and their radial limits belong to $\overline D$ almost everywhere. By (boundary identities), $e^{-i\theta}W(e^{i\theta})$ is real with absolute value at least one. Its Fourier modes below $-1$ vanish by holomorphicity and hence the modes above $1$ vanish by reality. Consequently

$$
 W(\zeta)=a+b\zeta+\bar a\zeta^2,\qquad
 a\in\mathbb C,\quad b\in\mathbb R .
 
$$

The real continuous boundary function $b+2\operatorname{Re}(ae^{-i\theta})$ has absolute value at least one everywhere, by continuity. Its sign $\sigma$ is constant, and $\sigma b\ge1+2|a|$. The boundary identity for $V$ and holomorphic uniqueness from its Hardy boundary trace imply $V=i\sigma W^2$ on $\Delta$. If $W(x)$ is real at any real point $x\in(-1,1)$, then (polynomial representation) gives $(1-x^2)\operatorname{Im}a=0$, so $a$ is real. In that case $W$ is real on the real interval and

$$
 \sigma W'(x)=\sigma(b+2ax)\ge1\qquad (-1<x<1).
 
$$


## No minimizing finite chain.
Suppose a finite chain from $p_u$ to $p_v$ attains total length $\rho(u,v)$. Schwarz–Pick for its projections, followed by the Poincaré triangle inequality, gives two successive lower bounds on its total length, both ending at $\rho(u,v)$. Equality forces each individual contraction deficit and the triangle deficit to be zero. After deleting zero-length links, the projected joins therefore satisfy

$$

 u=x_0<x_1<\cdots<x_L=v.

$$

Here we used uniqueness of the Poincaré geodesic and its equality case in the triangle inequality. Each link has two distinct projected endpoints and hence, by Schwarz–Pick equality, its projection is an automorphism. It can be reparametrized and classified as above.

The first disc has $W(u)=0$ and real $a$, so (derivative inequality) gives a nonzero real value at the first join with sign $\sigma_1$. At every successive join the outgoing disc has the same real $W$ there and hence real $a$. A change of sign $\sigma$ is impossible unless the common $W$ is zero: equality of the third coordinates demands $i\sigma W^2=-i\sigma W^2$. But up to the first possible change, (derivative inequality) makes $\sigma_1 W$ strictly increase from zero through all the intervals. It cannot vanish at that join. All links thus have the same sign, and the final $W(v)$ is nonzero, a contradiction.

## Strict gap at every fixed chain length.
For completeness, whenever $d_m$ is finite, the infimum defining it is achieved. Take a minimizing sequence of chains with at most $m$ links and pad with constant discs. Normalize the endpoint parameters of each disc by automorphisms to $0,r_j$ with $0\le r_j<1$. A uniform total length bound places every $r_j$ in a fixed compact subinterval of $[0,1)$, and boundedness of $D$ gives, by Montel's theorem, a common subsequence converging locally uniformly on each of the $m$ discs, with all parameters also converging.

The limiting discs have image in $\overline D$. The first starts at $p_u\in D$. Composition with $R$ is subharmonic and nonpositive everywhere, and negative at that starting point. The maximum principle makes it negative everywhere. Likewise the first coordinate modulus is less than one by maximum modulus. Thus the image belongs to $D_0$, and connectedness places it in $D$. Evaluation at the converging terminal parameter gives an interior point that is the next limit disc's initial value. Induction proves that all limiting discs remain in $D$, and continuity preserves matching, endpoints, and total length. The fixed-$m$ infimum is achieved. Since no finite chain can attain $\rho(u,v)$, the inequality is strict (and is automatic when the infimum is infinite). This completes the proof.

## A consequence for Royden length minimizers (Nikolov–Ökten, 2022).
Nikolov and Ökten asked whether the integrated Kobayashi–Royden length infimum over piecewise $C^1$ curves is attained on taut domains ([2022 preprint, p. 5, following (4)](https://arxiv.org/pdf/2206.08344v1#page=5)). Their revised formulation explicitly asks whether metric Kobayashi geodesics are also $1$-geodesics for the unconvexified Royden metric ([Remark 1, p. 3](https://arxiv.org/pdf/2206.08344v2#page=3)). The same domain $D$ answers both formulations negatively. More precisely, for $u<v$ in $I$, no absolutely continuous curve from $p_u$ to $p_v$ attains the Royden length infimum, whereas the real segment is a metric Kobayashi geodesic.

Write $\kappa_D(p;v)$ for the Kobayashi–Royden infinitesimal metric, and $\widehat\kappa_D(p;v)$ for its convexification (the Kobayashi–Buseman metric). At every point $p\in D$ and nonzero vector $v$, the infimum in the definition
$$
 \kappa_D(p;v)=\inf\{r>0:\ \varphi\in\mathcal O(\Delta,D),\
           \varphi(0)=p,\ r\varphi'(0)=v\}
$$
is attained. Indeed boundedness and Cauchy's estimate imply $\kappa_D(p;v)\ge c\|v\|$ with $c>0$ depending only on $D$. A minimizing sequence of discs has a locally uniform limit by Montel, and the same defining-function maximum principle used above keeps the limit inside $D$. The derivative condition passes to the limit. The boundedness and maximum principle also show that $D$ is taut: a locally uniform limit of discs either takes values in $D$ or is entirely outside $D$, in which case the sequence converges compactly away from $D$.

Projection gives $\kappa_D(p_t;(1,0,0))\ge (1-t^2)^{-1}$. In case of equality, an attaining disc has a projection that is an automorphism by the infinitesimal Schwarz–Pick equality. After reparametrization the polynomial classification above applies: $W(t)=0$ forces $a$ real, and (derivative inequality) gives $|W'(t)|\ge1$, contradicting the horizontal derivative. On the other hand, the derivatives of $F_t^+$ and $F_t^-$ at $t$ are $(1,\pm P_t'(t),0)$, both of Royden norm exactly $(1-t^2)^{-1}$ by projection and the disc estimate. Convexification bounds the norm of their midpoint by the same value; the convex seminorm $v\mapsto |v_z|/(1-t^2)$ gives the opposite bound. Thus
$$
 \widehat\kappa_D(p_t;(1,0,0))=\frac1{1-t^2}
       <\kappa_D(p_t;(1,0,0)).
$$
The real segment, parametrized by $\operatorname{arctanh}t$, is isometric for the Kobayashi distance by the distance equality already proved. Its Buseman length equals that distance, whereas its Royden length is strictly larger.

In fact no alternative absolutely continuous curve attains the latter length infimum. Suppose $\gamma(s)=(x(s),w(s),\xi(s))$ from $p_u$ to $p_v$ did, with $s\in[0,1]$. Its projected Poincaré length is at least $\rho(u,v)$ and at most its Royden length, which equals $\rho(u,v)$. By uniqueness of the Poincaré metric geodesic and equality in the triangle inequality, $x(s)\in[u,v]$ is real and nondecreasing. Equality of the integrated speeds gives
$$
 \kappa_D(\gamma(s);\gamma'(s))=\frac{x'(s)}{1-x(s)^2}
     \quad\text{for almost every }s.
$$
At points where $x'=0$ we have $\gamma'=0$ almost everywhere, by the uniform Euclidean lower bound. At almost every point where $x'>0$, choose an attaining disc for the tangent vector. Its projection is again an automorphism. Reparametrizing by the first coordinate, the classified disc satisfies $W(x)=w$, $W'(x)x'=w'$, and $V(x)=\xi$. The polynomial representation gives
$$
 \operatorname{Im}w=(1-x^2)\operatorname{Im}a,\qquad
 \operatorname{Im}w'=-2xx'\operatorname{Im}a .
$$
Thus $\operatorname{Im}w/(1-x^2)$ has derivative zero almost everywhere, including the stationary set. It is absolutely continuous and initially zero, so $w$ is real everywhere. The same classification then gives, at almost every point where $x'>0$,
$$
 \xi=i\sigma w^2,\qquad \sigma w'\ge x',\qquad \sigma\in\{-1,1\}.
$$

On any component interval of $\{s:w(s)\ne0\}$, the ratio $\chi=\xi/(iw^2)$ is locally absolutely continuous. Its derivative vanishes almost everywhere where $x'=0$ because $\gamma'=0$ there. On the other set it takes only the values $+1,-1$ almost everywhere by the displayed sign conditions, so its derivative also vanishes almost everywhere there: the derivative of an absolutely continuous function vanishes almost everywhere on each of its level sets. Hence $\chi$ is constant throughout the component. If $x'>0$ on a subset of positive measure, this constant is a sign $\sigma$, and $\sigma w'\ge x'\ge0$ almost everywhere throughout the interval, including the stationary set. If not, $w'=0$ almost everywhere there. Both cases contradict $w\ne0$ in the component and the zero values at its two endpoints. The latter include the original endpoints if the component reaches them. Finally $w\equiv0$ is also impossible by the displayed sign conditions, since $\int_0^1 x'(s)\,ds=v-u>0$. This proves the claimed nonattainment for every absolutely continuous curve, not merely the failure of the designated metric geodesic to minimize the Royden length.

## Historical scope and related work.
The 1995 formulation is in the open prize problems section of  ([Buzzard et al. (1995)](https://arxiv.org/abs/math/9509202v1)). The earlier exact statement in  ([Pang (1994)](https://doi.org/10.2140/pjm.1994.162.121); p. 124) allows $K=K(D)$ and attributes the conjecture to the 1991 chapter  ([Krantz (1991)](https://doi.org/10.1090/pspum/052.1/1128519)); the latter chapter's full text could not be inspected. Pang's Theorem 6.11 establishes a single-disc result under the stronger Kobayashi-simple Finsler hypotheses, and the convex-domain case is classical by Lempert  ([Lempert (1981)](https://www.numdam.org/item/BSMF_1981__109__427_0/)). Neither result asserts the finite realization property on general strongly pseudoconvex domains. Nikolov–Pflug explicitly record the domain-dependent fixed-chain question and attribute it to Krantz’s 1991 chapter ([2006 preprint, p. 3, Remark (iii) after Corollary 2](https://arxiv.org/pdf/math/0603020#page=3)). Their Corollary 2 gives the near-diagonal asymptotic ratio, not equality at finite separation; their infinitesimal decomposition theorem and results on derivatives of Lempert functions ([Nikolov–Pflug (2008)](https://arxiv.org/abs/0801.2892)) concern different assertions. Our example addresses exact attainment of the integrated distance, not bounds for approximate chains. The 1995 problem list attached a \$50 reward for proving the assertion.

## AI Usage
An OpenAI research agent derived the two-sheet construction, uniform approximate switches, Fourier rigidity and compactness argument, and checked the exact question and related literature. A further OpenAI research pass derived the Royden nonattainment consequence, and an independent reviewer checked its proof and the 2022–2024 formulations.
## AI Reviewers
An independent OpenAI mathematical reviewer checked the strong pseudoconvexity, disc inclusion, approximation, classification, strict nonattainment, source chronology and priority. The subsequent mathematical review checked infinitesimal extremal-disc attainment, the horizontal derivative obstruction, and the absolutely continuous curve argument with stationary sets. No formal verification is claimed.
