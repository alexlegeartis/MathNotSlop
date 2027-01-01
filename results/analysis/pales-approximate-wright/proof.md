# Approximate Wright-convex decomposition (2001)

Note 600. First published 22 December 2026; revised 1 January 2027.

Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that the distance-dependent approximate Wright inequality in Zsolt Páles's 2001 question implies an additive, convex, bounded and Lipschitz decomposition on every open real interval, including unbounded intervals. The bounded summand can have uniform bound $2\delta$ and the Lipschitz summand Lipschitz constant $4\varepsilon$, as in the later companion Note 862. Mrowiec's stability theorem together with Ng's decomposition already gives the qualitative bounded-interval case. A single additive correction and a direct supremum argument give the uniform bounds without regularity assumptions on the original function.

At the eighth International Conference on Functional Equations and Inequalities (Złockie, 2001), Zsolt Páles asked in Problem 4 of the published 2002 report [4, p. 83] ([conference version](https://icfei.uken.krakow.pl/08ICFEI/report.pdf#page=21), p. 21) whether an approximate Wright inequality implies a decomposition into an additive, a convex, a bounded and a Lipschitz summand. In the sufficient direction he assumes $\|h\|_\infty\le\delta$ and $\operatorname{Lip}(\ell)\le\varepsilon$; the converse question asks for boundedness and the Lipschitz property, without prescribing the same constants. He explicitly credits Jacek Mrowiec for the case $\varepsilon=0$. Mrowiec's subsequent theorem [1], combined with Ng's exact Wright-convex decomposition [2], also implies the qualitative result on bounded open intervals, because the whole mixed defect there is bounded. The problem on arbitrary intervals calls for one global additive correction and uniform control of the two error terms.

**Theorem 1.** Let $I$ be an open real interval, $\varepsilon,\delta\ge0$, and $f:I\to\mathbb R$ satisfy
$$
\begin{aligned}
 f(tx+(1-t)y)&+f((1-t)x+ty)\\
 &\le f(x)+f(y)+4\delta+4\varepsilon t(1-t)|x-y|
\end{aligned}
\tag{1}
$$
for every $x,y\in I$ and $0\le t\le1$. There is an additive $A:\mathbb R\to\mathbb R$ such that $F=f-A|_I$ satisfies
$$
 F(tx+(1-t)y)\le tF(x)+(1-t)F(y)+4\delta+4\varepsilon t(1-t)|x-y|.
\tag{2}
$$
Moreover, there are a convex $g$, a bounded $h$ and a Lipschitz $\ell$ on $I$ such that
$$
 f=A|_I+g+h+\ell,\qquad
 |h(x)|\le2\delta\ (x\in I),\qquad \operatorname{Lip}(\ell)\le4\varepsilon.
$$

In particular the original estimate in Note 600, with $8\varepsilon$ in place of $4\varepsilon$ in (2), holds, as does the corresponding weaker Lipschitz bound $8\varepsilon$. The later companion [Note 862](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/pales-mixed-wright-stability/note.pdf) already gives the stronger coefficient and separate summand bounds. We give a direct supremum argument for them, not an optimality claim.

**Proof.** If $I$ is empty all assertions are vacuous, with $A=0$ and zero summands. Otherwise, on a nonempty bounded open subinterval $J=(a,b)\subset I$ the defect in (1) is at most $4\delta+\varepsilon(b-a)$, since $4t(1-t)\le1$. Mrowiec's stability theorem [1, Summary] applies on an open convex subset of $\mathbb R^N$ with constant defect $2c$, $c\ge0$. In dimension one, take $c=2\delta+\varepsilon(b-a)/2$. There exists an exactly Wright-convex function $w_J$ on $J$ with $|f-w_J|\le\theta c$ uniformly there, where $\theta\ge0$ depends only on the dimension. By Ng's decomposition [2, Corollary 5] (see also [6, p. 143]), $w_J=A_J|_J+g_J$, with $A_J$ additive on $\mathbb R$ and $g_J$ convex on $J$. Thus $f-A_J$ is bounded on every compact subinterval of $J$: it differs from $g_J$ by a uniformly bounded function, and a real convex function is continuous in the interior.

## One additive correction
Fix a bounded nonempty open interval $J_0\subset I$ and a nondegenerate compact interval $[c,d]\subset J_0$; set $A=A_{J_0}$. Given a compact subinterval $[a,b]\subset I$, choose a bounded open $J\subset I$ containing both $[c,d]$ and $[a,b]$, possible by openness and convexity of $I$. On $[c,d]$ the additive difference $D=A_J-A$ is bounded, say by $M$, because $f-A_J$ and $f-A$ are bounded there.

The boundedness of $D$ on the anchor interval transfers directly to $[a,b]$. Choose a positive integer $N$ with $N(d-c)>b-a$. For $x\in[a,b]$, put $s=(x-a)/N$. Then $c+s\in[c,d]$ and $D(s)=D(c+s)-D(c)$, so $|D(s)|\le2M$, whence
$$
 |D(x)|=|D(a)+ND(s)|\le |D(a)|+2NM.
$$
Since $f-A=(f-A_J)+D$, the residual $F=f-A|_I$ is bounded on every compact subinterval of $I$. It still satisfies (1): the two inner points sum to $x+y$, and $A$ is additive, not assumed real-linear.

## From two points to one
Fix $a<b$ in $I$, put $d_0=b-a>0$, $e=\varepsilon d_0$, and subtract the chord on this segment:
$$
 H(u)=F(a+ud_0)-(1-u)F(a)-uF(b),\qquad 0\le u\le1.
$$
The function $H$ is bounded and $H(0)=H(1)=0$. Applying (1) to the corresponding points, the chord terms cancel and $H$ satisfies the same inequality on $[0,1]$ with $\varepsilon$ replaced by $e$.

To estimate one value of $H$, fix $0<u<1$ and let $v\in[0,1]$ be arbitrary. If $u+v\le1$, apply the rescaled Wright inequality to the outer points $u+v,0$ with parameter $u/(u+v)$. The inner points are $u,v$ and the variable penalty is $4e\,uv/(u+v)$. The identity
$$
 u(1-u)(u+v)-uv=u^2(1-u-v)\ge0
$$
gives $uv/(u+v)\le u(1-u)$. If $u+v>1$, apply the inequality to $1,u+v-1$ with parameter $(1-v)/(2-u-v)$. These inner points are again $u,v$; the variable penalty is
$$
 4e\frac{(1-u)(1-v)}{2-u-v}\le 4eu(1-u)
$$
by the preceding identity applied to $1-u,1-v$. Both parameters belong to $[0,1]$ and the denominators are positive because $u$ is interior. Thus for every $v$ there is a $w\in[0,1]$, respectively $u+v$ or $u+v-1$, with
$$
 H(u)+H(v)\le H(w)+4\delta+4eu(1-u).
$$
The right-hand side is at most $S+4\delta+4eu(1-u)$, where $S=\sup_{v\in[0,1]}H(v)$ is finite. Taking the supremum of the left-hand side over $v$ and cancelling $S$ gives
$$
 H(u)\le4\delta+4eu(1-u).
$$
The endpoints follow from $H(0)=H(1)=0$ and $\delta\ge0$. This uses boundedness, not continuity or attainment of a maximum.

Returning to the segment gives (2) for distinct endpoints in either order (take the segment parameter $1-t$ when $x<y$, and $t$ when $y<x$). If $x=y$, it follows immediately from $\delta\ge0$.

Páles's characterization of ordinary $(\varepsilon',\delta')$-convexity [5, Corollary 4, pp. 251–252] now applies to $F$ on the open interval $I$ with $\varepsilon'=4\varepsilon$ and $\delta'=4\delta$. It gives $F=g+h+\ell$, where $g$ is convex, $\|h\|_\infty\le\delta'/2=2\delta$, and $\operatorname{Lip}(\ell)\le\varepsilon'=4\varepsilon$. Adding $A$ proves the announced decomposition. Both characterization and argument allow zero error parameters; no perturbation or regularity assumption on $f$ is needed.
□

## Scope and related work
The constant-error stability theorem already implies the qualitative bounded-interval result, although its uniform bound there depends on the interval length. Our proof gives the stated separate bounds with a single additive correction throughout an arbitrary open interval. The 2003 ordinary convexity result uses a one-point defect, not the original paired Wright inequality. Olbryś [3, §2, p. 1163] addresses a different Páles question (2004, Problem 22), involving two functions and a cross-increment inequality. The earlier Note 600 and its later refinement, Note 862, address the same 2001 question; no second historical answer or firstness is claimed.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/be041d1afab2745331df126c548e0930b8b8ece5/results/analysis/pales-approximate-wright/lean) verifies both the original and the stronger residual bounds and the additive, convex, bounded and Lipschitz decomposition, with three explicit established theorem inputs: Mrowiec's constant-defect stability theorem [1, Summary], Ng's exact Wright-convex decomposition [2, Corollary 5], verified also in [6, p. 143], and Páles's ordinary approximate convexity converse [5, Corollary 4]. These are typed premises, not new axioms. The domain is any open convex subset of $\mathbb R$, including the empty and unbounded cases; zero parameters are included. All nine modules were independently replayed and the six Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the additive-correction and rotation arguments, refined the proof and led the formalization; Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI review covered the sources, proof, typed inputs and exact Lean replay. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/pales-approximate-wright/note.pdf) used nested exhaustion and iterative rotations. We use one anchor interval and integer scaling, a direct penalty bound and a supremum instead of iteration. The stronger coefficient and summand bounds already occur in Note 862; this revision credits the companion and adds formal verification. The original qualitative conclusion and weaker estimate are unchanged.

## References

[1] Jacek Mrowiec. On the stability of Wright-convex functions. *Aequationes Mathematicae*, 65:158–164, 2003. [doi:10.1007/s000100300010](https://doi.org/10.1007/s000100300010)

[2] C. T. Ng. Functions generating Schur-convex sums. In Wolfgang Walter, editor, *General Inequalities 5*, volume 80 of International Series of Numerical Mathematics, pp. 433–438. Birkhäuser, 1987. [doi:10.1007/978-3-0348-7192-1_35](https://doi.org/10.1007/978-3-0348-7192-1_35)

[3] Andrzej Olbryś. Remarks on Wright-convex functions. *Aequationes Mathematicae*, 97(5–6):1157–1171, 2023. [doi:10.1007/s00010-023-01024-2](https://doi.org/10.1007/s00010-023-01024-2)

[4] Zsolt Páles. [On $(\varepsilon,\delta)$-Wright-convex functions](https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/5707/AF013--06--Report-of-Meeting.pdf?isAllowed=y&sequence=1). Report of the 8th International Conference on Functional Equations and Inequalities, Annales Academiae Paedagogicae Cracoviensis, Folia 13, Studia Mathematica II, p. 83, 2002.

[5] Zsolt Páles. On approximately convex functions. *Proceedings of the American Mathematical Society*, 131(1):243–252, 2003. [doi:10.1090/S0002-9939-02-06552-8](https://doi.org/10.1090/S0002-9939-02-06552-8)

[6] Zsolt Páles. An elementary proof for the decomposition theorem of Wright convex functions. *Annales Mathematicae Silesianae*, 34(1):142–150, 2020. [doi:10.2478/amsil-2020-0010](https://doi.org/10.2478/amsil-2020-0010)
