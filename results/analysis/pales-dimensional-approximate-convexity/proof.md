#### The question.

Páles asked at the 2002 General Inequalities conference (Páles 2003b, sec. 3.1, p. 16) whether, for an open convex $D\subset\mathbb R^n$, the inequality $$\tag{1}
 f(tu+(1-t)v)\le tf(u)+(1-t)f(v)
                +\varepsilon+\delta t(1-t)\|u-v\|
 \qquad(u,v\in D,\quad 0\le t\le1)$$ implies a decomposition $f=g+h+\ell$, where $g$ is convex, $\|h\|_\infty\le c_n\varepsilon$, and $\ell$ is $d_n\delta$-Lipschitz. Here $c_n,d_n$ depend only on dimension; the one-dimensional result is known (Páles 2003a). In 2009 Páles asked about the pure linear error even with domain-dependent Lipschitz constants (Páles 2009, Problem and Remark 2, p. 145), in the scalar setting (despite a domain-codomain typo).

> Does approximate convexity imply this decomposition in higher dimension? *Páles, General Inequalities 8, Section 3.1, p. 16 (2002); paraphrase.*



**Theorem 1**. *The answer is negative in every dimension $n\ge2$. The smooth function $f(x,y)=xy$ on the Euclidean strip $\mathbb R\times(0,1)$ satisfies (1) with $\varepsilon=0,\delta=1$, but has no decomposition as convex plus bounded plus Lipschitz, even without bounds on the last two summands.*





*Proof.* For $u=(x,y)$, $v=(x',y')$, the Jensen defect is $$f(tu+(1-t)v)-tf(u)-(1-t)f(v)
 =-t(1-t)(x-x')(y-y')
 \le t(1-t)\|u-v\|_2.$$ Suppose $f=g+h+\ell$ were a decomposition as stated. For each fixed $y$, $g(x,y)$ grows at most linearly for $x\ge0$, by boundedness of $h$ and global Lipschitz continuity of $\ell$. By convexity the chord slopes from $(0,y)$ are nondecreasing. Thus $L(y)=\lim_{x\to+\infty}g(x,y)/x$ exists and is finite.

Given $y,y'\in(0,1)$, choose $0<\theta<1$ small enough that $y''=(y-\theta y')/(1-\theta)$ lies in $(0,1)$. Convexity at $(x,y)=\theta(x/\theta,y')+(1-\theta)(0,y'')$, followed by division by $x$ and a limit, gives $L(y)\le L(y')$. Exchange the two heights to see $L(y)=L(y')$. But at a common horizontal coordinate $x$, $$\big|g(x,y)-g(x,y')-x(y-y')\big|
 \le 2\|h\|_\infty+\operatorname{Lip}(\ell)\,|y-y'|.$$ Hence $L(y)-L(y')=y-y'$, a contradiction for distinct heights. For $n>2$ take the product strip with $\mathbb R^{n-2}$, leave $f$ unchanged in the extra variables, and restrict a putative decomposition to the original two-dimensional slice. ◻



#### Bounded rectangles.

Even when $D$ is required to be bounded, there are no dimension-only constants. More precisely, on $D_R=(-R,R)\times(-1,1)$, $R>0$, the same $f$ satisfies (1) with $\varepsilon=0,\delta=2$. Any convex-plus-$L$-Lipschitz decomposition must have $2L^2+3L\ge R$, and a decomposition exists with $L\le\sqrt{2R}$.

To prove the lower bound write $\phi(x)=\ell(x,0)$. For horizontal step $w>0$, convexity at the midpoint of $(x+w,-d)$ and $(x-w,d)$, $0<d<1$, and the transverse Lipschitz bound give $$2\phi(x)-\phi(x+w)-\phi(x-w)\ \ge\ 2d(w-L).$$ Here $L>0$, since $xy$ is not convex on this rectangle. Put $w=2L$, let $d\uparrow1$, and take the grid points $jw$ for $|j|\le m=\lceil R/w\rceil-1$. If $m\ge1$, each of the $2m-1$ interior grid points forces the next increment of $\phi$ to drop by at least $2L$. The first and last increments lie in $[-Lw,Lw]$, so $2m-1\le w$. Since $R\le(m+1)w$, we have $R\le2L^2+3L$. If $m=0$ then $R\le w$ and the same bound holds. For the upper bound take $g=xy+x^2/(2\sqrt R)+\sqrt R\,y^2/2$, whose Hessian is positive semidefinite; the gradient norm of $f-g$ is bounded by $\sqrt{2R}$. This addresses uniform constants on bounded sets, not the domain-dependent question on each bounded set.

# Related Work

Hyers–Ulam (Hyers and Ulam 1952) treats constant error, not the distance-dependent Lipschitz correction. Páles’s 2001 Wright-decomposition question uses a different two-inner-point inequality and is not refuted here.

The later companion, [Note 856](https://mathnotslop.github.io/notes/pales-lipschitz-convex-perturbation-strip/), gives the same strip counterexample and refines the bounded-rectangle estimate: the leading constant is 1 in the $\ell^1$ metric.

# AI Usage

OpenAI Dot found the bilinear strip counterexample and its recession-slope proof. A separate geometry research pass supplied the bounded-rectangle estimates.

# AI Reviewers

An independent OpenAI Dot review checked the exact 2002 and 2009 hypotheses and the unrestricted-strip argument; the rectangle estimates were checked separately against the midpoint and Lipschitz inequalities.





Hyers, Donald H., and Stanislaw M. Ulam. 1952. “Approximately Convex Functions.” *Proceedings of the American Mathematical Society* 3: 821–28.





Páles, Zsolt. 2003a. “On Approximately Convex Functions.” *Proceedings of the American Mathematical Society* 131 (1): 243–52.





———. 2003b. “Problem on Higher-Dimensional Approximate Convexity.” Section 3.1 in the Report of the General Inequalities 8 Conference, Noszvaj, September 15–21, 2002; Journal of Inequalities in Pure and Applied Mathematics, 4(3), Article 49, 2003. <https://www.researchgate.net/publication/237387858_REPORT_OF_THE_GENERAL_INEQUALITIES_8_CONFERENCE_SEPTEMBER_15-21_2002_NOSZVAJ_HUNGARY>.





———. 2009. “Problem and Remark 2.” Report of the 13th International Conference on Functional Equations and Inequalities, Annales Universitatis Paedagogicae Cracoviensis, Folia 70, Studia Mathematica VIII, pp. 144–145. <https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/9191/AF070--Studia-Mathematica-VIII.pdf?isAllowed=y&sequence=1#page=147>.




