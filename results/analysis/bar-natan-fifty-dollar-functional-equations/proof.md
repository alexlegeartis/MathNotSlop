# Elementary solutions of Bar-Natan's two coupled equations (2011)

Alexey Kravatskiy · [Paper](note.pdf) · [Lean verification](lean/README.md)

## The printed problem

In August 2011 Dror Bar-Natan [offered \$50 for the first closed-form solution](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf#page=1) of a coupled system.

> “For unknown functions $f_{12}(x,y)$ and $f_{21}(x,y)$, solve the equations”
>
> [Bar-Natan, *Fifty Dollars Bounty*, p. 2, The Equations](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf#page=2)

Write $a=f_{12}(x,y)$, $b=f_{21}(x,y)$ and $h^*(x,y)=h(y,x)$. The source's $g_{12},g_{21}$ are $b^*,a^*$, respectively. Put

$$
s=x+y,\qquad t=(x-y)/2,\qquad u=xa+yb,\qquad v=u^*=ya^*+xb^*.
$$

In this notation the printed equations are

$$
\frac{e^{-s-u}[(-y+e^u s)a+yb]}{su}
=\frac{e^{-s}(e^x-1)}{x(e^s-1)}, \tag{1}
$$

$$
\frac{e^{-x-u}[xy(a-b)+e^u ysb+e^{s/2}xu]}{su}
=\frac{e^{-v}xb^*+ya^*}{v}. \tag{2}
$$

The exponential on the right of (2) multiplies only $xb^*$. We seek real-analytic pairs on $\mathbb R^2$ satisfying each equation wherever its own denominators are nonzero. We exclude $u\equiv0$, which would leave both equations undefined everywhere. The common domain $xysuv\ne0$ of the equations and their transposes is then dense by the analytic identity theorem.

**An elementary answer.** Set $B(w)=(e^w-1)/w$ with $B(0)=1$, $L=\log B$, $A=B(x)/B(s)$. Take

$$
a_0=\frac{A-B(t)}{sB(L(t))},\qquad
b_0=a_0-\frac{A-1}{y B(L(t))}. \tag{3}
$$

The removable values are given below. This pair has the constants $(-1/4,1/4)$ from the perturbative hint. The August 25 message separately asks about uniqueness and $b=1/2+a^*$. Both fail for (1)–(2), even with those constants.

## A single cancellation

Put $N=e^{-u}+saB(-u)$. Since $uB(-u)=1-e^{-u}$, also $N=1+y(a-b)B(-u)$. Multiplying (1) by $se^s$ gives $N=A$.

Multiply (2) by $s$. Using $sb=u-x(a-b)$ on the left and $xb^*=v-ya^*$ on the right gives

$$
e^{-x}(s-xN)+x e^{-u-t}=y N^*+x e^{-v}.
$$

Split $e^s-1=(e^x-1)+e^x(e^y-1)$. Equivalently,

$$
xA+e^x y A^*=s. \tag{4}
$$

Thus $e^{-x}(s-xN)=yN^*$. On the common domain the remaining terms give $u+t=v$ by injectivity of the exponential. By continuity we have everywhere

$$
N=A,\qquad v=u+t. \tag{5}
$$

Conversely (5) gives each printed equation on its own domain by the same algebra, including $x=0$ in (2).

**Theorem 1.** Solutions correspond bijectively to symmetric real-analytic functions $k$ on $\mathbb R^2$. With removable values understood, the formulas are

$$
u=-L(t)+sk,\qquad
a=\frac{A-e^{-u}}{sB(-u)},\qquad
b=a-\frac{A-1}{yB(-u)}. \tag{6}
$$

**Proof.** Since $B(-t)=e^{-t}B(t)>0$, we have $L(-t)=L(t)-t$. Thus $u+L(t)$ is symmetric. On $s=0$ we have $e^{-u}=B(x)$ by $N=A$, and $t=x$. Hence $u+L(t)$ vanishes there. Dividing by $s$ gives the unique symmetric analytic $k$. The two forms of $N$ give the formulas for $a,b$.

Conversely, take any such $k$. The numerator $A-e^{-u}$ vanishes on $s=0$ and $A-1$ vanishes on $y=0$. Taylor expansion in $(x,s)$ or $(x,y)$ makes both divisions analytic. The remaining denominator $B(-u)$ is positive, and

$$
(xa+yb)B(-u)=(A-e^{-u})-(A-1)=uB(-u).
$$

Hence $xa+yb=u$, and (5) follows. The value $u(x,-x)=-L(x)$ rules out $u\equiv0$. This proves both directions.

## Removable values and counterexamples

The choice $k=0$ gives (3). Write $C=(A-1)/y$. Differentiating the two numerators with $x$ fixed gives

$$
C(x,0)=-\frac{B'(x)}{B(x)},\qquad
\left.\frac{A-B(t)}s\right|_{s=0}=\frac{B'(x)-B(x)}2.
$$

Here $B'(0)=1/2$ and $B'(w)=(e^w-B(w))/w$ for $w\ne0$. Thus the answer uses only elementary operations even on the two lines.

On the diagonal $a+b=2k$ by continuity, and $a-b=-1/2$ at the origin. All choices $k=\eta s$ for real $\eta$ give the stated constants. They are distinct by Theorem 1.

For $k=0$, take $x=y=2$. Then $u=0$ and

$$
b_0(2,2)-a_0(2,2)=\tfrac12(1-A(2,2))<\tfrac12
$$

because $A>0$. Although the printed fractions are singular there, the analytic discrepancy $b_0-1/2-a_0^*$ is now known to be nonzero as a function. By the identity theorem it is nonzero on a dense open set. Its intersection with the common domain is still dense, giving ordinary counterexamples arbitrarily near the origin.

## What the extra symmetry selects

**Theorem 2.** Exactly one solution satisfies $b=1/2+a^*$. Among solutions this is equivalent to both $a+1/4$ and $b-1/4$ being odd under simultaneous negation.

**Proof.** Put $P(w)=1/B(-w)$ and $d=a-b=C P(u)$. The transpose rule gives

$$
s(b-a^*-\tfrac12)=-x(d+d^*+1).
$$

By continuity, exchange is equivalent to $d+d^*=-1$, or

$$
G_{x,y}(u)=-C P(u)-C^* P(u+t)=1. \tag{7}
$$

Since $B(w)=\int_0^1 e^{rw}\,dr$, we have $B'>0$. Thus $C<0$ even on $y=0$, and $P'>0$. As $w$ runs from $-\infty$ to $+\infty$, $P(w)$ increases from $0$ to $+\infty$. Hence (7) has exactly one real root with positive derivative of $G_{x,y}$. The implicit function theorem makes the root $u$ analytic.

Swapping $x,y$ sends the root to $u+t$ by uniqueness. On $y=-x$ the elementary pair already has $d+d^*=-1$, since there $u=xd$ and $v=-xd^*=u+x$ for that pair. Continuity covers $x=0$. Thus the root has the required boundary value $-L(x)$. As in Theorem 1, $k=(u+L(t))/s$ reconstructs the unique pair.

Finally (4) with the variables swapped gives $C(-x,-y)=C^*(x,y)$, using $A(-x,-y)=e^y A(x,y)$. Hence $G_{-x,-y}=G_{y,x}$. Under exchange, uniqueness gives $u(-x,-y)=v$. Under the stated oddness, substitution gives $u(-x,-y)=u+t=v$. Either way $d(-x,-y)=d^*$. Solving for $a,b$ and extending by continuity gives

$$
a(-x,-y)=-b^*,\qquad b(-x,-y)=-a^*.
$$

Now either symmetry implies the other.

## Related Work

Bar-Natan gives a solution of (1) alone and a degree-ten perturbative hint on [p. 2 of the bounty](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf#page=2). His [August 24 calculation, p. 1](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/Attempt%20on%20the%20V%20Equations,%20110824.pdf#page=1) solves a transformed first equation for a difference at fixed sum. The [August 31](https://drorbn.net/bbs/shots/Chu-110831-165023.jpg) and [September 1](https://drorbn.net/bbs/shots/Chu-110901-173210.jpg) blackboards explicitly impose exchange and exhibit a scalar reduction. The [September 1 notebook, pp. 1–2](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/110901%20Calculator.pdf#page=1) also explores the diagonal and exponential equations. Here (4) cancels the common terms **before** imposing exchange. This reveals the free function in the printed problem.

We found no matching parametrization in searches of arXiv, Hexagon and GitHub for work since 2025. This cannot establish priority. Theorem 2 explains the constants and parity in the hint. We give no elementary formula for that branch and make no claim about the [larger V system](https://www.drorbn.net/AcademicPensieve/2012-12/nb/All%20V%20Equations.pdf). The [original offer](https://drorbn.net/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf#page=1) allowed changes after simplification. Eligibility and payment are unconfirmed.

## Lean verification

The [elementary solution](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan.lean#L9), [classification](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Family.lean#L147), [uniqueness with exchange](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Exchange.lean#L84) and [equivalence of the two symmetries](https://github.com/alexlegeartis/MathNotSlop/blob/5a16a37b8bc5c264e0e90cdd0dc6eefabf3426e8/results/analysis/bar-natan-fifty-dollar-functional-equations/lean/BarNatan/Parity.lean#L70) are proved in Lean 4.29.0 on the real plane. See the [declaration guide and replay commands](lean/README.md). The proof does not check the individual series coefficients in the notebook.

**Complex germs (outside Lean).** The proof of Theorem 1 also works for holomorphic germs at the origin with $u\not\equiv0$. Indeed, $B$ is nonzero near zero, so choose $L(0)=0$. Both $u+t$ and $v$ vanish at the origin, where the exponential is locally injective. The same cancellation and Taylor divisions therefore apply.

## AI Usage

OpenAI Dot developed the original argument. OpenAI Codex revised the proof, checked the sources and wrote the Lean formalization for this [SLOP](https://mathnotslop.github.io/overview/) note.

## AI Reviewers

A separate OpenAI Dot review examined the original transcription, cancellation, divisibility and counterexamples.
