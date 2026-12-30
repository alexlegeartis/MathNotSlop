# The reverse convolution inequality for overlapping sets (1994)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Convexity of a nonnegative even decreasing kernel does not suffice for the reverse convolution inequality with overlapping sets proposed by Brock. On a fixed interval, the inequality holds for all measurable pairs precisely when the kernel is almost everywhere constant on the interval of positive distances or is nonintegrable at zero. An explicit piecewise-linear convex kernel gives a strict counterexample; a comparison of small central and endpoint holes proves the general characterization.

## The question

Let $I=[0,c]$ with $c>0$ and let $A,B\subset I$ be Lebesgue-measurable. For even nonnegative measurable $h$, nonincreasing on $(0,\infty)$, write

$$
E_h(A,B)=\int_A\int_B h(x-y)\,dy\,dx,\qquad
A^l=[0,|A|],\quad B^r=[c-|B|,c].
$$

Brock's [Theorem 1.1](https://www.heldermann-verlag.de/jca/jca01/jca01017.pdf#page=2) gives the reverse convolution inequality with the right rearranged interval shifted by $|A\cap B|$. Remark 1.2 gives a step-kernel counterexample to removing that shift in general. His ensuing open problem, equation (6) on p. 260, asks whether the unshifted inequality

$$
E_h(A,B)\ge E_h(A^l,B^r) \tag{1}
$$

holds for kernels “which are convex for positive $z$.” There is no disjointness assumption in this question.

## A convex counterexample

Take $c=1$, $h(t)=(1-|t|)_+$, and $L=[0,1/3]$, $M=[1/3,2/3]$, $R=[2/3,1]$. Set $A=B=L\cup R$. The kernel is convex on the positive half-line as the maximum of two affine functions. The rearrangements are $A^l=L\cup M$ and $B^r=M\cup R$, up to endpoints.

On $I\times I$, the energy is the product of measures minus the distance integral. The integral of $|x-y|$ on $J\times J$ for each of the three intervals of length $1/3$ is $1/81$. For distinct intervals it is the product of their lengths times their midpoint distance. Thus the contributions from $L\times M$, $M\times R$ and $L\times R$ are $1/27$, $1/27$ and $2/27$, respectively. Consequently,

$$
\int_{A\times B}|x-y|\,dx\,dy=\frac{14}{81},\qquad
\int_{A^l\times B^r}|x-y|\,dx\,dy=\frac{13}{81}.
$$

Both products of measures equal $4/9$. Hence $E_h(A,B)=22/81<23/81=E_h(A^l,B^r)$, refuting (1).

## Characterization of the kernels

**Theorem.** Fix $c>0$. Suppose $h:\mathbb R\to[0,\infty]$ is even, measurable, nonincreasing on $(0,\infty)$ and finite for positive arguments. Then (1) holds for all measurable $A,B\subset I$, with extended-real integrals, if and only if either $h$ is almost everywhere constant on $(0,c)$ or $\int_0^c h(t)\,dt=\infty$.

**Proof.** Suppose first that the integral is finite and $h$ is not almost everywhere constant. Define

$$
H(s)=\int_0^s h(t)\,dt,\qquad \Phi(x)=\int_I h(x-y)\,dy=H(x)+H(c-x).
$$

Both are continuous on $[0,c]$. The potential has $\Phi(0)=\Phi(c)$ and

$$
\Delta=\Phi(c/2)-\Phi(0)=\int_0^{c/2}h(t)\,dt-\int_{c/2}^c h(t)\,dt>0.
$$

If the difference were zero, the nonnegative function $h(t)-h(s)$ on $(0,c/2)\times(c/2,c)$ would have integral zero. Fubini would force almost-everywhere constancy on $(0,c)$, a contradiction.

For $0<\delta<c/2$, let $C_\delta$ be the central interval of length $\delta$, and let $L_\delta=[0,\delta]$ and $R_\delta=[c-\delta,c]$. Put $A_\delta=B_\delta=I\setminus C_\delta$. Their rearrangements are $I\setminus R_\delta$ and $I\setminus L_\delta$.

For measurable $U,V\subset I$ of measure $\delta$, absolute continuity of the integral gives uniformly

$$
E_h(U,V)\le\delta\sup_{\substack{S\subset[-c,c]\\|S|\le\delta}}\int_S h(t)\,dt=o(\delta).
$$

All integrals are finite, so inclusion and exclusion yield

$$
E_h(I\setminus U,I\setminus V)=E_h(I,I)-\int_U\Phi-\int_V\Phi+E_h(U,V).
$$

Applying this with $U=V=C_\delta$ and then with $U=R_\delta$, $V=L_\delta$, continuity of $\Phi$ gives

$$
E_h(A_\delta,B_\delta)-E_h(A_\delta^l,B_\delta^r)
=-2\delta\Delta+o(\delta)<0
$$

for sufficiently small $\delta$. This proves necessity.

If $h=h_0$ almost everywhere on $(0,c)$, Fubini gives $E_h(A,B)=h_0|A||B|$, so (1) is equality.

Finally suppose $\int_0^c h=\infty$. Since $h$ is finite and nonincreasing away from zero, the integral diverges on every $(0,\eta)$, $0<\eta<c$. If $|A\cap B|=0$, Brock's Theorem 1.1 gives (1), or one may apply it to $\min(h,M)$ and pass to the limit. Otherwise put $E=A\cap B$. Tonelli yields

$$
E_h(E,E)=\int_{\mathbb R}h(t)|E\cap(E+t)|\,dt.
$$

Continuity of translations in $L^1$ makes the overlap factor continuous at zero with value $|E|>0$. Hence it is bounded below by $|E|/2$ near zero. The integral diverges and $E_h(A,B)=\infty$, proving (1) in the extended-real sense. $\square$

The kernel $h(z)=|z|^{-2}$ cited in the source lies in the nonintegrable branch. All locally integrable convex kernels nonconstant on $(0,c)$ fail the universal inequality.

## Related work

The original step-kernel example and disjoint-set inequality are credited to [Brock (1994), Remark 1.2 and Theorem 1.1](https://doi.org/10.68381/jca01017). The disjoint inequality also appears in [Alberti–Bellettini (1998), Remark 5.3](https://pagine.dm.unipi.it/alberti/ricerca/1992-96/ab1-rdc.pdf#page=15) and [Alberti–Bouchitté–Seppecher (1998), Proposition 6.1](https://pagine.dm.unipi.it/alberti/ricerca/1997-99/abs2-rdc.pdf#page=20). The characterization is a strengthening of the one original overlapping-set question.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.
