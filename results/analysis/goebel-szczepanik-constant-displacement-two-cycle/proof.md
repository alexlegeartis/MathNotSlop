# Constant positive displacement with a genuine two-cycle (2002)

Alexey Kravatskiy

Research led by OpenAI Dot
29 December 2026

## Abstract

A bounded closed convex subset of a Banach space admits a Lipschitz self-map of constant positive displacement with a point of period two. Moreover, every prescribed minimal two-step displacement ratio in $[0,1]$ is realized by a map of Lipschitz constant at most $6$. This answers the linked minimal-rotation questions of Goebel and Szczepanik. The construction interpolates between their function-composition map and a scalar map on a cylinder. It does not construct an involution.

## The question

Let $C$ be a nonempty bounded closed convex subset of a Banach space, and let $T:C\to C$ be Lipschitz with constant positive displacement: there exists $d>0$ such that $\|Tx-x\|=d$ for every $x\in C$. Goebel and Szczepanik [1, pp. 136–137] define

$$a_-(T)=\inf_{x\in C}\frac{\|T^2x-x\|}{d},\qquad a_+(T)=\sup_{x\in C}\frac{\|T^2x-x\|}{d}.$$

Write $\chi(a)$ for the infimum of the Lipschitz constants of such maps, over all admissible choices of Banach space and set $C$, subject to $a_-(T)=a$. As usual, the infimum of the empty set is $+\infty$.

Their Problems 3 and 4 (p. 139) include the questions:

> Is $\chi(a)<\infty$ on $[0,1]$? Is $\chi(0)<\infty$?

We answer both minimal-rotation questions, but not the analogous question involving $a_+$.

**Theorem.** There is a single nonempty bounded closed convex subset $C$ of a Banach space, and a family of self-maps $T_s:C\to C$, $0\le s\le1$, such that each $T_s$ is $6$-Lipschitz and has constant displacement $1$. The numbers $a_-(T_s)$ realize every value in $[0,3/2]$. Moreover, $T_1$ has a point of period two. In particular,

$$\chi(a)\le6\qquad(0\le a\le1).$$

## Proof

Let

$$K=\{f\in C([0,1],\mathbb R): f(0)=0,\ f(1)=1,\ 0\le f\le1\}.$$

Equip the Banach space $X=C([0,1],\mathbb R)\times\mathbb R$ with the norm

$$\|(f,t)\|=\max\{2\|f\|_\infty,|t|\}$$

and take $C=K\times[-1,1]$. It is nonempty, bounded, closed, and convex.

For $u\in[0,1]$ let $\alpha(u)=\min(2u,1)$, and define the map $F:K\to K$ by $F(f)=\alpha\circ f$. This is the component already used by Goebel and Kaczor [2, Example 1] and Goebel and Szczepanik [1, pp. 138–139]. It is $2$-Lipschitz in the function norm. Each $f\in K$ takes all values of $[0,1]$, so

$$2\|F(f)-f\|_\infty=2\max_{0\le u\le1}|\min(2u,1)-u|=1,\tag{1}$$

$$2\|F^2(f)-f\|_\infty=2\max_{0\le u\le1}|\min(4u,1)-u|=\frac32.\tag{2}$$

We modify the product map by introducing a scalar coordinate. For $-1\le t\le1$ let

$$\begin{aligned}
c(t)&=\max(-1,\min(1,4t)), & h(t)&=t-c(t),\\
\eta(t)&=\max(0,\min(1,4|t|-1)).
\end{aligned}$$

The continuous piecewise-linear map $h$ takes values in $[-3/4,3/4]$, is $3$-Lipschitz, and satisfies $|h(t)-t|=\min(4|t|,1)$. The function $\eta$ is $4$-Lipschitz, equals zero for $|t|\le1/4$, and equals one for $|t|\ge1/2$. For $s\in[0,1]$ set

$$\lambda_s(t)=1-s\eta(t),\qquad
T_s(f,t)=\bigl((1-\lambda_s(t))f+\lambda_s(t)F(f),\,h(t)\bigr).$$

Since $0\le\lambda_s(t)\le1$, convexity of $K$ shows that $T_s$ maps $C$ into itself.

### Constant displacement

The idea is to reduce the displacement of the function coordinate only where the scalar coordinate already moves by one. By (1),

$$\|T_s(f,t)-(f,t)\|
=\max\{\lambda_s(t),\,\min(4|t|,1)\}=1.$$

Indeed, if $|t|\le1/4$ the first entry is one, and if $|t|\ge1/4$ the second is one.

### Uniform Lipschitz bound

For $(f,t),(g,u)\in C$ let $D=\max\{2\|f-g\|_\infty,|t-u|\}$. Denote the function component of $T_s(f,t)$ by $G_s(f,t)$. With $t$ fixed, its difference satisfies

$$2\|G_s(f,t)-G_s(g,t)\|_\infty\le(1+\lambda_s(t))\,2\|f-g\|_\infty\le2D.$$

With $g$ fixed, varying the scalar input and using (1) gives

$$\begin{aligned}
2\|G_s(g,t)-G_s(g,u)\|_\infty&=|\lambda_s(t)-\lambda_s(u)|\,2\|F(g)-g\|_\infty\\
&\le4D.
\end{aligned}$$

The triangle inequality bounds the function component by $6D$, while $|h(t)-h(u)|\le3D$. Thus $\|T_s(f,t)-T_s(g,u)\|\le6D$.

### Two-cycle and the intermediate values

When $s=1$ the coefficient $\lambda_1(t)$ is zero at $t=\pm1/2$, and $h(\pm1/2)=\mp1/2$. Consequently for every $f\in K$,

$$T_1(f,1/2)=(f,-1/2),\qquad T_1(f,-1/2)=(f,1/2).$$

This is a genuine two-cycle and gives $a_-(T_1)=0$.

When $s=0$, the function component is always $F$. By (2), the two-step displacement is at least $3/2$, and equals $3/2$ whenever $t=0$ since $h(0)=0$. Hence $a_-(T_0)=3/2$. For any $s,r\in[0,1]$ the displacement identity (1) furthermore yields

$$\sup_{z\in C}\|T_s(z)-T_r(z)\|\le|s-r|.$$

Composing the maps and applying their uniform Lipschitz bound gives

$$\sup_{z\in C}\|T_s^2(z)-T_r^2(z)\|\le7|s-r|.$$

In particular $|a_-(T_s)-a_-(T_r)|\le7|s-r|$, because the denominator in $a_-$ is one for all these maps and the infima differ by at most the uniform difference of their integrands. By the intermediate value theorem the function $s\mapsto a_-(T_s)$ takes all the values in $[0,3/2]$. This proves the theorem.

## Related Work

Positive minimal displacement on noncompact bounded closed convex sets was established by Lin and Sternfeld [3]. Goebel and Kaczor [2, Example 1] give the function-composition map used in the proof, and Goebel and Szczepanik [1, pp. 138–139] repeat it to bound $\chi(a)\le1/(a-1)$ for $1<a<2$. The new step is the scalar-coordinate interpolation that realizes zero and every intermediate minimal two-step ratio. The part of our interval above one overlaps the known finite range. The lower bound $\chi(a)\ge4/(a+2)$ in their Eq. (6) gives $\chi(0)\ge2$.

The 2010 survey by Casini and Goebel [4, Example 8] uses the function-composition example for the minimal-displacement problem. Global rotative maps, including fixed-point-free involutions, are distinct objects considered in [5–7]; in particular, our map $T_1$ does not satisfy $T_1^2=I$, since its two-step displacement at $t=0$ is $3/2$. We do not settle the $a_+$ clause of Problem 3 or Problem 5, nor claim that the bound $6$ is sharp. Barroso and Ferreira [8] study fixed-point-free maps with zero minimal displacement on unit balls, another distinct question. The construction here requires the freedom to choose $C$ and the Banach space.

## AI Usage

OpenAI Dot developed the construction and proof, checked the original problem and related literature, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the mathematical construction and estimates, the exact historical statement, scoped priority, and exposition. No formal verification is claimed.

## References

1. Kazimierz Goebel and Mariusz Szczepanik. [A problem concerning mappings with constant displacement](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1298-16.pdf). *RIMS Kôkyûroku* 1298 (2002), 135–140.
2. Kazimierz Goebel and Wiesława Kaczor. [Remarks on failure of Schauder's theorem in noncompact settings](https://bc.umcs.pl/Content/30473/PDF/czas4050_51_2_1997_8.pdf). *Annales Universitatis Mariae Curie-Skłodowska, Sectio A* 51.2 (1997), 99–108.
3. Pei-Kee Lin and Yaki Sternfeld. Convex sets with the Lipschitz fixed point property are compact. *Proceedings of the American Mathematical Society* 93 (1985), 633–639. [doi:10.1090/S0002-9939-1985-0776193-5](https://doi.org/10.1090/S0002-9939-1985-0776193-5).
4. Emanuele Casini and Kazimierz Goebel. Why and how much Brouwer's fixed point theorem fails in noncompact setting? *Milan Journal of Mathematics* 78 (2010), 371–394. [doi:10.1007/s00032-010-0135-2](https://doi.org/10.1007/s00032-010-0135-2).
5. Kazimierz Goebel and Wataru Takahashi. [A note on mappings with nonexpansive square](https://bc.umcs.pl/Content/22083/PDF/czas4050_58_2004_6.pdf). *Annales Universitatis Mariae Curie-Skłodowska, Sectio A* 58 (2004), 59–67.
6. Jarosław Górnicki. [Another proof of the existence of fixed points of rotative nonexpansive mappings](https://dlibra.umcs.lublin.pl/Content/22066/PDF/czas4050_59_2005_3.pdf). *Annales Universitatis Mariae Curie-Skłodowska, Sectio A* 59 (2005), 19–26.
7. Jarosław Górnicki. Fixed point theorems for Kannan type mappings. *Journal of Fixed Point Theory and Applications* 19 (2017), 2145–2152. [doi:10.1007/s11784-017-0402-8](https://doi.org/10.1007/s11784-017-0402-8).
8. C. S. Barroso and V. Ferreira. Retraction methods and fixed point free maps on unit balls. *Journal of Fixed Point Theory and Applications* 28 (2026). [doi:10.1007/s11784-026-01310-x](https://doi.org/10.1007/s11784-026-01310-x).
