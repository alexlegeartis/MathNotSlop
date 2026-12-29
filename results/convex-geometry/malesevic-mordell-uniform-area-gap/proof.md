# A uniform positive area gap for the Erdős–Mordell region (2013/2014)

Alexey Kravatskiy

## Original question

For a nondegenerate Euclidean triangle $T=ABC$, write $a=|BC|,\ b=|CA|,\ c=|AB|$, and let $L_a,L_b,L_c$ be the full lines containing its sides. Define


$$
F(P)=|P-A|+|P-B|+|P-C|-2\sum_{i=a,b,c}d(P,L_i),
$$


where $d$ is ordinary nonnegative perpendicular distance. The classical Erdős–Mordell inequality implies $F(P)\ge0$ in the triangle, with equality in the interior only at the equilateral center. Malešević, Petrović, Obradović and Popkonstantinović [define the extension $E'$](https://files.ele-math.com/articles/mia-17-22.pdf#page=10) containing the triangle, bounded by the curve $F=0$. [Their 2014 question, p.280](https://files.ele-math.com/articles/mia-17-22.pdf#page=12), also [explicitly recorded in 2013, §III](https://arxiv.org/pdf/1309.7927v1#page=2), asks whether a universal positive $\varepsilon$ exists such that $|E'|>(1+\varepsilon)|T|$ for every triangle. They separately conjecture that the sharp value is attained by the equilateral triangle.

## Theorem

For every nondegenerate Euclidean triangle,


$$
|E'|>\left(1+\frac{2\pi(2-\sqrt3)^2}{49\sqrt3}\right)|T|.
$$



### Proof

Relabel so that $a$ is a longest side. Set $B=(-a/2,0)$, $C=(a/2,0)$, $A=(u,h)$, $h>0$. Since $b,c\le a$,


$$
b^2+c^2=2u^2+2h^2+a^2/2\le2a^2,
 \qquad h\le\sqrt3\,a/2.
$$


In particular $|T|=ah/2\le\sqrt3\,a^2/4$. The triangle inequality applied to the vectors $(u+a/2,h)$ and $(a/2-u,h)$ yields $b+c\ge\sqrt{a^2+4h^2}$, whether or not the altitude foot lies on the side segment. The only nonzero distance from $A$ to a side line is $h$. As $\sqrt{a^2+4h^2}-2h$ decreases in $h\ge0$,


$$
F(A)=b+c-2h\ge(2-\sqrt3)a>0.
$$



For $r=|P-A|$, the reverse triangle inequality gives


$$
|P-A|+|P-B|+|P-C|\ge b+c-r.
$$


Distance to a closed line is 1-Lipschitz, so the sum of the three line distances is at most $h+3r$. Therefore $F(P)\ge F(A)-7r$. The open disk $D$ centered at $A$ with radius $\rho=(2-\sqrt3)a/7$ is contained in $F>0$.

Let $U$ be the connected component of $F>0$ containing the interior of $T$, with its center removed when it is equilateral. This possibly punctured interior is path connected, and $T\setminus U$ has area zero. By the definition of the extended region containing the triangle, $U\subseteq E'$. The disk $D$ meets the triangle's interior arbitrarily close to $A$ and is connected, so $D\subseteq U$. Since $\angle A<\pi$, the part of $D$ lying in the triangle is contained in a sector of angle less than $\pi$. Hence $|D\setminus T|>\pi\rho^2/2$, and


$$
|E'|\ge |U|\ge |T|+|D\setminus T|
 >|T|+\frac{\pi(2-\sqrt3)^2a^2}{98}
 \ge\left(1+\frac{2\pi(2-\sqrt3)^2}{49\sqrt3}\right)|T|.
$$


This lower bound remains valid for an unbounded component, whether its area is finite or infinite. $\square$

## Scope and earlier work

Banjac et al. [2013, §III–V](https://arxiv.org/pdf/1309.7927v1) computed the equilateral gap numerically as about 0.8140420779 and tested the sharp conjecture over a finite collection of triangles. That numerical work is credited; it does not prove a rigorous uniform positive bound over all triangle shapes. The related [He, 2026](https://worldresearchstate.com/research/papers/WRS-P006786/v/1/) concerns strictly interior pointwise ratio bounds, according to its indexed source-linked statements; its full text could not be independently inspected. The estimate here answers the standalone existence question and does not settle the separate sharp equilateral conjecture.

## AI Usage
OpenAI Dot developed the area argument and prepared the exposition.

## AI Reviewers
A different OpenAI Dot research agent independently checked the original question, complete proof and scoped priority. No formal verification or human review is claimed.
