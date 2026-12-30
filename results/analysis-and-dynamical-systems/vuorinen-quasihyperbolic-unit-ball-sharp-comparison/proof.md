# Sharp quasihyperbolic distance bounds in the unit ball (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

For the quasihyperbolic metric on the Euclidean unit ball in dimension at least two, the exact range at fixed distance ratio $t>0$ is $[\log(1+2t),2\operatorname{arsinh}t)$. This refutes Vuorinen's Problem 6.3 at every positive ratio.

## Original question

Matti Vuorinen, *Geometry of Metrics*, Journal of Analysis 18 (2010), 399–424; [arXiv:1101.4293v1, p. 21](https://arxiv.org/pdf/1101.4293v1#page=21), [v2, p. 20](https://arxiv.org/pdf/1101.4293v2#page=20), asks whether the quasihyperbolic distance in the unit ball is bounded above by $2\log(1+t)$, where $t=|x-y|/(2\min(d(x),d(y)))$ and $d(x)=1-|x|$. The quasihyperbolic metric has line density $1/d$. The familiar lower $j$ bound, radial equality and antipodal cases are known.

## Theorem

For every $n\ge2$ and $t>0$, the exact range of $k_B(x,y)$ among pairs with prescribed ratio $|x-y|/(2\min(d(x),d(y)))=t$ is

$$
[\log(1+2t),2\operatorname{arsinh}t).
$$

## Proof

For fixed distinct points put $L=|x-y|$, $R=\max(|x|,|y|)$, $d=1-R$ and $a=(1+R)/2$. The classical hyperbolic formula gives

$$
\rho_B(x,y)=2\operatorname{arsinh}\frac{L}{\sqrt{(1-|x|^2)(1-|y|^2)}}\le 2\operatorname{arsinh}(t/a).
$$

Klén–Vuorinen–Zhang (2011/2014, Lemma 2.9 and (2.10) in v1) give $k_B\le a\rho_B$. Hyperbolically convex centered balls contain the hyperbolic geodesic between $x,y$; the density ratio is at most $a$ there. Strict concavity of $\operatorname{arsinh}$ implies $k_B\le 2a\operatorname{arsinh}(t/a)<2\operatorname{arsinh}t$.

Fix $t>0$ and $0<d<1/(1+t)$. Let $R=1-d$, $r=\sqrt{R^2-t^2d^2}$ and $x_d=(r,td,0,\ldots,0)$, $y_d=(r,-td,0,\ldots,0)$. Their norms equal $R$, and their ratio equals $t$. The tangent half-space $H=\{z_1<1\}$ contains the unit ball. Thus

$$
k_B(x_d,y_d)\ge k_H(x_d,y_d)=2\operatorname{arsinh}\frac{td}{1-r}.
$$

Since $(1-r)/d=1+t^2d/(R+r)\to1$ as $d\downarrow0$, the upper bound is sharp but not attained. Moreover $\operatorname{arsinh}t>\log(1+t)$ for every $t>0$.

For a concrete pair take $x=(3/4,1/16,0,\ldots)$ and $y=(3/4,-1/16,0,\ldots)$. The half-space bound is $2\log((1+\sqrt{17})/4)$ and the proposed bound is $2\log(1+1/(16-\sqrt{145}))$. The exact strict comparison follows from $\sqrt{17}>41/10$, $\sqrt{145}<121/10$ and $(1+\sqrt{17})/4>51/40>49/39>1+1/(16-\sqrt{145})$.

The lower endpoint follows from $k_B\ge j_B=\log(1+2t)$: along an arc-length parametrized curve from the point with smaller boundary distance $d$, the boundary distance is at most $d+s$ and its length at least $L$. The integral of $(d+s)^{-1}$ up to $L$ yields the bound. Equality occurs at the radial pair $(0,R_0e_1)$ with $R_0=2t/(1+2t)$. To obtain all intermediate values keep $y=R_0e_1$ and put

$$
x(\theta)=y+R_0(-\cos\theta\,e_1+\sin\theta\,e_2),\quad 0\le\theta\le\pi/3.
$$

Here $|x-y|=R_0$, $|x|\le R_0$ and the ratio remains fixed. At $\theta=\pi/3$ the pair has equal radii $R_0$ and chord $R_0$; after common rotation it matches the sharpness family at $d_0=1/(1+2t)$. Continue by decreasing $d$ to zero. Continuity of $k_B$ in the interior follows from short segments bounded away from the boundary and the triangle inequality. The intermediate value theorem along the two paths now yields every value in the half-open interval.

## Uniform ball inclusion

For all $r>0$ and every center,

$$
B_j(x,\log(1+2\sinh(r/2)))\subset B_k(x,r)\subset B_j(x,r).
$$

The inner radius cannot be increased uniformly because a larger radius permits a fixed ratio $t>\sinh(r/2)$, and the sharpness family has $k_B>r$ eventually. Radial equality shows the outer radius cannot be decreased uniformly. This is not a claim of sharpness for each prescribed center.

If $n=1$ is permitted, the original bound holds. For same-side points $k=j\le m$; for opposite-side $-b,a$ with $0\le b\le a<1$, put $d=1-a$, $e=1-b$. The inequality is equivalent to $e(2+d-e)^2\ge4d$. Its derivative is $(2+d-e)(2+d-3e)$, so the minimum on $[d,1]$ is at an endpoint; the values are $4d$ and $(1+d)^2\ge4d$.

## Related work

Klén, Vuorinen and Zhang, *Quasihyperbolic metric and Möbius transformations*, Proc. AMS 142 (2014), 311–322, [DOI](https://doi.org/10.1090/S0002-9939-2013-11765-X), [arXiv:1108.2967v1, Lemma 2.9, Eq. (2.10)](https://arxiv.org/pdf/1108.2967v1#page=5), explicitly prove $k_B\le a\rho_B$. Klén and Vuorinen, *Inclusion relations of hyperbolic type metric balls II*, Publ. Math. Debrecen 83 (2013), 21–42, [DOI](https://doi.org/10.5486/PMD.2013.5363), Theorem 1.3 and Corollaries 3.4–3.5, provide comparison radii, including the weaker uniform inner radius $\log(1+2\sinh(r/4))$. Hariri, Klén and Vuorinen, *Conformally Invariant Metrics and Quasiconformal Mappings* (Springer 2020), [Chapter 14](https://doi.org/10.1007/978-3-030-32068-3_14), Theorem 14.4 repeats that radius and Corollary 14.19 gives the classical sharp half-space bound. Gao, Hakanen, Rasila and Vuorinen, *Shortest paths in planar domains with hyperbolic type metrics*, JMAA 563 (2026), 130801, [DOI](https://doi.org/10.1016/j.jmaa.2026.130801), [arXiv:2512.17211v2](https://arxiv.org/abs/2512.17211v2), study numerical quasihyperbolic distances. These are credited antecedents, distinct from the fixed-ratio unit-ball sharp interval and refutation.

## AI Usage

OpenAI Dot developed the fixed-ratio construction, sharpness and interval proof, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, all mathematical arguments and relevant prior work.
