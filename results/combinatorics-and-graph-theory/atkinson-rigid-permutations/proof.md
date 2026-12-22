# Atkinson's rigidity question for permutations (2007)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

Write $\delta_k=k(k-1)\cdots1$ and let $\operatorname{Av}_N(\delta)$ denote the set of length-$N$ permutations avoiding $\delta$. Call a permutation *$k$-rigid* if every entry belongs to an occurrence of $\delta_k$. Atkinson posed the following question at Permutation Patterns 2007; it appears as Problem 7.2 in the published proceedings (Vatter 2010, 344), and as Conjecture 15 in (Albert et al. 2010, 15):

> Prove that a positive fraction of the permutations in $\operatorname{Av}((k+1)\cdots21)$ are $k$-rigid. *[Albert et al., Conjecture 15](https://www.rbrignall.org.uk/papers/321avoiders.pdf#page=15), and Vatter, Problem 7.2.*

For $k=2$, the fraction is asymptotic to $4/9$ (Albert et al. 2010, Proposition 14).



**Theorem 1**. *For every fixed integer $k\geq1$, $$\liminf_{N\to\infty}
 \frac{|\{\pi\in\operatorname{Av}_N(\delta_{k+1}):\pi\text{ is }k\text{-rigid}\}|}
 {|\operatorname{Av}_N(\delta_{k+1})|}>0.$$*



## Encoding by two words

For two words $P,V$ on $[k]$ with the same letter multiplicities, associate the $j$th occurrence of a letter in $P$ (position order) with its $j$th occurrence in $V$ (value order). Each color class is increasing, so the resulting permutation avoids $\delta_{k+1}$. For consecutive colors $i,i+1$, project each word onto these two letters. The projected path takes an east step for $i$ and a north step for $i+1$. Write $d_P(\ell)$ and $d_V(\ell)$ for the east-minus-north counts at diagonal time $\ell$. Suppose $$
d_P(\ell)>d_V(\ell)$$ at every interior integer time of every such projection. The $j$th east step of $P$ is then at a strictly lower height than the $j$th east step of $V$: equal heights would imply a shared edge, and a higher height would reverse the path order. The $j$th north step of $P$ likewise has strictly larger east-coordinate. Thus every point of color $i$ has a later smaller point of color $i+1$, and every point of color $i+1$ has an earlier larger point of color $i$. Iteration gives a decreasing $k$-subsequence through every point. Its color is uniquely the length of the longest decreasing subsequence ending there: one of length its color exists, and a longer one could be joined to the remaining points of the $k$-subsequence. This is the canonical rank property in (Albert et al. 2010, Lemma 1), with the ranks numbered here in the opposite direction. In particular different successful word pairs give different permutations.

## Deterministic ends and random middle

It suffices to consider $k\geq2$. Let $g$ be a large integer to be chosen depending on $k$, $L=10kg$, and $$a_i=L+g(k+1-2i),\qquad b_i=L-g(k+1-2i),\qquad G=kL.$$ Give $P$ the prefix with $a_i$ copies of $i$ in increasing color order and $V$ the prefix with $b_i$ copies of $i$ in decreasing color order. Give $P$ the reversal of $V$’s prefix as suffix and vice versa. The interiors are independent uniformly random words of the same length $m$. Let $x=(a_i-b_i)_{i=1}^k$ and let $D(t)$ be the difference of the two cumulative count vectors after $t$ random letters in each word, including the prefix contributions. At each full step first add the next $P$ letter’s unit vector and then subtract the next $V$ letter’s unit vector. We condition on strict descending order at *both* half steps and $D(m)=x$. This last equality makes the final multiplicities equal. Reversing the entire pair of words and swapping them preserves this bridge convention.

## The chamber kernel

Put $q=\binom{k}{2}$, $r=k-1$, $W=\{z:z_1>\cdots>z_k\}$, and $h(z)=\prod_{i<j}(z_i-z_j)$. For the killed walk described above, the full-step transition kernel $K_t(u,v)$ on $W\cap\{z\in\mathbb Z^k:\sum z_i=0\}$ satisfies $$\begin{aligned}
 K_t(u,v)&\leq C_k h(u)h(v)t^{-q-r/2},&
 K_t(u,v)&\leq C_k h(u)t^{-(q+r)/2},\\
 K_t(u,u)&\sim c_k h(u)^2t^{-q-r/2}\quad(t\to\infty,\ u\ \text{fixed}).
\end{aligned}$$ Here is a derivation. A half step changes a single coordinate by one, so it does not cross a wall without touching it. Reflection at the first wall contact, permuting all subsequent steps by the wall transposition, is a weight-preserving sign-reversing involution in the alternating sum over terminal coordinate permutations. It is valid for both step signs. Fourier inversion on the torus of angles modulo common translation gives $$K_t(u,v)=\frac{1}{k!}\int A_u(\theta)\overline{A_v(\theta)}
          \phi(\theta)^t\,d\theta,\qquad
 A_z(\theta)=\det[e^{iz_j\theta_\ell}]_{\ell,j=1}^k,\quad
 \phi(\theta)=\left|\frac1k\sum_{\ell=1}^k e^{i\theta_\ell}\right|^2,$$ with normalized Haar measure (coordinates may be taken with $\theta_k=0$). The second alternant comes from symmetrizing the starting point in the integral. The only maximum of $\phi$ on this torus is the origin, where $1-\phi$ has positive definite quadratic part. Divided differences of the determinant columns in the nodes $z_j$ give $|A_z(\theta)|\le C_k h(z)|\theta|^q$: after removing the Vandermonde, column $j$ is a divided difference of order $j-1$ of $e^{i u\theta_\ell}$, whose modulus is at most $|\theta_\ell|^{j-1}/(j-1)!$ by its simplex integral representation. Also $|A_z|\le k!$. Integrating proves the upper bounds above; the contribution outside a neighborhood of zero is exponentially small. For fixed $u$, the first homogeneous term of $A_u$ is a nonzero constant times $h(u)h(\theta)$ (expand the exponentials, using degrees $0,1,\dots,k-1$). Gaussian rescaling of the diagonal integral gives the diagonal kernel asymptotic, whose limiting coefficient is positive and depends only on $k$.

The average of $h(z\pm e_i)$ over $i$ is $h(z)$, since their difference is an alternating polynomial of degree less than $q$. On the boundary $h=0$. Thus the $h$-transform is a probability law: up to time $t$ tilt free paths surviving to $t$ by $h(D(t))/h(x)$. By the two upper kernel bounds and the diagonal kernel asymptotic, the law of the first $\lfloor3m/4\rfloor$ steps of the bridge is dominated by a constant depending only on $k$ times this law, for all sufficiently large $m$ after choosing $g$. Indeed the density ratio at step $t$ is $K_{m-t}(D(t),x)h(x)/(K_m(x,x)h(D(t)))$. The same holds at the other end after reversal and swapping.

## Gap and oscillation control

Choose $\eta>0$ with $\eta(q+k+5)<1/100$ and set $T=\lceil g^{2-\eta}\rceil$. The following estimates hold simultaneously with bridge probability $1-o_g(1)$ as $m$ becomes large. We state them from one end; use the same estimates from the other by reversal and swapping.

1.  Through time $2T$ each individual word’s increment in each letter count, measured from time zero, differs from $t/k$ by at most $g/100$.

2.  On a dyadic window $[u,2u]$, where $u=2^jT$, up through the midpoint of the bridge, the coordinate range of $D$ is $O_k(u^{1/2+\eta})$ and each adjacent gap is larger than $u^{1/3}$.

3.  On the same scale, in either word, every interval of length at most $C'_k u^{1/2+\eta}$ in $[0,\min(4u,\lfloor3m/4\rfloor)]$ has all centered letter counts bounded in absolute value by $u^{1/4+2\eta}$. Here $C'_k$ can be any fixed constant, chosen sufficiently large below.

For 1 and 3, Hoeffding’s inequality and a union bound give exponentially small errors in a positive power of $g$ or $u$. This also bounds failure of the coordinate-range claim in 2: $|x|=O_k(g)$ and $g=O(u^{1/2+\eta})$. Multiplication by the $h$-transform density costs at most a polynomial in the checked time and $g$ because all increments are bounded. For the remaining claim in 2, stop at the first full time in $[u,2u]$ up to the midpoint when an adjacent gap is at most $u^{1/3}$. Off the coordinate range failures, $h$ at the stopping time is at most $u^{1/3}(C_k u^{1/2+\eta})^{q-1}$. Under the free law, the event in question requires surviving to time $u$ inside a lattice ball of radius $C_k u^{1/2+\eta}$. The one-sided bound from the two upper kernel bounds, summed over that ball, bounds this probability by $C_k h(x)u^{-q/2+r\eta}$. Tilting at the bounded stopping time therefore gives a bound $C_k u^{-1/6+(q-1+r)\eta}$ plus the exponentially small errors. The dyadic sum tends to zero as $g\to\infty$. Bridge domination on the first three quarters and its reversed counterpart prove the stated estimates.

## Transfer to projected paths

Fix consecutive colors $i,j=i+1$. Let the two projected prefix lengths be $A=a_i+a_j$ and $B=b_i+b_j$. At a common projected prefix length $0<\ell\le\min(A,B)$ the two counts of $i$ are $\min(\ell,a_i)$ and $\max(0,\ell-b_j)$, respectively, and the first is strictly greater: $a_i+b_j=2L+2g>\min(A,B)$. For $\min(A,B)<\ell\le\max(A,B)$, the longer prefix is already in its final monochromatic block, since $L=10kg$. The shorter prefix’s projected excess uses only $O_k(g)$ random letters in projected time, which are supplied within $O_k(g)$ full steps by estimate 1. Its signed count changes from its completed guard’s count by at most $2g/100$. The two completed prefixes have a signed-count gap $4g$. Moving backward along the still-guarded path only increases this gap (its last color is $j$ for $P$, $i$ for $V$). Thus the gap is positive through this mismatch range. This argument also applies at the final end by reversal and swapping.

Otherwise match the two full times at which the projected length is $\ell$; use the earliest time in the unguarded portion if the projection is constant over an interval. Orient from the nearer end so that at least one of these full times is at most $m/2$ in the random portion; denote such a time by $t$. At equal full time $t$ the projected signed-count difference is $D_i(t)-D_j(t)$, and the projected length difference is $D_i(t)+D_j(t)$. To make the lengths equal, move the other word forward or backward by the needed number of projected letters. When $t\le T$, estimate 1 gives projected length difference $O_k(g)$, realizable within $O_k(g)$ full steps, or within the already treated guard range. The correction to signed count is at most $4g/100$, whereas the initial gap is at least $4g-4g/100$. For scale $u\le t\le2u$ in estimates 2–3, an interval with $C'_k u^{1/2+\eta}$ full steps provides the required $O_k(u^{1/2+\eta})$ projected letters, by its deterministic mean rate $2/k$ and estimate 3. The needed window stays within the first $\lfloor3m/4\rfloor$ full steps for all large $m$: $t\le m/2$ and the window size is sublinear. The correction to signed count is at most $2u^{1/4+2\eta}<u^{1/3}$, less than the initial gap. Therefore the strict projected separation inequality holds at every interior projected time.

## Counting

There are $k^{2m}$ equally likely pairs of random interiors. By the diagonal kernel asymptotic and the preceding estimates, at least $c(k,g) k^{2m}m^{-q-r/2}$ pairs produce distinct $k$-rigid permutations of length $N=m+2G$, once $g$ is fixed large enough. Regev’s fixed-height strip asymptotic (Regev 1981), applied via Robinson–Schensted, gives $|\operatorname{Av}_N(\delta_{k+1})|\sim C_k k^{2N}N^{-(k^2-1)/2}$. Since $q+r/2=(k^2-1)/2$ and $G$ is fixed, the claimed liminf follows. The argument does not assert existence of a limiting fraction.

## Related Work

Atkinson’s 2007 problem and its 2010 published formulation (Vatter 2010; Albert et al. 2010) concern every fixed pattern length, beyond the known $k=2$ enumeration. The canonical rank of a rigid point is established in Lemma 1 of (Albert et al. 2010). Regev’s strip asymptotic (Regev 1981) supplies the denominator; the guarded chamber-bridge construction supplies an independent lower bound of the same order for rigid permutations. The literature search through December 2026 located no earlier complete answer to this formulation.

## AI Usage

OpenAI Dot developed the paired-word construction, alternating Weyl-chamber bridge, and the estimates comparing projected times. No computational search or formal proof checker was used.

## AI Reviewers

A separate Astra independently audited the proof, and the coordinating Dot checked the mathematical scope and attributions.

## References




Albert, Michael H., Michael D. Atkinson, Robert Brignall, Nik Ruškuc, Rebecca Smith, and Julian West. 2010. “Growth Rates for Subclasses of $\operatorname{Av}(321)$.” *Electronic Journal of Combinatorics* 17 (1): R141. <https://www.rbrignall.org.uk/papers/321avoiders.pdf>.





Regev, Amitai. 1981. “Asymptotic Values for Degrees Associated with Strips of Young Diagrams.” *Advances in Mathematics* 41 (2): 115–36.





Vatter, Vincent. 2010. “Problems and Conjectures.” In *Permutation Patterns*, edited by Steve Linton, Nik Ruškuc, and Vincent Vatter, 376:339–45. London Mathematical Society Lecture Note Series. Cambridge University Press. <https://www.cambridge.org/core/books/abs/permutation-patterns/problems-and-conjectures/67C6DB7ADA6669693C593B8D58CD549C>.
