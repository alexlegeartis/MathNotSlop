# Ger’s question

Write $\Delta_h f(x)=f(x+h)-f(x)$, and let $\Delta_h^m$ denote its $m$-fold iterate. Ger summarized the question as follows: *“whether almost $n$-convex function has to be almost equal to an $n$-convex one”* (Ger 2011, 1). At the 2011 Wisła conference, Ger (Ger 2011) asked for this conclusion for $m=n+1$ and noted Kuczma’s positive answer for $n=1$ (Kuczma 1970) and the earlier solution of the polynomial *equation* $\Delta_h^{n+1}f=0$ (Ger 1971). Adamek’s results for almost $\lambda$-convex and almost Wright-convex functions (Adamek 2003) concern different inequalities. Here $n$ is any positive integer; the new range relative to Kuczma is $n\ge2$. We work only on the real line with Lebesgue null sets, not on the abstract groups or ideals also mentioned by Ger. For a possibly nonmeasurable $f$, the almost-everywhere hypothesis means that the offending pairs are contained in a measurable null set. All appeals to Fubini below concern such null sets, never $f$.

# Two rational directions



**Lemma 1** (One rational line). *Suppose $U:\mathbb Q\to\mathbb R$ satisfies $\Delta_d^m U(s)\ge0$ for all rational $s$ and positive rational $d$, where $m\ge2$. All its divided differences of order $m$ on distinct increasing rational nodes are nonnegative. On $[-1,1]\cap\mathbb Q$ it is bounded and Lipschitz. Both bounds can be chosen uniformly in a family if the values at a fixed finite set $A_m\subset\mathbb Q\setminus[-1,1]$ of nonzero anchors are uniformly bounded in that family.*





*Proof.* Put any $m+1$ nodes on a common rational mesh. If a mesh point strictly between the endpoints is absent, insert it. The original divided difference is a convex combination of those on the first and last $m+1$ nodes of the enlarged list: the weights on the two lists are respectively $(z-a)/(b-a)$ and $(b-z)/(b-a)$ for inserted point $z$ and old endpoints $a,b$. This identity follows directly by comparing the coefficients in the formula $[t_0,\dots,t_m]U=\sum_i U(t_i)/\prod_{j\ne i}(t_i-t_j)$. Each child has smaller mesh span. Induction reduces to $m+1$ consecutive mesh points, where the claim is the assumed forward-difference inequality divided by $m!d^m$. For explicit uniform control take $A_m=\{-2,2,3,\dots,m+1\}$. For $s\in[-1,1]\cap\mathbb Q$, interpolate at $m$ right anchors, then at $m-1$ right anchors and one left anchor. The error $U(s)-P(s)$ at nodes $t_1,\dots,t_m$ equals $[t_1,\dots,t_m,s]U\prod_i(s-t_i)$. The two configurations have opposite signs of the product, hence sandwich $U(s)$ between the values of two interpolation polynomials. On the compact interval these values are uniformly bounded by a constant depending only on $m$ and the anchor bound. For $s<t$ in the interval, interpolate at $s$ and $m-1$ right anchors, then at $s$, $m-2$ right anchors, and one left anchor. The errors at $t$ again have opposite signs. On the interval, the derivatives of both polynomials are uniformly bounded: Lagrange’s formula involves bounded values (including $U(s)$), bounded arguments, and distinct nodes separated by at least one. Both polynomials equal $U(s)$ at $s$. The mean value theorem gives the asserted Lipschitz bound. ◻





**Lemma 2** (The missing origin). *Let $F:\mathbb Q^2\to\mathbb R$. Suppose every row of nonzero second coordinate and every column of nonzero first coordinate obey the hypothesis of Lemma <a href="#line" data-reference-type="ref" data-reference="line">1</a>. Then $$\lim_{q\downarrow0,\ q\in\mathbb Q}F(q,0)
=\lim_{q\downarrow0,\ q\in\mathbb Q}F(0,q)$$ exist and are finite. No assumption is made on either central line.*





*Proof.* At any of the finitely many nonzero anchor columns, the values for second coordinate in $[-1,1]$ are bounded by Lemma <a href="#line" data-reference-type="ref" data-reference="line">1</a>. Applying its uniform version to every noncentral row of this strip gives a single Lipschitz bound on those rows in the square $[-1,1]^2$. Interchanging coordinates gives a single bound on the noncentral columns. Denote the larger bound by $L$. For $0<p,q,r<1$ rational, going from $(p,0)$ via $(p,r)$ and $(q,r)$ to $(q,0)$ gives a difference of at most $L(|p-q|+2r)$. Letting $r\downarrow0$ shows the positive horizontal axis values are Lipschitz and hence have a finite limit; the vertical axis is identical. The detour $(q,0),(q,q),(0,q)$ gives a difference of at most $2Lq$, so the limits agree. ◻



# Repairing all progressions



**Theorem 1**. *For every $m\ge2$, if $\Delta_h^m f(x)\ge0$ for almost every $(x,h)$ with $h>0$, then there exists $g:\mathbb R\to\mathbb R$ equal to $f$ almost everywhere such that $\Delta_h^m g(x)\ge0$ for all $x\in\mathbb R$, $h>0$.*





*Proof.* Fix a Borel null set $E$ containing the bad pairs. For each fixed $x$, take positive parameters $u,v$ and set $F(a,b)=f(x+au+bv)$ for rational $a,b$. Every rational horizontal step $d>0$ starting at $(a,b)$ with $b\ne0$ tests the original inequality at $(x+au+bv,du)$. This map of $(u,v)$ is invertible affine (determinant $-bd$), so fails only in a null set. The column map $(u,v)\mapsto(x+au+bv,dv)$ likewise has nonzero determinant $ad$ when $a\ne0$. All these maps are countably many. Thus outside a Borel null subset of the positive parameter quadrant every noncentral row and column satisfies the line hypothesis. By Lemma <a href="#plane" data-reference-type="ref" data-reference="plane">2</a>, for every pair outside that exceptional set, the limits of $f(x+qu)$ and $f(x+qv)$ as rational $q\downarrow0$ exist and coincide. Choose one $u$ whose exceptional section in the variable $v$ is null, by Fubini. Its limit defines $g(x)$. For all $v>0$ outside a null set depending on $x$, $\lim_{q\downarrow0} f(x+qv)=g(x)$. This description also proves that the choice gives a unique value. To recover $f$ almost everywhere, now let $(x,u)$ vary jointly with $u>0$. For each rational $a$ and positive rational $d$, the map $(x,u)\mapsto(x+au,du)$ is invertible. Off the countable union of preimages of $E$, the entire rational line $a\mapsto f(x+au)$ satisfies Lemma <a href="#line" data-reference-type="ref" data-reference="line">1</a>, including at $a=0$. Consequently the rational ray limit equals $f(x)$ for almost every pair $(x,u)$ in the sense of a measurable null majorant. Taking sections, for almost every $x$ it equals $f(x)$ and $g(x)$ for co-null sets of $u$, proving the desired agreement. Finally fix any $x\in\mathbb R,h>0$. For each $0\le j\le m$, the direction $u+jv$ is outside the exceptional one-dimensional set for $x+jh$ for almost every positive pair $(u,v)$; nonzero linear forms have null preimages of null subsets of $\mathbb R$. Simultaneously, $(x+qu,h+qv)$ avoids $E$ for every rational $q>0$ for almost every such pair (invertible affine maps). Choose one common pair. At these perturbed progressions $$0\le\Delta_{h+qv}^m f(x+qu)=
\sum_{j=0}^m(-1)^{m-j}{m\choose j}
 f\bigl(x+jh+q(u+jv)\bigr).$$ Taking $q\downarrow0$ through rationals yields $\Delta_h^m g(x)\ge0$. ◻



# AI Usage

OpenAI Dot developed the two-direction repair, found the uniform interpolation bounds on rational lines, and wrote the note.

# AI Reviewers

A separate OpenAI Dot run checked the divided-difference weights, the opposite interpolation signs, the uniform Lipschitz estimates, the detours at the missing origin, and the null-set arguments for arbitrary, possibly nonmeasurable functions. This is a written proof; no Lean verification is claimed.





Adamek, Mirosław. 2003. “Almost $\lambda$-Convex and Almost Wright-Convex Functions.” *Mathematica Slovaca* 53: 67–73.





Ger, Roman. 1971. “On Almost Polynomial Functions.” *Colloquium Mathematicum* 24: 95–101.





———. 2011. “An ‘Old’ Problem.” In *Problems and Remarks, 7th International Students’ Conference on Analysis*, 1. Wisła, Poland.





Kuczma, Marek. 1970. “Almost Convex Functions.” *Colloquium Mathematicum* 21: 279–84.




