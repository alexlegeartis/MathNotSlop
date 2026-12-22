# The question

Messina and Soberón considered the family $W_{\mathrm{iso}}(K)$ of scalings, isometries, and translates of a convex body $K$. Its exact volumetric Helly number, if finite, bounds the size of a subfamily needed to witness that an intersection contains no member of $W_{\mathrm{iso}}(K)$ of volume at least one. After obtaining finite lower bounds for balls with a cap removed, they asked:



*“For $K$ as in Example 3.0.3, does $W_{\mathrm{iso}}(K)$ admit an exact Helly theorem for the volume?”*  
[Messina–Soberón (2020), Problem 3.0.4, p. 6](https://arxiv.org/pdf/2010.04135#page=6) (Messina and Soberón 2022)



The [publisher’s HTML](https://www.sciencedirect.com/science/article/pii/S0925772121001115) labels this same question Problem 3.0.7. For convex $K$, a scaled copy of larger volume contains a homothetic copy of any smaller prescribed volume, by shrinking toward any of its points. We work at volume $\operatorname{vol}(K)$; rescaling the whole construction gives the threshold one.



**Theorem 1**. *For every $d\ge2$ and $-1<c<1$, the body obtained by intersecting the unit ball in $\mathbb R^d$ with $x_1\le c$ has infinite exact volumetric Helly number for scaled isometric copies.*



Fixing the cap is essential: the number of constraints grows, not the size of the cap. A slice of the unit ball perpendicular to the cap axis is the convex hull of its spherical boundary, so this is precisely the convex hull of the surviving spherical part. If one uses a cap convention that excludes the rim from the surviving part, its closure is the body above; our test sets are closed and volume is unchanged.

# A one-parameter family of feasible orientations

Write $K_v=\{x:\|x\|\le1,\ v\cdot x\le c\}$ for a unit vector $v$. First suppose $c<0$. The smallest enclosing ball has center $cv$ and radius $\sqrt{1-c^2}$: the bound follows from $\|x-cv\|^2\le1-c^2$, and the flat section contains a diametral pair. The contact set lies in its equator and has spherical measure zero. When $c=0$ the minimal ball is the unit ball and its hemisphere toward $v$ meets $K_v$ only in the equator. Both cases are covered by Messina and Soberón’s Theorem 1.0.1. We now treat the shallow truncations $0<c<1$.

Set $\alpha=\arccos c$ and $f(s)=\cos(\alpha-s)$ for $0\le s\le\alpha$. The support $h_v(w)$ of $K_v$ in unit direction $w$ is $1$ when the angle $\lambda$ from $v$ to $w$ is at least $\alpha$, and $f(\lambda)$ otherwise. Indeed, the sphere’s support point $w$ either survives or the maximum occurs in the slice $v\cdot x=c$, at the point nearest $w$ along that slice. In particular $h_v(w)$ is nonincreasing in $v\cdot w$.

Choose an oriented coordinate plane $E$ with basis $e_1,e_2$, and in that plane set $$t=\alpha/4,\qquad b=t/16,\qquad
 w_\pm=(\cos t,\pm\sin t),\qquad B=1+f(t+b)<2.$$ Our first four halfspaces are $w_\pm\cdot x\le0$ and $-w_\pm\cdot x\le B$. A contained translate $z+K_v$ must have width at most $B$ in either direction. Since at most one of $h_v(w_\pm),h_v(-w_\pm)$ is less than $1$, the support formula gives $$|v\cdot w_\pm|\ge\cos(t+b).$$ The two dots have the same sign: otherwise $2\cos(t+b)\le\|w_+-w_-\|=2\sin t$, contrary to $2t+b<\pi/2$. Normalizing the nonzero projection of $v$ onto $E$ only increases these absolute values. The two planar arcs of radius $t+b$ centered at angles $\pm t$ intersect in $[-b,b]$. Thus the projected direction has angle $\theta$ or $\pi+\theta$, where $|\theta|\le b$.

The fifth halfspace is $e_1\cdot x\le-D$, with $D_{\mathrm{opp}}<D<D_{\mathrm{near}}$, where $$D_{\mathrm{opp}}=\frac{1-\cos t+f(t+b)-f(t-b)}{\cos t},
 \qquad
 D_{\mathrm{near}}=\frac{\sin\alpha\sin(t-b)}{\cos t}.$$ This choice is possible: $1-\cos t\le t^2/2<(\sin\alpha)t/4$ since $\sin\alpha\ge2\alpha/\pi>2t$. The $f$-difference is $2\sin(\alpha-t)\sin b\le2(\sin\alpha)b$. The numerator of $D_{\mathrm{opp}}$ is therefore less than $(3/8)(\sin\alpha)t$, whereas the numerator of $D_{\mathrm{near}}$ is greater than $(15/32)(\sin\alpha)t$.

In the opposite branch $\pi+\theta$, the unit planar projection of $v$ makes an angle at least $t-b$ with each $-w_\pm$. Shortening that projection increases these acute angles, so $h_v(-w_\pm)\ge f(t-b)$. The lower two walls imply $w_\pm\cdot z\ge f(t-b)-B$, and $h_v(e_1)=1$. Adding the two inequalities gives $e_1\cdot z+h_v(e_1)\ge-D_{\mathrm{opp}}>-D$, contrary to the fifth wall.

Conversely, for each planar $v_\theta=(\cos\theta,\sin\theta)$ with $|\theta|\le b$, choose the unique $z_\theta\in E$ for which $w_\pm\cdot z_\theta=-h_{v_\theta}(w_\pm)$. The upper walls hold by equality and the lower walls by the width bounds. Summing the equations for $z_\theta$ and using $h_{v_\theta}(w_\pm)=\cos(\alpha-t\pm\theta)$ gives $$e_1\cdot z_\theta+h_{v_\theta}(e_1)
 =\sin\alpha\bigl(|\sin\theta|-\tan t\cos\theta\bigr)
 \le-D_{\mathrm{near}}.$$ Hence all five halfspaces contain every one of these planar placements.

# Halfspaces excluding short orientation intervals

Let $u=a_+w_++a_-w_-$ be unit with both coefficients positive. If $z+K_v$ satisfies the five halfspaces and the normalized planar projection of $v$ has angle $\theta$, the preceding argument has already ruled out $\pi+\theta$. Then $h_v(-u)=1$, and $h_v(w_\pm)\ge h_{v_\theta}(w_\pm)$ because the projection only shortens the positive dot products. The support of the translate at $-u$ is therefore at least $$\begin{split}
 L_u(\theta)
 &=1+a_+h_{v_\theta}(w_+)+a_-h_{v_\theta}(w_-)\\
 &=1+(a_++a_-)\cos k\cos\theta
        +(a_--a_+)\sin k\sin\theta,\qquad k=\alpha-t .
 \end{split}$$ Equality holds for $z_\theta+K_{v_\theta}$. For any $\phi\in[-b,b]$, choose the coefficients with $$\frac{a_--a_+}{a_++a_-}=\frac{\tan\phi}{\tan k},$$ then normalize $u$. This is possible since $|\phi|<k<\pi/2$, and yields $L_u(\theta)=1+R_\phi\cos(\theta-\phi)$ with $R_\phi>0$.

Given $N\ge1$, take $r=b/(N+1)$ and choose finitely many centers $\phi$ whose open $r$-intervals cover $[-b,b]$. For each center add the halfspace $$-u\cdot x\le 1+R_\phi\cos r.$$ It excludes all placements with $|\theta-\phi|<r$, and among the planar placements it excludes exactly those. The entire family therefore admits no copy. Any subfamily of at most $N$ constraints has at most $N$ test intervals; their total length is at most $2Nr<2b$. A planar placement with angle outside them satisfies that subfamily. If bounded convex polytopes are desired, intersect every halfspace with one large box containing the compact union of all planar placements.

# Scope

The result answers the truncated-ball question for every fixed cap. It does not settle the broader questions about all nonballs or about affine copies, posed by Messina and Soberón and reiterated by Naszódi (Naszódi 2025).

# AI Usage

OpenAI Dot developed the two-direction width constraints, the asymmetric fifth halfspace, and the short-interval support construction. The proof uses exact trigonometric inequalities, not a numerical search.

# AI Reviewers

A separate OpenAI reviewer checked the primary question, both orientation branches, the fifth-halfspace inequalities, the out-of-plane support comparison, and the exact-volume and finite-cover arguments.





Messina, John A., and Pablo Soberón. 2022. “Isometric and Affine Copies of a Set in Volumetric Helly Results.” *Computational Geometry* 103: 101855. <https://doi.org/10.1016/j.comgeo.2021.101855>.





Naszódi, Márton. 2025. “Quantitative Helly-Type Problems.” *Analysis Mathematica* 51: 1421–28. <https://doi.org/10.1007/s10476-025-00127-z>.




