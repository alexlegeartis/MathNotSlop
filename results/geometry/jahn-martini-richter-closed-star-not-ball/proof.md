# Closed star-spindle convex sets need not be ball convex

Original question: [Jahn–Martini–Richter (2016/2017), Section 8.1](https://msp.org/pjm/2017/289-2/pjm-v289-n2-p02-p.pdf#page=29).

## The historical question

A set is $*$-spindle convex with respect to the unit ball $C$ of a norm if it contains the ball hull $\operatorname{bh}_C(F)$ of every finite subset $F$ of itself. Jahn, Martini and Richter (2016/2017), Section 8.1, p. 313, ask whether closedness and this property imply that a set equals its own ball hull. Their finite-exhaustion theorem treats several dimensions of the affine hull; the construction below has an intermediate two-dimensional hull in $\mathbb R^4$. It is distinct from the ordinary two-point spindle convexity counterexamples cited in their paper.

#### Theorem.

There is a Minkowski space on $\mathbb R^4$ and a closed $*$-spindle convex planar disk $S$ with $\operatorname{bh}_C(S)\ne S$.

<div class="proof">

*Proof.* Write $\mathbb R^4=\mathbb R_x^2\times\mathbb R_y^2$, with bases $e_1,e_2$ and $f_1,f_2$ respectively. Let $D$ denote the closed Euclidean unit disk in either plane, and let $L=\operatorname{conv}(D\cup\{\pm2e_1\})$, strictly larger than $D$ in the $x$ plane. For $i\ge1$ put $$\theta_i=2^{-i-2},\quad u_i=\sin\theta_i\,e_1+\cos\theta_i\,e_2,\quad
 b_i=2^{-i},\quad\lambda_i=(1-\cos\theta_i)/2.$$ Then $u_i\to e_2$, $\lambda_i>0$, and $h_L(u_i)=1$ because $2|\sin\theta_i|<1$. For $w\in\partial D$ in the $y$ plane other than $\pm f_1$, define $$K_w=\{x\in D:|\langle u_i,x\rangle|+
      \lambda_i(|w_2|-b_i)_+\le1\ \forall i\}.$$ At $w=\pm f_1$ define $K_w=L$. Here $(s)_+=\max(s,0)$. Let $C$ be the convex hull of all $(x,w)$ with $w\in\partial D$, $x\in K_w$.

This graph is compact: convergence to an ordinary $w$ eventually avoids the exceptional points and all defining closed inequalities pass to the limit; convergence to an exceptional point preserves inclusion in $L$, its fiber. Thus its convex hull is compact. It is centrally symmetric (in fact separately symmetric in both coordinates), and contains $\tfrac12D\times D$ since every fiber contains $\tfrac12D$. Hence $C$ is a norm unit ball. Its $x$ and $y$ projections are exactly $L$ and $D$. We use three properties:

1.  At a boundary $w\in\partial D$ the fiber of $C$ is exactly $K_w$: any convex combination of disk points yielding the exposed point $w$ must use only $w$.

2.  At every $s f_1$, $|s|\le1$, the fiber is $L$, by convex combinations of the two exceptional fibers with the same $x\in L$.

3.  All of $C$ satisfies $|\langle u_i,x\rangle|+\lambda_i(|y_2|-b_i)_+\le1$. This holds on ordinary fibers by definition, on exceptional fibers since $h_L(u_i)=1$ and $y_2=0$, and hence throughout the convex hull by convexity.

Let $S=D\times\{0\}$. For any finite $F\subset S$, every projected $x\in F_x$ other than $\pm e_2$ has $|\langle e_2,x\rangle|<1$. Since $u_i\to e_2$ and $\lambda_i\to0$, there is $N$ such that $|\langle u_i,x\rangle|+\lambda_i\le1$ simultaneously for these points and all $i>N$. The inequality also holds at $\pm e_2$, whose slack is $1-\cos\theta_i=2\lambda_i$. Choose $w\in\partial D$ with $0<w_2\le b_N$. Then the first $N$ cuts are inactive, and the remaining cuts hold at every point of $F_x$. Thus $F_x\subset K_w=K_{-w}$. Both translates $C+(0,w)$ and $C-(0,w)$ contain $F$. Their projected disks intersect only at zero, and their fibers there equal $K_w$. The intersection is consequently $K_w\times\{0\}\subset S$. This proves $*$-spindle convexity for all finite $F$.

Conversely, if $C+(c,d)$ contains all of $S$, then $d\in D$ and the fiber at $-d$ contains $D-c$. Property 3 implies, for every $i$, $$1+|\langle u_i,c\rangle|+\lambda_i(|d_2|-b_i)_+\le1$$ by maximizing over $x\in D$. Both nonnegative terms vanish. Because $b_i\downarrow0$, $d_2=0$; and since distinct $u_i$ span the plane, $c=0$. Property 2 implies that every such covering translate contains $L\times\{0\}$. The two extreme translates with $d=\pm f_1$ cover $S$ and intersect exactly in $L\times\{0\}$. Thus $\operatorname{bh}_C(S)=L\times\{0\}$, strictly larger than $S$. ◻

</div>

No full-dimensional counterexample or finite fixed-arity characterization is claimed here.

## AI Usage

OpenAI Dot selected and screened the historical question and derived the four-dimensional disk-fiber construction with coupled cuts.

## AI Reviewers

The root checked the original question, compactness of the graph, boundary and exceptional fibers, finite-witness construction, and exact ball hull. No human peer review or formal verification is claimed.

Bibliographic details and citations are in the [TeX source](note.tex) and [references](refs.bib).
