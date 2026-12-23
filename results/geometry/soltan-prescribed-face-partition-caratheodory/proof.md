# The question

Soltan presented the prescribed-dimension problem at the Fields Institute in 2011 (Soltan 2011); it appeared in print as Lawrence–Soltan’s Problem 1 and Soltan’s Conjecture 2 in 2013 (Lawrence and Soltan 2013; Bezdek, Deza, and Ye 2013).

> If $K\subset\mathbb R^n$ is compact and convex, $z\in K$, and $n_1+\cdots+n_s=n+1$ for positive integers $n_i$, are there nonempty faces $F_i$ of $K$ with $\dim F_i\leq n_i-1$ and $z\in\operatorname{conv}(\bigcup_i F_i)$? (Paraphrased.) *[Soltan–Lawrence (2011), slide 7](https://www.fields.utoronto.ca/talk-media/1/85/64/slides.pdf#page=7); [Soltan (2013), Conjecture 2, p. 326](https://www.cas.mcmaster.ca/~deza/fic2013b.pdf#page=6)*

The faces are ordinary convex faces, including $K$ itself. They need not be distinct. The requested convex hull inclusion does not require strictly positive use of every face.

A 1991 antecedent formulates a version in terms of $k$-extreme points and attempts a proof by reduction to two blocks (Danielyan, Movsisyan, and Tatalyan 1991). Lawrence and Soltan explain the missing face-dimension transfer from slices, credit Motzkin’s earlier polytopal result, and note the affirmative answer in dimensions at most three (Lawrence and Soltan 2013; Motzkin 1965). We prove the unrestricted finite-dimensional face statement, not the pairwise distinct representation in the 1991 formulation.

# Two endpoints with prescribed bounds



**Lemma 1**. *Let $K$ be a convex body in $\mathbb R^d$, $z\in\operatorname{int}K$, and let $a,b\geq0$ be integers with $a+b=d-1$. Some chord through $z$ has its two endpoints in faces of $K$ of dimensions at most $a$ and $b$, respectively.*





*Proof.* If $a=0$, take an extreme point as the first endpoint and extend its line through $z$ to the opposite boundary. The argument for $b=0$ is the same. Otherwise translate $z$ to the origin and write $P=K^\circ$.

For a convex body $C$ and direction $u$, let $F(C,u)$ be its supporting face, and write $N(C,F)$ for the normal cone at a face $F$: its nonzero directions support $C$ along a set containing $F$. For $d-1$ full-dimensional convex bodies $C_i$, van Handel and Wang’s Theorem 1.8 says that for almost every $u$ with respect to their mixed area measure, every nonempty index set $I$ satisfies $$\dim N(C_I,F(C_I,u))^\perp\ \geq\ |I|,
 \qquad C_I=\sum_{i\in I} C_i .$$ This is their general upper support theorem (Handel and Wang 2025), not the converse inclusion. The measure has positive mass: its total mass is the mixed volume $d\,V(B,C_1,\ldots,C_{d-1})$, with $B$ the unit ball, and each $C_i$ contains a translate of a positive-radius ball.

Apply the theorem to $b$ copies of $P$ and $a$ copies of $-P$. Taking first the subset of all $P$ copies and then that of all $-P$ copies, using dilation and reflection, gives a direction $u$ with $$\dim N(P,F(P,u))\leq d-b=a+1,\qquad
 \dim N(P,F(P,-u))\leq d-a=b+1 .$$ To turn these bounds into face dimensions, write $x=u/h_P(u)$ for the radial endpoint of $K=P^\circ$ in direction $u$. If $G$ is its minimal face, $x\in\operatorname{relint}G$. For each $p\in F(P,u)$, the functional $p$ attains its maximum $1$ on $K$ at $x$, so $p\cdot y=1$ for every $y\in G$. Consequently every such $y$ belongs to $N(P,F(P,u))$. Since $G$ lies in a hyperplane $p\cdot y=1$ not through the origin, the dimension of its linear span is $\dim G+1$. This yields $\dim G\leq a$. The same argument for $-u$ gives the bound $b$ on the opposite endpoint. The segment between them passes through the origin. ◻



# All the prescribed dimensions



**Theorem 1**. *The answer to the question is affirmative. More generally, if $K$ has affine dimension $d$, the same conclusion holds whenever $\sum_i n_i\geq d+1$.*





*Proof.* Work in the affine hull of $K$ and induct on $d$. For $d=0$ choose its singleton for all faces. In positive dimension, decrease capacities or discard slots to reach total $d+1$ if necessary; discarded slots can be filled afterward by singleton extreme-point faces. The one-slot case takes $F_1=K$.

If $z$ is on the relative boundary, apply induction in a proper supporting face containing $z$. Its faces are faces of $K$, and its dimension is smaller. Otherwise put $a=n_1-1$, $b=d-n_1$ and apply the lemma. It gives $z\in[x,y]$, with $x\in F_1$ and $y\in G$ for faces satisfying $\dim F_1\leq a$ and $\dim G\leq b$. The face $G$ is compact: a finite-dimensional face is closed in $K$, since a segment from a point in its closure through a relative interior point extends past the latter inside the face. The remaining capacities sum to $b+1$, at least $\dim G+1$, and $G$ has smaller dimension than $K$. Induction inside $G$ represents $y$ using the remaining slots. Substituting into $[x,y]$ proves the result. ◻



The argument addresses one compact convex set, not the separate colorful problem for several different arbitrary bodies.

# AI Usage

OpenAI Dot found the mixed-area-measure reduction, related the polar normal cones to the two opposite faces, and completed the induction with boundary targets and unused slots.

# AI Reviewers

An independent OpenAI review checked the exact mixed area hypothesis and its use for repeated copies, the polar normal-cone dimension argument, the zero-capacity and boundary cases, and the original question’s scope.





Bezdek, Károly, Antoine Deza, and Yinyu Ye. 2013. “Selected Open Problems in Discrete Geometry and Optimization.” In *Discrete Geometry and Optimization*, 69:321–36. Fields Institute Communications. <https://doi.org/10.1007/978-3-319-00200-2_18>.





Danielyan, E. A., G. S. Movsisyan, and K. R. Tatalyan. 1991. “Generalization of the Carathéodory Theorem.” *Akademiya Nauk Armenii Doklady* 92 (2): 69–75. <https://arar.sci.am/Content/375798/Binder1.pdf>.





Handel, Ramon van, and Shouda Wang. 2025. “On Minkowski’s Monotonicity Problem.” arXiv:2507.20082v1. <https://arxiv.org/abs/2507.20082>.





Lawrence, Jim, and Valeriu Soltan. 2013. “Carathéodory-Type Results for the Sums and Unions of Convex Sets.” *Rocky Mountain Journal of Mathematics* 43 (5): 1675–88. <https://doi.org/10.1216/RMJ-2013-43-5-1675>.





Motzkin, Theodore S. 1965. “Extensions of the Minkowski–Carathéodory Theorem on Convex Hulls.” *Notices of the American Mathematical Society* 12: 705.





Soltan, Valeriu. 2011. “Carathéodory-Type Results for Faces of Convex Sets.” Fields Institute Workshop on Discrete Geometry, 15 September. <https://www.fields.utoronto.ca/talk-media/1/85/64/slides.pdf>.




