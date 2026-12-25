# The historical question

The ball Carathéodory number is the least uniform bound on the number of points needed to generate a given point in the intersection of all containing translates of a convex body. Theorem 8 and the following remarks of (Lángi, Naszódi, and Talata 2013) give large and infinite numbers by paraboloid sections, and then Problem 5.9 asks about local behavior near a Euclidean ball. Related global cone constructions appear in (Bui and Karasev 2018). We resolve the separate ball-convexity clause; the closed spindle Carathéodory clause is not claimed. A shared geometric mechanism answers the distinct hull-closedness question of (Jahn, Martini, and Richter 2017).

# The construction

Fix $n\ge3$ and $0<\varepsilon<1/100$. Write $x=(x',x_n)$, with $x'\in\mathbb R^{n-1}$, and put $R=\sqrt{(1+\varepsilon)^2-1}$, $h=R/10$. In particular $R<.15$. Define $$C_0=\{x: \|x\|_2\le1+\varepsilon,\ |x_1|\le1,
              \ |x_n|+\|x'\|_2^2/2\le1\}.$$ This contains the Euclidean unit ball, by $\sqrt{1-s}+s/2\le1$ for $0\le s\le1$. For $i\ge1$ put $$a_i=b_i=h(1+2^{-i}),\quad \eta_i=h^2 2^{-2i-6},\qquad
 v_i=b_ie_2,\quad v'_i=-a_ie_1+b_ie_2 .$$ Here $e_1,e_2$ are horizontal coordinate vectors. Cut $C_0$ by the symmetric strips $$|x_n-v\cdot x'|\le1+\|v\|_2^2/2-\eta_i,
 \qquad v\in\{v_i,v'_i\},\ i\ge1,$$ and call the resulting body $C$. With $\eta_*=\sup_i\eta_i\le h^2$, Cauchy–Schwarz and $\sqrt{1+s}\le1+s/2$ give $$(1-\eta_*)B_2^n\subset C\subset (1+\varepsilon)B_2^n.$$ Thus $C$ is a centrally symmetric convex unit ball, arbitrarily close to the Euclidean ball as $\varepsilon\downarrow0$.

Set $$\begin{gathered}
 p=e_n,\quad p_i=a_ie_1+(1-a_i^2/2)e_n,\quad
 p_*=he_1+(1-h^2/2)e_n,\\
 X=\{\pm e_1,p_*\}\cup\{p_i:i\ge1\}.
\end{gathered}$$ The set $X$ is compact. For $Y\subset\mathbb R^n$ let $P(Y)=\bigcap_{x\in Y}(x+C)$ denote its covering centers. By symmetry, $p\in\operatorname{bh}_C(Y)$ exactly when $P(Y)\subset p+C$.

# Every point is needed

If $z\in P(X)$, the anchors $\pm e_1$ force $z_1=0$ and $\|z\|_2\le R$. The parabolic inequality on $z-p_i$ gives $z_n\ge\|z'\|_2^2/2$, and the lower strip with $v'_i$ gives $$z_n\ge b_i z_2-b_i^2/2+\eta_i .\tag{1}$$ Now $w=z-p$ has $w_1=0$ and $w_n<0$, and satisfies the parabolic inequality. Also $\|w\|_2^2\le1+z_n^2\le1+R^2$. The lower strip constraints for $v_i$ are exactly (1); those for $v'_i$ are weaker by $a_i^2/2$. All upper strips hold because $w_n\le R-1$ and $\|v\|_2\le3h$, $\|w'\|_2\le R$. Hence $w\in C$.

For completeness $P(X)$ is nonempty: $z=he_n$ is a covering center. On the anchors the sphere, parabolic and strip bounds follow from $h<.015$, $\|v\|\le3h$. For $z-p_i$ the parabolic slack is $h$, the sphere squared is $1-2h+(h+a_i^2/2)^2<1$, and the unshifted lower strip slack is $h+\|-a_i e_1-v\|^2/2\ge h>\eta_l$ for every index $l$. Upper strips are automatic from negative vertical coordinate; the limit point follows by closedness. Thus the ball hull of $X$ contains $p$.

For each $i$, take $$z_i=b_ie_2+(b_i^2/2+\eta_i/2)e_n.$$ The lower strip for $v_i$ fails on $z_i-p$ by $\eta_i/2$, so $z_i\notin p+C$. Yet $z_i\in P(X\setminus\{p_i\})$. Indeed, $\|z_i\|^2<5h^2<R^2$ and $z_{i,1}=0$, giving sphere and slab conditions for the anchors; for them the parabolic expression is at most $1/2+5h^2$ and strip magnitudes at most $3h^2+6h$. For $j\ne i$, put $w=z_i-p_j$, $q=a_j^2+b_i^2\le8h^2$. We have $$w'=-a_je_1+b_ie_2,\qquad w_n=-1+(q+\eta_i)/2 .$$ The sphere squared is $1-\eta_i+(q+\eta_i)^2/4<1+R^2$, the slab and parabolic constraints hold, and the unshifted lower strip slack for any vector $v$ at index $l$ is $$w_n+1-v\cdot w'+\|v\|^2/2=\eta_i/2+\|w'-v\|^2/2.$$ For $v_l$ the first-coordinate difference has magnitude $a_j\ge h$. For $v'_l$ at least one of $j,i$ differs from $l$; the corresponding nonzero coordinate difference has magnitude at least $h2^{-l-1}$. In both cases the squared distance is at least $16\eta_l$, so the lower strip holds. The upper strips hold since $w_n\le-1+9h^2/2$ and $\|v\|\|w'\|\le9h^2$. The limit $p_*$ follows by closedness. This proves the claimed covering-center witness.

Consequently $p\in\operatorname{bh}_C(X)$, whereas no finite subset of $X$ has $p$ in its ball hull. The same proof with only the first $N$ strips and points, and no limit point, gives finite witnesses requiring at least $N$ points.

# AI Usage

OpenAI Dot selected and screened the historical questions and derived the near-Euclidean norm, strip constraints and witness construction. The notes share one proof mechanism, not independent discoveries.

# AI Reviewers

The root independently checked the original questions, the sphere, slab and strip bounds, the covering and deletion witnesses, and (where used) the compact-exhaustion and supporting-face Helly argument. No human peer review or formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-bk" class="csl-entry">

Bui, Vuong, and Roman Karasev. 2018. “On the Carathéodory Number for Strong Convexity.” <https://arxiv.org/abs/1806.10937>.

</div>

<div id="ref-jmr" class="csl-entry">

Jahn, Thomas, Horst Martini, and Christian Richter. 2017. “Ball Convex Bodies in Minkowski Spaces.” *Pacific Journal of Mathematics* 289: 287–316. <https://doi.org/10.2140/pjm.2017.289.287>.

</div>

<div id="ref-lnt" class="csl-entry">

Lángi, Zsolt, Márton Naszódi, and István Talata. 2013. “Ball and Spindle Convexity with Respect to a Convex Body.” *Aequationes Mathematicae* 85: 41–67. <https://arxiv.org/abs/1110.4823>.

</div>

</div>
