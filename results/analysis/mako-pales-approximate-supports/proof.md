#### The question.

Let $D$ be an open convex subset of a real normed space. For $r=\|x-y\|$, the definition of $\varphi$-convexity in (Makó and Páles 2012, Definition 1) is $$f(tx+(1-t)y)\le tf(x)+(1-t)f(y)
       +t\varphi((1-t)r)+(1-t)\varphi(tr) \qquad(0\le t\le1).$$ On real intervals this is equivalent to having, at each $u$, a linear functional $a_u$ satisfying $$f(x)\ge f(u)+a_u(x-u)-\varphi(\|x-u\|)\qquad(x\in D).$$ In Remark 12 the authors ask about this converse for vector arguments. In Remark 14 they ask whether $f$ must be a supremum of functions $x\mapsto a_u(x)+b_u-\varphi(\|x-u\|)$ when $\varphi$ is increasingly subadditive.

> “The validity of the reversed implication is an open problem.” *Makó and Páles (Makó and Páles 2012, Remarks 12 and 14, pp. 114–115) (2012)*

The answers are negative already for $D=\mathbb R^2$ and $\varphi(s)=s$. This error satisfies the authors’ requirement $\varphi(u)\le\varphi(v)+\varphi(w)$ whenever $u\le v+w$.

#### Two optimal constants for concave functions.

Let $f:\mathbb R^d\to\mathbb R$ be finite and concave, and let $K$ be the closure of the union of its supergradients. A supergradient $p$ at $z$ means that $f(x)\le f(z)+\langle p,x-z\rangle$ for every $x$. Each point has such a supergradient: the supporting-hyperplane theorem applies to the hypograph of a finite concave function on all of $\mathbb R^d$, and a supporting hyperplane cannot be vertical since the domain is the whole space. Write $\delta=\operatorname{diam}K$ and $\rho=\inf_a\sup_{p\in K}\|a-p\|$, permitting infinity.

*The least binary coefficient for $\varphi(s)=cs$ is $\delta/2$, and the least coefficient for a support at every point, or even for one global minorant of the proposed form, is $\rho$.* If $K$ is unbounded, neither condition holds with a finite coefficient.

For the first assertion the permitted binary error is $2ct(1-t)\|x-y\|$. At $x$ and $y$ choose supergradients $p$ and $q$. Applying their respective upper planes at $tx+(1-t)y$ bounds the Jensen gap both by $$(1-t)\bigl[f(x)-f(y)+\langle p,y-x\rangle\bigr]
 \quad\text{and}\quad
 t\bigl[f(y)-f(x)+\langle q,x-y\rangle\bigr].$$ The weighted average with weights $t,1-t$ is at most $t(1-t)\delta\|x-y\|$. Conversely, take *any* two affine upper supporting planes with slopes $p,q$ and intercepts $b_p,b_q$. In the midpoint inequality at $nv,-nv$ bound $f(nv)$ by the first plane and $f(-nv)$ by the second: $$2f(0)\le n\langle p-q,v\rangle+b_p+b_q+2cn\|v\|.$$ Divide by $n$ and let $n\to\infty$. Since $v$ is arbitrary, $\|p-q\|\le2c$, also on passing to the closure.

For the second assertion, suppose $\langle a,x\rangle+b-c\|x-u\|\le f(x)$ for every $x$. Compare this minorant with *each* supporting upper plane at $x=nv$. Division by $n$ yields $\langle a-p,v\rangle\le c\|v\|$ for every $v$. Hence $\|a-p\|\le c$ for all $p\in K$ and $c\ge\rho$. Conversely, if $\rho$ is finite, $K$ is compact and has a smallest enclosing ball with center $a$. The supergradients of $f-\langle a,\cdot\rangle$ all have norm at most $\rho$. Using upper supporting planes at both endpoints of any segment shows this function is $\rho$-Lipschitz. Thus $$f(x)\ge f(u)+\langle a,x-u\rangle-\rho\|x-u\|$$ for every $u,x$, and the supremum of these minorants is $f$, since the term $u=x$ gives equality.

#### Three slopes suffice.

Take the vertices $V$ of a centered equilateral triangle of side $2$, and put $h(x)=\min_{p\in V}\langle p,x\rangle$. The supergradients at the origin are precisely the convex hull of $V$ by separation. Every supergradient at any other point lies in the same hull: compare its affine upper plane with $h(nv)=nh(v)$ and let $n\to\infty$. The vertices have norm $2/\sqrt3$. For any $a$ the average of their squared distances to $a$ is $\|a\|^2+4/3$, so their circumradius is $2/\sqrt3$. Thus the binary inequality holds with $c=1$, but not even one term in the proposed supremum can lie below $h$ with that coefficient. In contrast, the radius of a compact set on a line is always half its diameter. In $\mathbb R^d$ the sharp worst ratio of the two coefficients *over all finite concave functions with bounded supergradients* is $\sqrt{2d/(d+1)}$ for nonzero diameter, by Jung’s theorem (Jung 1901); a regular simplex attains it.

#### An analytic counterexample with the same constants.

For finite $V$, write $h(x)=\min_{p\in V}\langle p,x\rangle$ and let $F(x)=-\log\sum_{p\in V}\exp(-\langle p,x\rangle)$. Then $h-\log |V|\le F\le h$, and $\nabla F$ is a convex combination of the slopes. Write $\delta,\rho$ for the diameter and circumradius of $V$. On $s\mapsto y+s(x-y)$, the derivative of $F$ lies in an interval of length at most $\delta\|x-y\|$. For $0<t<1$ the Jensen gap equals $t(1-t)$ times the difference between the average derivatives on $[0,t]$ and $[t,1]$. This proves the binary bound. Its optimality follows by applying the midpoint inequality at $\pm nv$, dividing by $n$ and passing to $h$. A minorant of $F$ would also be a minorant of $h$, so $c\ge\rho$ is necessary. Conversely $\|\nabla F-a\|\le\rho$ for a circumcenter $a$, so $F-\langle a,\cdot\rangle$ is $\rho$-Lipschitz.

#### Midpoint variants.

Even allowing an additive (not assumed continuous) real-valued map $A$ does not give a minorant $A(x)+b-c\|x-u\|$ when $c<\rho$. Using $A(nv)=nA(v)$ and comparing with each affine upper supporting plane gives $A(v)-\langle p,v\rangle\le c\|v\|$ for each $p\in K$; replacing $v$ by $-v$ gives the absolute bound. Hence $A$ is continuous at zero, and additivity first gives rational homogeneity and then real homogeneity. The previous circumradius obstruction applies. This also disproves the converse of the sufficient conditions in (Makó and Páles 2012, Theorems 16 and 17) on normed spaces, with real-valued additive maps as required by their scalar inequalities.

#### Related work and scope.

The interval support and envelope results are Theorems 11 and 13 of (Makó and Páles 2012). Jung’s enclosing-ball bound is classical (Jung 1901); the calculation here identifies the two optimal constants for finite concave functions on the whole space. Enclosing centers of subdifferentials also occur in the compensated convex transforms of Alatawi (Alatawi 2024), where the center describes a limit of gradients. Neither a sharp universal replacement coefficient for all approximately convex functions nor a failure of the interval theorems is claimed.

# AI Usage

An OpenAI research agent derived the slope-diameter and enclosing-radius formulas, constructed the planar and analytic counterexamples, and compared the claims with the original questions.

# AI Reviewers

A separate OpenAI agent independently reviewed the equilateral-triangle obstruction and the distinction between an affine support and a supremum of minorants. No human or proof-assistant verification is claimed.





Alatawi, Maryam Salam. 2024. “The Regularity Property of Compensated Convex Transforms for Semiconvex Functions of General Modulus.” *Journal of Convex Analysis* 31 (3): 959–81. <https://doi.org/10.68381/jca31046>.





Jung, Heinrich. 1901. “Ueber Die Kleinste Kugel, Die Eine räumliche Figur Einschliesst.” *Journal für Die Reine Und Angewandte Mathematik* 123: 241–57. <https://doi.org/10.1515/crll.1901.123.241>.





Makó, Judit, and Zsolt Páles. 2012. “On $\varphi$-Convexity.” *Publicationes Mathematicae Debrecen* 80 (1–2): 107–26. <https://doi.org/10.5486/PMD.2012.4930>.




