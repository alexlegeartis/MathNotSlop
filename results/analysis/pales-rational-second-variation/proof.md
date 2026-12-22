#### Original question.

Páles, in two 2013 conference reports (“Report of Meeting: The Thirteenth Katowice–Debrecen Winter Seminar on Functional Equations and Inequalities” 2013, 120–21) and (Leśniak and Piszczek 2013, Problem 4, p. 121), considers the second variation restricted to partitions of $[a,b]$ with $(x_i-a)/(b-a)\in\mathbb Q$. He writes:

> “The open problem is to show the reversed implication.” *Páles, Problem 4, p. 121 (2013)*

Namely, finite rational second variation on every compact subinterval should imply $f=g-h$ with $g,h$ Jensen convex. Here Jensen convexity means only the midpoint inequality.

#### Construction and exact variation.

Let $U=\mathbb Q^{(\mathbb N)}$ be the finitely supported rational sequences, and $V=\mathbb R^{\mathbb N}$ the real sequences. Regarded as a rational vector space, $U\oplus V$ has dimension continuum: it contains a copy of $\mathbb R$, which has rational dimension continuum, and has cardinality continuum. Choose a rational-linear bijection $L:\mathbb R\to U\oplus V$. On the latter space set $F(u,v)=\sum_{j\ge1}u_jv_j$. On a nonempty open interval $I$, choose $c\in I$ and put $f(x)=F(L(x-c))$.

Fix $[a,b]\subset I$ with $a<b$. For every rational $t$ one has $$f(a+t(b-a))=F(L(a-c)+tL(b-a))=A+Bt+Ct^2,\qquad C=F(L(b-a)).$$ For a rational partition put $t_i=(x_i-a)/(b-a)$ and write its last index as $m$. The slope on $[x_{i-1},x_i]$ is $(B+C(t_i+t_{i-1}))/(b-a)$. For $m\ge2$ the sum of absolute differences of neighboring slopes is $$\frac{|C|}{b-a}\sum_{i=1}^{m-1}(t_{i+1}-t_{i-1})
 =\frac{|C|}{b-a}(1+t_{m-1}-t_1).$$ Its supremum is $2|C|/(b-a)$, by taking two interior rational partition points approaching opposite endpoints. The one-piece partition contributes zero. Thus every rational second variation is finite.

#### No decomposition even locally.

Suppose $f=g-h$ with Jensen-convex summands in a neighborhood of $c$. In centered coordinates restrict to $(-\varepsilon,\varepsilon)$. Because $f(c+x)=f(c-x)$ and $f(c)=0$, symmetrizing both summands and subtracting their values at $0$ preserves their difference. We may thus write $f(c+x)=g(x)-h(x)$ with both summands even and zero at $0$. The midpoint inequality gives $g,h\ge0$.

For each $i\ge1$ let $e_i\in U$ be the coordinate vector and take a positive rational $q_i$ so small that $x_i=L^{-1}(q_i e_i,0)$ lies in $(-\varepsilon/2,\varepsilon/2)$. Put $$v_i=\frac{i(1+g(2x_i))}{q_i},\qquad y=L^{-1}(0,v).$$ Choose a single positive rational $r$ with $|ry|<\varepsilon/2$. For all $i$, nonnegativity of $h$ and midpoint convexity of $g$ give $$ri(1+g(2x_i))=f(c+x_i+ry)
 \le g(x_i+ry)\le \frac{g(2x_i)+g(2ry)}2 .$$ For all large $i$ we have $ri\ge1$ and $g(2x_i)\ge0$, so $ri\le g(2ry)/2$, impossible. This proves the claimed refutation on every open interval.

# Related Work

The original problem contrasts its rational partition test with Riesz’s second-variation characterization for differences of ordinary convex functions. The settings differ: rational restrictions here see only ordinary one-variable quadratics, whereas a global Jensen-convex decomposition has to control the rational directions simultaneously. A targeted search including 2025–26 did not locate the same refutation.

# AI Usage

An OpenAI research agent derived the rational quadratic construction, the exact variation formula, and the obstruction on every open interval.

# AI Reviewers

An independent OpenAI research agent checked the original formulation, the rational secant-slope calculation, the Hamel dimension, and the impossibility of a local decomposition. The review also located the earlier 2013 statement by Páles.





Leśniak, Krzysztof, and Magdalena Piszczek. 2013. “Report of Meeting, 15th International Conference on Functional Equations and Inequalities, Ustroń, May 19–25, 2013.” *Annales Universitatis Paedagogicae Cracoviensis Studia Mathematica* 12. <https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/13665/af128--07--lesniak--piszczek--report-of-meeting-15-int-conf.pdf?isAllowed=y&sequence=1>.





“Report of Meeting: The Thirteenth Katowice–Debrecen Winter Seminar on Functional Equations and Inequalities.” 2013. *Annales Mathematicae Silesianae* 27: 107–25. <https://journals.us.edu.pl/index.php/AMSIL/article/download/14008/10716/39754>.




