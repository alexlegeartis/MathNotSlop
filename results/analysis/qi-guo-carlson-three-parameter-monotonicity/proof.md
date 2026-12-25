# A finite classification of Carlson-type arccosine monotonicity (2009)

## Original question

Qi and Guo (Qi and Guo 2009), Section 4, Open Problem 1, ask (paraphrase) for the monotonicity region of $$F(x)=(c+(1+x)^b)(1-x)^{-a}\arccos x,\qquad 0<x<1,$$ for $a,b,c\in\mathbb R$. We include arbitrary signs of the numerator.

## Exact ranges

Write $y=1+x$, $z=1-x$, $h=\sqrt{1-x^2}/\arccos x$, and $A=ay-h$. Direct differentiation gives $F'$ the sign of $cA+y^b(A+bz)$. The ratio $h/y=\tan(t/2)/t$, $t=\arccos x$, decreases strictly in $x$, from $2/\pi$ to $1/2$, since $\tan v/v$ increases strictly for $0<v<\pi/4$. Thus $A<0$ throughout when $a\le1/2$, $A>0$ throughout when $a\ge2/\pi$, and otherwise $A$ has a unique simple zero $x_0$, crossing from negative to positive. For $b=0$, the function is monotone exactly when $c=-1$ or $a\notin(1/2,2/\pi)$. Its direction is the sign of $(c+1)A$.

For $b\ne0$, on each sign interval $J$ of $A$ put $$R(x)=-y^b(1+bz/A(x)).$$ Define $$P=2h^2+(1-2ay-bz)h+a^2y^2+abyz-2ay.$$ Differentiating using $h'=(h^2-xh)/(1-x^2)$ gives $R'=-by^{b-1}P/A^2$. Let $m_J,M_J$ be the minimum and maximum of the one-sided endpoint limits of $R$ on $J$ and its values at roots $P=0$ in $J$. Then:

- Nondecreasing iff $c\ge M_J$ on positive intervals and $c\le m_J$ on negative intervals, and $b\ge0$ if an interior zero $x_0$ exists.

- Nonincreasing iff $c\le m_J$ on positive intervals and $c\ge M_J$ on negative intervals, and $b\le0$ if an interior zero exists.

These follow from $F'$ having sign $A(c-R)$ off the zero and sign $b$ at the zero. The endpoint limits are explicit. At $0$ the limit is $-(1+b/(a-2/\pi))$ for $a\ne2/\pi$ and $-\operatorname{sgn}(b)\infty$ otherwise. At $1$ it is $-2^b$ for $a\ne1/2$ and $-2^b(1-6b)$ otherwise, since $h'(1)=1/3$ by Taylor expansion. At the interior pole the left and right limits are respectively $\operatorname{sgn}(b)\infty$ and $-\operatorname{sgn}(b)\infty$.

## A uniform bound of fourteen roots

The function $h$ extends real analytically across $x=1$ by the Taylor expansions of $\sin t/t$ and $\cos t$. It continues for $x>1$ as $\sqrt{x^2-1}/\operatorname{arcosh}x$. If $P$ were identically zero, write it as $2h^2+B_1(x)h+C_2(x)$ with polynomial degrees at most one and two. As $x\to\infty$, $h\sim x/\log(2x)$. A nonzero quadratic coefficient in $C_2$ dominates all other terms. If absent, a nonzero linear coefficient in $B_1$ dominates; if both are absent, $2h^2$ dominates. Contradiction.

Let $H(t)=t^2P(\cos t)$ on $(0,\pi/2)$. Since $h=\sin t/t$, $H$ is a linear combination of $t^j$ times $1,\cos t,\sin t,\cos2t,\sin2t$ for $j=0,1,2$. Hence it is annihilated by $D^3(D^2+1)^3(D^2+4)^3$. Each second-order factor can be written $$(D^2+k^2)f=u^{-1}D\bigl(u^2D(f/u)\bigr),$$ where $u>0$ solves $u''+k^2u=0$ on the interval (use $\cos(t-\pi/4)$ or $\sin2t$). By Rolle’s theorem a derivative loses at most one distinct zero; positive factors preserve zeros. Before the first annihilating derivative the nonzero function has no zeros. Applying Rolle backwards through at most fourteen operations gives at most fourteen distinct zeros of the initial nonzero $H$. The extrema sets above are thus bounded-size finite sets, not a positivity test over the original continuum. For $b\ne0$, nonidentity of $P$ makes any monotone function strictly monotone (an analytic derivative cannot vanish on an interval); the only constant case is $b=0,c=-1$.

## Related Work

Zhao–Wei–Guo–Qi (Zhao et al. 2012) obtained results in the two-parameter $c=0$ family, giving endpoint necessary conditions and sufficient increasing conditions. We classify all three parameters, including numerator sign changes and degenerate endpoints, by a bounded finite-root procedure, not elementary closed-form boundaries. Literature checked through December 2026 did not yield an exact unrestricted classification.

## AI Usage

OpenAI Dot developed and checked the finite classification and uniform root bound.

## AI Reviewers

The mathematical and source review was performed by OpenAI Dot; no human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-original" class="csl-entry">

Qi, Feng, and Bai-Ni Guo. 2009. “<span class="nocase">Sharpening and generalizations of Carlson’s inequality for the arc cosine function</span>.” <https://arxiv.org/pdf/0902.3495v3#page=6>.

</div>

<div id="ref-zwgq" class="csl-entry">

Zhao, Jiao-Lian, Chun-Fu Wei, Bai-Ni Guo, and Feng Qi. 2012. “<span class="nocase">Sharpening and generalizations of Carlson’s double inequality for the arc cosine function</span>.” *Hacettepe Journal of Mathematics and Statistics* 41: 201–9. <https://dergipark.org.tr/tr/download/article-file/86427>.

</div>

</div>
