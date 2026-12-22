#### Original question.

For positive inputs let $L(x,y)=(y-x)/(\log y-\log x)$, with $L(x,x)=x$. Kominek (“Report of Meeting: The Fourth Debrecen–Katowice Winter Seminar on Functional Equations and Inequalities” 2004, Problem 3, p. 74) writes: *The question is whether every continuous function $f$ fulfilling (1) has to be convex in the usual sense.* Here (1) is $f(L(x,y))\le L(f(x),f(y))$ for every $x,y>0$, with $f:(0,\infty)\to(0,\infty)$.

#### Counterexample.

Put $g(x)=x/(1+x)$, $\varepsilon=1/1000$ and $f(x)=x+1+\varepsilon g(x)$. Positivity and strict increase are immediate, and $f''(x)=-2\varepsilon/(1+x)^3<0$. We prove $f(L(x,y))<L(f(x),f(y))$ when $0<x<y$; symmetry and the diagonal give the rest.

Use the representation $L(a,b)=\int_0^1 a^t b^{1-t}\,dt$. For $0<a\le b$ put $u=\log(b/a)$. The common translation derivative of $L$, minus one, is the integral of $$B_t(u)=t e^{(1-t)u}+(1-t)e^{-tu}-1 .$$ Since $B_t(0)=0$ and $B_t'(u)=t(1-t)(e^{(1-t)u}-e^{-tu})\ge t(1-t)^2u$, this derivative of $L$ is at least $1+u^2/24$. Put $d=y-x$ and $s=1+x$. Along the whole common shift of size one the log-ratio is at least $\log(1+d/s)$. Consequently $$\tag{1}
 L(x+1,y+1)-L(x,y)-1 \ge \frac{(\log(1+d/s))^2}{24}.$$ If $d\ge s$, the right side is at least $(\log 2)^2/24\ge 1/96>\varepsilon$. Monotonicity then gives $L(f(x),f(y))\ge L(x+1,y+1)>f(L(x,y))$ because $0<g<1$.

Suppose $d\le s$. First translate $x+1,y+1$ together by $\varepsilon g(x)$, increasing their mean by at least $\varepsilon g(x)$. Then raise the larger input by $\varepsilon\Delta g$, where $\Delta g=g(y)-g(x)\le d/s^2$. Throughout this second change the inputs $a,b$ satisfy $\log(b/a)\le(1+\varepsilon)d/s$ since $a\ge s$ and $b-a\le d+\varepsilon\Delta g$. Also $$\partial_b L(a,b)=\int_0^1(1-t)e^{-tu}\,dt\ge \frac12-\frac u6.$$ The two changes therefore increase the mean by at least $$\varepsilon\frac{g(x)+g(y)}2-\frac{\varepsilon(1+\varepsilon)d^2}{6s^3}.$$ On the other hand $L(x,y)\le(x+y)/2$ by weighted AM–GM integrated in $t$. Using monotonicity of $g$ and the Taylor bound $|g''|\le 2/s^3$ on $[x,y]$ gives $$g(L(x,y))\le g((x+y)/2)\le \frac{g(x)+g(y)}2+\frac{d^2}{4s^3}.$$ As $\log(1+d/s)\ge d/(2s)$, (1) leaves $$L(f(x),f(y))-f(L(x,y))
 \ge \frac{d^2}{96s^2}
 -\varepsilon\left(\frac14+\frac{1+\varepsilon}6\right)\frac{d^2}{s^3}>0.$$ This completes the proof on the full half-line.

# Related Work

Páles’s Remark 4, immediately after the question, gives a necessary transformed convexity condition for twice continuously differentiable logarithmic-mean convex functions. Zgraja (Zgraja 2005, sec. 2, p. 8) still states the general implication as unknown. His theorems 6 and 7 establish ordinary convexity for a decreasing function, or when $f(x)/x$ is increasing, respectively. Neither applies here: $f$ is increasing and $f(x)/x=1+1/x+\varepsilon/(1+x)$ is decreasing. This note does not answer the separate problems about logarithmic-mean affinity or localization.

# AI Usage

An OpenAI research agent found the strictly concave perturbation and proved the translation and perturbation estimates for both pair ranges.

# AI Reviewers

A separate OpenAI research agent verified the original question, all analytic estimates and the strict comparisons, and checked the closer 2005 result and later literature.





“Report of Meeting: The Fourth Debrecen–Katowice Winter Seminar on Functional Equations and Inequalities.” 2004. Annales Mathematicae Silesianae 18 (2004). <https://journals.us.edu.pl/index.php/AMSIL/article/download/14092/10811/40161>.





Zgraja, Tomasz. 2005. “On Continuous Convex or Concave Functions with Respect to the Logarithmic Mean.” *Acta Universitatis Carolinae. Mathematica Et Physica* 46 (1): 3–10. <https://dml.cz/manakin/handle/10338.dmlcz/142741>.




