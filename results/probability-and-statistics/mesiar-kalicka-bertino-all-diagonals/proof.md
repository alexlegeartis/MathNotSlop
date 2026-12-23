# The prescribed lower bound

An admissible $n$-diagonal is a nondecreasing $n$-Lipschitz function $\delta:[0,1]\to[0,1]$ satisfying $\delta(0)=0$, $\delta(1)=1$ and $\delta(t)\le t$. Its Bertino bound is $$B_\delta(x)=\max_{\min_i x_i\le t\le\max_i x_i}
    \left\{\delta(t)-\sum_{i=1}^{n}(t-x_i)_+\right\}.$$ The problem concerns this *specific function*, not whether *some* copula has diagonal $\delta$.

> *Characterize all the diagonals $\delta\in\mathcal D_n$ such that $C_{n,\delta}^{\mathrm{Ber}}\in\mathcal C_n^\delta$.* (Fernández-Sánchez and Úbeda-Flores 2018, Open Problem 1, p. 143)

Here $\mathcal C_n^\delta$ consists of the joint distribution functions of $n$ uniform random variables with diagonal $\delta$. The survey traces this problem to Mesiar and Kalická (Mesiar and Kalická 2013).



**Theorem 1**. *For every $n\ge3$, $B_\delta$ is a copula if and only if $\delta$ is $n/(n-1)$-Lipschitz. No regularity beyond admissibility is required. For $n=2$ every admissible diagonal qualifies.*



The sufficient direction is known (Arias García, Meyer, and Baets 2016). The point of the theorem is necessity for arbitrary diagonals: in particular the derivative can oscillate on every interval.

# Condition on the maximum

For a Lipschitz function $g$, let $m_a(b)=\max_{a\le t\le b}g(t)$ for $b>a$. This is Lipschitz in $b$. At a differentiability point of $g$, $$(m_a)'_+(b)=(g'(b))_+
   \mathbf1_{\{g(b)=m_a(b)\}}.$$ Indeed if $g(b)<m_a(b)$ the running maximum is locally constant to the right; otherwise the maximum over $[b,b+h]$ is $g(b)+(g'(b))_+h+o(h)$.

Suppose $U$ is a vector with joint distribution function $B_\delta$ and let $S=\max_iU_i$. It has density $p=\delta'$. Write $Q_b$ for a regular conditional distribution of $U$ given $S=b$ and $g_r(t)=\delta(t)-rt$. Fix $r=1$ or $2$ and $r$ coordinate positions $I$. Because $r<n$, the defining maximum gives, for $a<b$, $$\Pr(S\le b,\ U_i\le a\ \text{for all }i\in I)
     =ra+\max_{a\le t\le b}g_r(t).$$ On differentiating using the preceding identity and disintegration, we obtain $$Q_b(U_i\le a\ \text{for all }i\in I)
  =\frac{(p(b)-r)_+}{p(b)}
       \mathbf1_{\{g_r(b)=\max_{a\le t\le b}g_r(t)\}} .
 \label{eq:q}$$ This holds simultaneously for all rational $a<b$ and all the indicated $I$, for almost every $b$ with $p(b)>0$, by countability. We may also assume $Q_b(S=b)=1$.

Fix such a differentiability point $b\in(0,1)$ with $p=p(b)>1$. Then $g_1(b)<0$: equality would be a local maximum of $g_1$ with strictly positive derivative. Since $g_1'(b)>0$, all points sufficiently close to $b$ on its left have $g_1(t)<g_1(b)$. Since $g_1(0)=0>g_1(b)$, the last point $$\alpha=\sup\{t<b:g_1(t)>g_1(b)\}$$ satisfies $0<\alpha<b$ and $g_1(\alpha)=g_1(b)$. The record event in <a href="#eq:q" data-reference-type="eqref" data-reference="eq:q">[eq:q]</a> for $r=1$ holds exactly for $a\in[\alpha,b]$. Thus each individual coordinate under $Q_b$ takes only the values $\alpha,b$, with mass $(p-1)/p$ at $\alpha$.

If $p>2$, then $g_2(\alpha)-g_2(b)=b-\alpha>0$. Choose a rational $a\in(\alpha,b)$ close to $\alpha$ with $g_2(a)>g_2(b)$. At another rational $a'$ just below $b$, however, $g_2(b)$ is the maximum on $[a',b]$, since $g_2'(b)=p-2>0$. Formula <a href="#eq:q" data-reference-type="eqref" data-reference="eq:q">[eq:q]</a> for a fixed pair thus gives probability zero that both coordinates are at most $a$, but positive probability that both are at most $a'$. These are the same event on the two-point support. We conclude that $p\le2$.

Now <a href="#eq:q" data-reference-type="eqref" data-reference="eq:q">[eq:q]</a> for $r=2$ gives probability zero that two specified coordinates are both strictly below $b$. At most one coordinate can be below $b$, but the expected number is $n(p-1)/p$. Hence $p\le n/(n-1)$. Where $p\le1$ there is nothing to prove. Integration of the almost-everywhere bound finishes necessity.

# A direct construction

Assume the slope bound and draw $S$ with distribution function $\delta$. At $S=b$ with $0<p(b)\le1$ put all coordinates equal to $b$. At $p(b)>1$, for each index $i$ give probability $(p(b)-1)/p(b)$ to the vector whose $i$th coordinate is $\alpha(b)$ and whose other coordinates are $b$. Put the remaining mass on the all-$b$ vector. This is possible exactly because $n(p(b)-1)/p(b)\le1$. Null events can be filled arbitrarily; measurability of $\alpha$ follows by taking the supremum over rational $t<b$ in its definition.

For sorted arguments $x_1\le x_2\le\cdots\le x_n$, the joint distribution function is $$\delta(x_1)+\int_{x_1}^{x_2}(p(b)-1)_+
  \mathbf1_{\{g_1(b)=\max_{x_1\le t\le b}g_1(t)\}}\,db
 =x_1+\max_{x_1\le t\le x_2}g_1(t).$$ Indeed, when $x_1<b\le x_2$ only the first coordinate can be exceptional and it must take a value at most $x_1$; for $b>x_2$ at least two coordinates would have to be exceptional. The equality is the running-maximum identity. This is precisely $B_\delta(x)$: beyond $x_2$ the penalty grows at slope at least $2$, while $\delta$ has slope at most $n/(n-1)\le2$. Taking all but one argument equal to $1$ yields $x_1+\max_{x_1\le t\le1}(\delta(t)-t)=x_1$, so every margin is uniform. This construction also proves the bivariate assertion.

# Related Work

Arias García, De Meyer and De Baets (Arias García, Meyer, and Baets 2016) proved sufficiency for every admissible diagonal and the converse for regular diagonals. Their definition requires continuity of the derivative except at countably many points, as well as an initial interval of differentiability. The question in (Fernández-Sánchez and Úbeda-Flores 2018) explicitly asks for all diagonals. The present necessity proof uses only almost-everywhere differentiability. Work on bivariate Bertino copulas and their Markov products (Kaiser and Trutschnig 2026) concerns a different question.

# AI Usage

OpenAI Dot derived the record-threshold argument for conditional one- and two-coordinate probabilities, and the maximum-based sampler. The original classification for regular diagonals and unrestricted sufficient direction are credited to their authors.

# AI Reviewers

An independent Dot agent checked the source question, the running-maximum derivatives, countable simultaneous disintegration and the two-coordinate contradiction. No human peer review or Lean formalization is claimed.





Arias García, J. J., Hans De Meyer, and Bernard De Baets. 2016. “Multivariate Bertino Copulas.” *Journal of Mathematical Analysis and Applications* 434 (2): 1346–64. <https://doi.org/10.1016/j.jmaa.2015.09.059>.





Fernández-Sánchez, Juan, and Manuel Úbeda-Flores. 2018. “Constructions of Copulas with Given Diagonal (and Opposite Diagonal) Sections and Some Generalizations.” *Dependence Modeling* 6: 139–55. <https://doi.org/10.1515/demo-2018-0009>.





Kaiser, Henrik, and Wolfgang Trutschnig. 2026. “On Bertino Copulas and the Markov Product.” *Journal of Mathematical Analysis and Applications* 561: 130572. <https://doi.org/10.1016/j.jmaa.2026.130572>.





Mesiar, Radko, and Jana Kalická. 2013. “Diagonal Copulas.” In *Aggregation Functions in Theory and in Practise*, 67–74. Springer.




