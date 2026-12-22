# The question

Write $L=(b-a)/(\log b-\log a)$. In Open Problem 2, Matejíčka (Matejíčka 2018, sec. 3.5) asks for the best constants $b_0,b_1>0$ such that $$(b-L)\psi(b)+(L-a)\psi(a)<(b-a)\psi(\sqrt{ab})\qquad(0<a<b\le b_0)$$ and the strict reverse inequality holds when $b_1\le a<b$. Here $\psi$ is the digamma function. We show that the largest $b_0$ is the unique positive $B$ with $5\psi'(B)+3B\psi''(B)=0$. Alzer and Kwong (Alzer and Kwong 2023, Theorem 1.1) previously proved that the least $b_1$ is exactly the same $B$, approximately $0.5615594$. Both endpoints are included in their respective inequalities.

# The critical point

Let $\rho(x)=-x\psi''(x)/\psi'(x)$. By the trigamma Laplace formula, this is the mean of $s$ under a density proportional to $s e^{-s}/(1-e^{-s/x})$. For $x_2>x_1$ the ratio of these two unnormalized densities (second / first) strictly decreases in $s$: its log derivative is $1/[x_1(e^{s/x_1}-1)]-1/[x_2(e^{s/x_2}-1)]<0$, since $z/(e^z-1)$ decreases. The covariance identity therefore gives strict decrease of $\rho$. As $x\downarrow0$ its limit is $2$ by dominated convergence (bound using $x\le1$); as $x\to\infty$, divide the density by $x$ and use $u/(1-e^{-u})\le1+u$, giving limit $1$. Hence $B$ exists and is unique. To show $B<1$, observe $\sum_{n\ge0}(5n-1)/(n+1)^3>0$: terms $n=0,\ldots,3$ already give a positive sum and all later terms are positive. This is equivalent to $\rho(1)<5/3$ by polygamma series.

Write $a=xe^{-h}, b=xe^h$. The weight on $\psi(b)$ after dividing by $b-a$ is $(1+\coth h-1/h)/2$. Taylor expanding the normalized defect (left side minus right side divided by $b-a$) at $h=0$ gives $x\psi'(x)[5/3-\rho(x)]h^2/2+O(h^4)$. Choosing any $x$ strictly between a proposed improved endpoint and $B$ gives the wrong sign on a sufficiently narrow interval.

# The upper cutoff

Set $a=bz^2,\ g=\sqrt{ab}=bz,\ v=-\log z>0,\ \ell=L/b=z\sinh(v)/v$. In the series $\psi(x)=-\gamma+\sum_{n\ge0}(1/(n+1)-1/(n+x))$, the defect summand is $$\frac{(a+b-g-L)n+ab-gL}{(n+a)(n+b)(n+g)}.$$ At $n=0$ it is strictly negative. Dividing by its absolute value, the defect has the sign of $$-1+\sum_{n\ge1}\frac{z^2(uH-z)}{(u+z^2)(u+1)(u+z)},\qquad
 u=n/b,\quad H=\frac{a+b-g-L}{L-g}
 =\frac{2(\cosh v-1)}{\sinh(v)/v-1}-1.$$ Here $u>1$. We show $H\sqrt z\le4+z^{3/2}$. For $D=\sinh(v)/v-1$, $H=1+2vD'/D$; also $D/v^2=\int_0^1(1-t)^2\cosh(vt)\,dt/2$. Therefore $H\le5+2v\tanh v$. The second derivative of $4e^{v/2}+e^{-v}$ is $e^{v/2}+e^{-v}\ge(3/2)2^{1/3}>1.8$, giving a strict lower bound $5+v+0.9v^2$. This dominates $5+2v\tanh v$ on $v\le10/11$ by $\tanh v\le v$, on $8/9\le v\le10/9$ by $\tanh v<0.9$, and on $v\ge10/9$ by $\tanh v\le1$. The middle bound follows from $e^{20/9}<e^{5/2}<3^{5/2}<19$.

Consequently $z^2(uH-z)<z^{3/2}(5u-1)$: use $u z^{3/2}-z^{3/2}\le u-1$. Weighted AM–GM gives $u+z^j\ge(u+1)z^{j/(u+1)}$ for $j=1,2$, so the denominator is at least $(u+1)^3z^{3/2}$. Whether its numerator is negative or nonnegative, each summand is strictly less than $(5u-1)/(u+1)^3$. Finally $$-1+\sum_{n\ge1}\frac{5(n/b)-1}{(n/b+1)^3}
 = b^2\sum_{n\ge0}\frac{5n-b}{(n+b)^3}
 = b^2\psi'(b)[5-3\rho(b)]\le0.$$ The strictly smaller original defect is negative, proving the other endpoint. No numerical sign check is used.

# Related Work

Chu, Zhang and Tang (Chu, Zhang, and Tang 2008) obtained the forward inequality for $b>a\ge2$, and Matejíčka (Matejíčka 2018) proved the reverse inequality for $0<a<b\le0.4$. Alzer and Kwong (Alzer and Kwong 2023) obtained the exact forward cutoff and an arithmetic-mean companion inequality; the latter does not give the requested geometric-mean reverse cutoff.

# AI Usage

OpenAI Dot developed the normalized digamma-series comparison and analytic bounds, checked the original question and the earlier forward-cutoff theorem, and drafted the note.

# AI Reviewers

A separate OpenAI Dot reviewer verified the normalized series, the three-range hyperbolic bound, strict comparison at the endpoint, and the division between the new reverse inequality and the previously solved forward inequality.





Alzer, Horst, and Man Kam Kwong. 2023. “Mean Value Inequalities for the Digamma Function.” *Analysis Mathematica* 49: 1–17. <https://doi.org/10.1007/s10476-023-0206-6>.





Chu, Yuming, Xiaoming Zhang, and Xiaomin Tang. 2008. “An Elementary Inequality for Psi Function.” *Bulletin of the Institute of Mathematics, Academia Sinica (New Series)* 3 (3): 373–80.





Matejíčka, Ladislav. 2018. “Notes on Three Conjectures Involving the Digamma and Generalized Digamma Functions.” *Journal of Inequalities and Applications*, 342. <https://doi.org/10.1186/s13660-018-1936-z>.




