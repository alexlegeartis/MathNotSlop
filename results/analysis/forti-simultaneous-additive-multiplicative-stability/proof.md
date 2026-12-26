# Simultaneous approximate additivity and multiplicativity can be unstable

Forti (1995), [§7, p. 184](https://gdz.sub.uni-goettingen.de/fulltext/PPN356261603_0050/00000188?_format=xml), asks about the simultaneous inequalities
\[
\|f(x+y)-f(x)-f(y)\|\leq\delta_1(\|x\|+\|y\|),\qquad
\|f(xy)-f(x)f(y)\|\leq\delta_2\|x\|\|y\|.
\]
Ebanks (1996), p. 169, explicitly asks whether some additive multiplicative $h$ must satisfy $\|f(x)-h(x)\|\leq M\|x\|$ for a finite constant $M$.

**Counterexample.** Let $N$ be a nonzero square-zero element of a unital complex normed algebra $B$, for instance the matrix unit $E_{12}$ in $M_2(\mathbb C)$. Set $f(z)=z(1+\epsilon \log |z|N)$ for $z\ne0$, and $f(0)=0$. This is continuous, unital and exactly multiplicative by $N^2=0$. For $L(z)=z\log|z|$ and $R=|x|+|y|>0$, the additive defect scales by $R$ because $\log R$ terms cancel. The normalized inputs and their sum have modulus at most one, so $|L(x+y)-L(x)-L(y)|\le 3R/e$. Choosing $0<\epsilon\le e\delta_1/(3\|N\|)$ gives the source's additive bound. But any additive map $h$ satisfies $h(n)=nh(1)$, yielding
\[
\|f(n)-h(n)\|/n\ge \epsilon\|N\|\log n-\|1-h(1)\|\to\infty.
\]
Thus even the weak relative conclusion fails, with multiplicative defect zero.

**Finite-dimensional classification.** A finite-dimensional unital associative complex normed algebra is a stable target for the source's weak conclusion, over all normed domain algebras, exactly when it is a finite product of copies of $\mathbb C$.

For scalar $f$, let $M=\sup_{z\ne0}|f(z)|/\|z\|$. If finite, the multiplicative inequality at $x=y=z$ gives $M^2\le M+\delta_2$, hence $M\le c=(1+\sqrt{1+4\delta_2})/2$, with approximation $h=0$. If infinite, let $D(x,y)=f(xy)-f(x)f(y)$. Associativity gives $D(x,y)f(z)=-D(xy,z)+D(x,yz)+f(x)D(y,z)$. Its modulus is at most $\delta_2(2\|x\|+|f(x)|)\|y\|\|z\|$. Divide by $\|z\|$ along an unbounded-ratio sequence to get $D=0$. Exact multiplicativity then gives
\[
[f(x+y)-f(x)-f(y)]f(z)=f(xz+yz)-f(xz)-f(yz),
\]
bounded by $\delta_1(\|x\|+\|y\|)\|z\|$; hence exact additivity too. This scalar dichotomy has a prior 2015 general-domain formulation by Ansari-Piri, Shayanpour and Heidarpour. Apply it in each coordinate for $B=\mathbb C^m$, and use finite-dimensional norm equivalence. Conversely, a nonzero radical in a finite-dimensional algebra contains a nonzero square-zero element by nilpotence. If its radical is zero, Wedderburn–Artin gives a product of complex matrix algebras, and any nonscalar factor contains a square-zero matrix unit. The counterexample applies.

**Sharp scalar weak bound.** For $\delta_1>0$, $\delta_2\ge0$, the upper bound $c$ is sharp. Set $f(z)=cz e^{i\theta\log|z|}$ for $z\ne0$ and zero otherwise. The multiplicative error is exactly $\delta_2|xy|$; scaling and $|e^{i\theta\log r}-1|\le\theta|\log r|$ give additive error at most $3c\theta R/e$. Take small $\theta>0$. The numbers $f(n)/n$ are dense on the circle of radius $c$ because one can round $e^{(\alpha+2\pi j)/\theta}$ to integers. Any additive $h(n)/n=h(1)$ therefore has supremum relative error at least $c$; the zero map attains it.

Ebanks's earlier affirmative result assumes multiplicative norms; the later scalar dichotomy is credited. The finite-dimensional target classification is a companion to the general negative, not a claim about all infinite-dimensional targets. See the [PDF](note.pdf) and [bibliography](refs.bib).

