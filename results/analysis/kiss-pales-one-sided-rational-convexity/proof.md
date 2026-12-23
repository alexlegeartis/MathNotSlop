Given an interval $I$ and $0<t<1$, consider the one-sided test $$\label{eq:test}
 f((1-t)x+ty)\le(1-t)f(x)+tf(y)\qquad(x<y,\ x,y\in I).$$ Lewicki and Olbryś (Lewicki and Olbryś 2014) showed that the two endpoint orders can behave differently for transcendental $t$. Kiss and Páles (Kiss and Páles 2016, Introduction) asked whether this can happen for rational or, more generally, algebraic weights; even $1/3$ was singled out. The original paper places $t$ on the left endpoint, equivalent to replacing $t$ by $1-t$ throughout. A 2026 paper on the equality problem (Kiss and Koroknai 2026) still lists the algebraic inequality problem as open.



**Theorem 1**. *Let $0<a<b$ be relatively prime integers. If $f:I\to\mathbb R$ satisfies <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> for $t=a/b$, it satisfies <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> at every rational weight in $(0,1)$, in either endpoint order.*



Put $R=\mathbb Z[1/b]$. On an affine grid $D=c+v R$ ($v>0$), an affine change of coordinates reduces questions about relative continuity to $D=R$. We prove local boundedness and continuity at its points interior to $I$.



**Lemma 1**. *$f$ is locally bounded above on $R\cap\operatorname{int}(I)$ in its relative topology.*





*Proof.* Fix $s\in R\cap\operatorname{int}(I)$, choose $\rho>0$ with $[s-2\rho,s+2\rho]\subset I$, and choose $h=b^{-m}$ so small that $\sum_{n\ge0}bhb^{-n}<\rho$. Write $h_n=hb^{-n}$, put $J_0=[s-2\rho,s+2\rho]$, and obtain $J_{n+1}$ from $J_n$ by deleting a margin of length $bh_n$ at each end. All contain $[s-\rho,s+\rho]$.

Let $B$ be the maximum of $f$ on the finite nonempty set $h\mathbb Z\cap J_0$ (choose $m$ large enough). Suppose $f\le B$ on $h_n\mathbb Z\cap J_n$. For $z=jh_n/b\in J_{n+1}$ take $0\le k<b$ with $ak\equiv j\bmod b$. Then $p=(j-ak)/b$ is an integer and $$z=(1-t)p h_n+t(p+k)h_n.$$ Both coarse points lie within $bh_n$ of $z$, hence in $J_n$. If $k>0$, apply <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a>; if $k=0$, use the coarse bound directly. Induction and $\bigcup_n h_n\mathbb Z=R$ prove the claim. ◻





**Lemma 2**. *$f$ is continuous on $R\cap\operatorname{int}(I)$ in the relative topology.*





*Proof.* Use an integer walk $S$ that jumps $-a$ with probability $1-t$ and $b-a$ with probability $t$. It is irreducible since $\gcd(a,b-a)=1$ and the jumps have opposite signs. It is recurrent: when started at zero, $$\Pr(S_{bn}=0)=\binom{bn}{an}t^{an}(1-t)^{(b-a)n}
 \asymp n^{-1/2}$$ by Stirling’s formula. The expected number of visits to zero is infinite, so the probability of a return is one (successive returns otherwise give a geometric count). Irreducibility then makes the probability of ever hitting zero equal to one from every integer.

Fix $s\in R\cap\operatorname{int}(I)$, and choose $B$ bounding $f$ on a relative neighborhood. For either starting state $e=\pm1$ write $p_N(e)$ for the probability of hitting zero before exiting $[-N,N]$; $p_N(e)\to1$. Let $h\in R$ be positive and sufficiently small that all points $s+jh$, $|j|\le N+b+2$, lie in that neighborhood. At each integer $j$ before stopping, <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> says that $f(s+jh)$ does not exceed its mean after one jump. Stop on hitting zero or exiting $[-N,N]$. The stopped chain has a finite state set, the stopping time is almost surely finite, and every value is real. Iterating the inequality and passing to the stopped limit gives $$f(s+eh)\le p_N(e)f(s)+(1-p_N(e))B.$$ Centering the same walk at $s+eh$ and starting it at $-e$ yields $$f(s)\le p_N(-e) f(s+eh)+(1-p_N(-e))B.$$ For each $N$ these inequalities hold for all sufficiently small $h$. Letting $N\to\infty$ proves the two one-sided limits along $R$ equal $f(s)$. ◻





*Proof of Theorem <a href="#thm:main" data-reference-type="ref" data-reference="thm:main">1</a>.* Fix $x<y$ and a rational $u=m/q\in(0,1)$. Choose the affine grid $D=x+((y-x)/q)R$, which contains $x,y$ and $z=(1-u)x+uy$. Subdivide $[x,y]$ repeatedly at the point <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a> tests in each interval. All subdivision vertices belong to $D$, and induction bounds $f$ at each vertex by the affine chord through $(x,f(x))$ and $(y,f(y))$. The largest interval length shrinks by the factor $\max(t,1-t)<1$ at each step. Passing to $z$ along vertices by relative continuity proves the claimed inequality. Since $1-u$ is rational too, this includes the reversed ordering. ◻



The finite-valued assumption allows the finite coarse bound and cannot simply be dropped; Kiss and Páles give related extended-real counterexamples. The proof does not treat irrational algebraic weights. It also does not imply ordinary continuity: discontinuous additive functions satisfy every rational-weight test with equality.

#### AI Usage.

OpenAI Dot found the bounded-grid argument and the integer-walk argument, combined them, and checked the question and its scope against the primary literature.

#### AI Reviewers.

A second OpenAI Dot agent independently checked the finite coarse-grid bound, the recurrence and stopped inequalities in both directions, and the final affine-grid argument for all rational weights. No human or proof-assistant verification is claimed.





Kiss, Tibor, and Dóra Koroknai. 2026. “Non-Symmetrically $t$-Affine Functions Revisited.” <https://arxiv.org/abs/2604.26699>.





Kiss, Tibor, and Zsolt Páles. 2016. “Implications Between Generalized Convexity Properties of Real Functions.” *Journal of Mathematical Analysis and Applications* 434: 1852–74. <https://doi.org/10.1016/j.jmaa.2015.10.009>.





Lewicki, Michał, and Andrzej Olbryś. 2014. “On Non-Symmetric $t$-Convex Functions.” *Mathematical Inequalities and Applications* 17 (1): 95–100. <https://doi.org/10.7153/mia-17-06>.




