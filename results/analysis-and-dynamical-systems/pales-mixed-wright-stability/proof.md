# The question

Let $I$ be an open real interval, let $\delta,\varepsilon\ge0$, and let $f:I\to\mathbb R$. Assume, for every $x,y\in I$ and $0\le t\le1$, $$f((1-t)x+ty)+f(tx+(1-t)y)
 \le f(x)+f(y)+4\delta+4\varepsilon t(1-t)|x-y|.
 \label{eq:wright}$$ In Problem 4 at the 2001 Złockie meeting (Páles 2001, 21), Páles asks whether $f=A+g+h+l$,

> where $A$ is additive, $g$ is convex, $h$ is bounded and $l$ is Lipschitz?



**Theorem 1**. *Such a decomposition exists with $A:\mathbb R\to\mathbb R$ additive, $g$ convex on $I$, $\|h\|_\infty\le 2\delta$, and $\operatorname{Lip}(l)\le4\varepsilon$.*



The question is qualitative; the constants here are not asserted to be best possible.

# Proof via reduction

First remove the additive part. Exhaust $I$ by nested, nonempty, relatively compact open intervals $J$. On each $J$ the error in <a href="#eq:wright" data-reference-type="eqref" data-reference="eq:wright">[eq:wright]</a> is bounded by $4\delta+\varepsilon\operatorname{diam}J$. By Mrowiec’s uniform stability theorem (Mrowiec 2003) and Ng’s decomposition of exact Wright-convex functions (Ng 1987; Páles 2020), there is an additive $A_J:\mathbb R\to\mathbb R$ such that $f-A_J$ is the sum of a convex and a bounded function on $J$. Subtract $A_J(1)x$ from $A_J$, adding it to the convex term. Two resulting maps differ on the smaller interval by a locally bounded function, since finite convex functions are continuous there. Their difference is additive and hence linear; its value at $1$ is zero. Thus one additive $A$ works throughout $I$, and $u=f-A$ is locally bounded. The two inner arguments in <a href="#eq:wright" data-reference-type="eqref" data-reference="eq:wright">[eq:wright]</a> sum to the two outer ones, so $u$ satisfies the same inequality.

Write $\Delta_hu(a)=u(a+h)-u(a)$. Substituting outer endpoints $a,a+h+k$ in <a href="#eq:wright" data-reference-type="eqref" data-reference="eq:wright">[eq:wright]</a> gives $$\Delta_hu(a)-\Delta_hu(a+k)\le E(h,k),\qquad
 E(h,k)=4\delta+4\varepsilon\frac{hk}{h+k}.$$



**Lemma 1**. *Suppose this difference inequality holds for all admissible positive $h,k$ and a locally bounded $u$, with $E$ symmetric, nonnegative and nondecreasing in each argument. Then $u(x+h)$ is at most the value of the chord from $x$ to $x+h+k$ plus $E(h,k)$.*





*Proof.* Set $L=h+k$. Translate $x$ to zero and subtract the chord, leaving a bounded function $U$ on $[0,L]$ with $U(0)=U(L)=0$ and unchanged difference inequality. For the rotation $R(s)=(s+h)\bmod L$ of $[0,L)$ we have $$U(R(s))-U(s)\ge U(h)-E(h,k).$$ Indeed, for $0<s<k$ compare $\Delta_hU(0)$ with $\Delta_hU(s)$; for $s=0$ the assertion is immediate. For $k\le s<L$ compare $\Delta_kU(s-k)$ with $\Delta_kU(h)=-U(h)$, at separation $L-s\le h$, and note $R(s)=s-k$. Sum along $n$ iterates of $R$ starting at zero. The telescoping sum is bounded above independently of $n$, so $U(h)\le E(h,k)$. ◻



The present $E$ satisfies the lemma’s hypotheses. With $h=t|x-y|$ and $k=(1-t)|x-y|$ it gives $$u((1-t)x+ty)\le (1-t)u(x)+tu(y)+4\delta+4\varepsilon t(1-t)|x-y|.$$ For $x>y$ use symmetry, and the endpoints are immediate. Apply Páles’s decomposition theorem for this ordinary, one-sided inequality (Páles 2003, Cor. 4): for error $D+Et(1-t)|x-y|$ it gives a convex function, a bounded term of norm at most $D/2$, and a Lipschitz term of Lipschitz constant at most $E$. Substitution proves the theorem.

# Related work and scope

On bounded intervals Mrowiec’s theorem already gives the qualitative conclusion: the full error has a constant bound. That reasoning loses the separate bounds on the two errors and fails on unbounded intervals. Here Mrowiec and Ng are used locally only; the rotation and Páles’s one-sided theorem give the global conclusion. No measurability or boundedness is imposed on the original $f$.

The decomposition on arbitrary open intervals was already established in [Note 600](https://mathnotslop.github.io/notes/pales-approximate-wright/) (22 December 2026). This companion refines the separate error bounds; it is not a second historical answer.

# AI Usage

OpenAI Dot developed the common additive correction and the rotation argument, checked the historical formulation and the constants in the reduction, and prepared this note.

# AI Reviewers

A separate OpenAI Dot review checked the source question, compatibility of the local corrections, both rotation cases and the use of the one-sided decomposition theorem. No human or proof-assistant verification is claimed.





Mrowiec, J. 2003. “On the Stability of Wright-Convex Functions.” *Aequationes Mathematicae* 65: 158–64. <https://doi.org/10.1007/s000100300010>.





Ng, C. T. 1987. “Functions Generating Schur-Convex Sums.” In *General Inequalities 5*, 80:433–38. International Series of Numerical Mathematics. Birkhäuser.





Páles, Zsolt. 2001. “Problem 4.” In *Report of the 8th International Conference on Functional Equations and Inequalities*, 21. Złockie, Poland.





———. 2003. “On Approximately Convex Functions.” *Proceedings of the American Mathematical Society* 131: 243–52. <https://doi.org/10.1090/S0002-9939-02-06552-8>.





———. 2020. “An Elementary Proof for the Decomposition Theorem of Wright Convex Functions.” *Annales Mathematicae Silesianae* 34: 142–50. <https://doi.org/10.2478/amsil-2020-0010>.




