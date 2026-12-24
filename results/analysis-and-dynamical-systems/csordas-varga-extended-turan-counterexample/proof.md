# Proof

## The question

 In Open Problem 3.4, p. 227
of Csordas and Varga [@cv], the authors ask whether strict concavity of
$\log K(\sqrt{t})$, $t>0$, implies the extended Turán inequalities
(3.10) for kernels satisfying (2.1) and (3.1). These hypotheses include
real positive even integrable $K$, super-Gaussian tails, strict decrease
on the positive real axis, and analyticity in a strip. Write
$$\gamma_j=\frac{j!}{(2j)!}\int_{\mathbb R}t^{2j}K(t)\,dt,\qquad
 \Delta(n;m)=\frac{(-1)^n}{(2n)!}\sum_{k=0}^{2n}(-1)^k
 \binom{2n}{k}\gamma_{m+k}\gamma_{m+2n-k}.$$ The proposed inequalities
are $\Delta(n;m)\ge0$.

::: theorem
**Theorem 1**. *For each pair of integers $n\ge2$, $m\ge0$, there exists
an admissible $K$ with strictly concave $\log K(\sqrt{t})$ and
$\Delta(n;m)<0$. In particular $K(t)=\exp(-t^2-10^{-10}t^8)$ violates
the inequality at $n=2,m=0$.*
:::

The source's first Turán inequality, $n=1$, is already proved in their
Theorem 3.12; the zero-order inequality is trivial. -2.8ex -0.8ex -.2ex
1.45ex .2exGaussian first variation Let $d=2n$ and take a polynomial $V$
of positive leading coefficient and degree at least two, with
$V(0)=V'(0)=0$ and $V''(s)>0$ for $s>0$. For $\epsilon>0$,
$$K_\epsilon(t)=e^{-t^2-\epsilon V(t^2)}$$ is positive even entire,
strictly decreasing for $t>0$, and super-Gaussian; moreover
$\log K_\epsilon(\sqrt{s})=-s-\epsilon V(s)$ is strictly concave. The
coefficients are $$\gamma_j=\sqrt{\pi}\,4^{-j}a_j(\epsilon),
 \quad a_j(\epsilon)=\mathbb E e^{-\epsilon V(S_j)},
 \quad S_j\sim\operatorname{Gamma}(j+1/2,1).$$ Here Gamma uses shape and
rate. At $\epsilon=0$, all $a_j=1$ and the right derivative is
$a'_j(0)=-P_j$, $P_j=\mathbb E V(S_j)$, by dominated convergence using
the nonnegative polynomial. Thus $\Delta(n;m)|_{\epsilon=0}=0$ for
$n\ge1$, and its derivative equals
$$\left.\frac{d}{d\epsilon}\Delta(n;m)\right|_{0^+}
 =\frac{2\pi\,4^{-(2m+d)}}{d!}(-1)^{n+1}D^dP(m),$$ where $D^d$ is the
$d$th forward difference. This follows by symmetry of the two derivative
terms, since $d$ is even. -2.8ex -0.8ex -.2ex 1.45ex .2exChoosing the
direction of perturbation If $n\ge2$ is even, use $V(s)=s^d$. The Gamma
moment formula gives $P_j=(j+1/2)_d$, where the subscript is the rising
factorial; $D^d P=d!$. The derivative is strictly negative.

If $n\ge3$ is odd, set $$V(s)=s^{d+1}-A s^d+B s^2,\qquad
 A=(d+1)(m+d+1/2)+1.$$ Let $R=A(d-1)/(d+1)$ and choose
$B=1+A d(d-1)R^{d-2}/2$. For $s\ge R$ the highest two terms of $V''$
have nonnegative sum, and for $0\le s\le R$ their sum is bounded below
by $-A d(d-1)R^{d-2}$. Thus $V''\ge2$ on $[0,\infty)$. The
finite-difference identity $$D^d(x)_r=r(r-1)\cdots(r-d+1)(x+d)_{r-d}$$
follows by induction from $D(x)_r=r(x+1)_{r-1}$. Since $d\ge6$, the
quadratic term is annihilated. Therefore
$$D^dP(m)=(d+1)!(m+d+1/2)-A d!=-d!,$$ again giving strictly negative
first variation. In both cases all sufficiently small positive
$\epsilon$ violate the specified inequality. -2.8ex -0.8ex -.2ex 1.45ex
.2exAn explicit witness For $n=2,m=0,V(s)=s^4$, let
$$H(\epsilon)=\sum_{k=0}^4(-1)^k\binom{4}{k}a_k(\epsilon)a_{4-k}(\epsilon).$$
Then $H(0)=0,H'(0)=-48$. For $\epsilon\ge0$ and $j\le4$ the Gamma
moments give $0<a_j\le1$, $|a'_j|\le12^4$, and $|a''_j|\le12^8$. Product
differentiation gives $|H''|\le64\cdot12^8$. Hence for
$\epsilon=10^{-10}$,
$$H(\epsilon)\le\epsilon(-48+32\cdot12^8\epsilon)<0.$$ This proves the
asserted explicit counterexample without numerical integration.

#### Scope.

This is a negative answer to the exact question about the binomial
extended inequalities, with a separate witness for every prescribed
order and shift. It is not a statement that one kernel violates all
inequalities at once, does not contradict the first Turán inequality,
and does not concern the other open problems or the Riemann hypothesis.

#### AI Usage.

OpenAI Dot developed the Gaussian first variation, all-order
perturbation witnesses and explicit rational bound.

#### AI Reviewers.

Independent mathematical and primary-source review checked the Gamma
normalization, finite differences, positivity and the source's exact
question.
