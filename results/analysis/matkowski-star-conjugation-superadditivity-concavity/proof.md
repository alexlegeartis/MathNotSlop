# Star Conjugation and Failure of Superadditivity and Concavity (2014)

[Problem 5.11, p. 554](https://www.opuscula.agh.edu.pl/vol34/3/art/opuscula_math_3432.pdf#page=32) · [Problem 5.14, p. 555](https://www.opuscula.agh.edu.pl/vol34/3/art/opuscula_math_3432.pdf#page=33) · [Original article DOI](https://doi.org/10.7494/OpMath.2014.34.3.523)

Janusz Matkowski defines star conjugation by \(h^*(t)=t h(1/t)\), \(t>0\). Let \(\varphi\) be an increasing bijection of \((0,\infty)\) satisfying

\[
 \lim_{x\downarrow0} \frac{\varphi(x)}x=0,\qquad
 \lim_{x\to\infty} \frac{\varphi(x)}x=\infty,
\]

and put \(\psi=((\varphi^{-1})^*)^{-1}\). With the additional twice differentiable, positive-derivative and positive-second-derivative assumptions, Problem 5.11 asks whether superadditivity of \(\varphi'/\varphi''\) implies that of \(\psi'/\psi''\). Problem 5.14 asks whether concavity of \(\Phi(s,t)=\varphi(\varphi^{-1}(s)+\varphi^{-1}(t))\) implies concavity of the corresponding \(\Psi\) built from \(\psi\). The latter is restated on p. 526.

**Theorem.** Both implications fail, even for strictly convex increasing \(C^2\) bijections with positive first and second derivatives satisfying the two prescribed growth conditions.

## Curvature criterion

Matkowski's Lemma 5.7 and Proposition 5.8 (pp. 551–552) give the relevant concavity criterion. For completeness, if \(F',F''>0\) and \(F\) is a \(C^2\) increasing bijection, put \(f=F^{-1}\), \(H_F=F'/F''\), \(x=f(s)\), \(y=f(t)\), \(G(s,t)=F(x+y)\), \(w=(f'(s),f'(t))^{\mathsf T}\) and \(D=\operatorname{diag}(-f''(s),-f''(t))>0\). Then

\[
 D^2G=F''(x+y)ww^{\mathsf T}-F'(x+y)D.
\]

Congruence by \(D^{-1/2}\) shows the rank-one inequality \(cww^{\mathsf T}\preceq D\) holds exactly when \(c\,w^{\mathsf T}D^{-1}w\leq1\). Since

\[
 \frac{(f'(s))^2}{-f''(s)}=H_F(x),
\]

negative semidefiniteness of the Hessian is equivalent to \(H_F(x+y)\geq H_F(x)+H_F(y)\). Joint concavity is therefore equivalent to superadditivity of \(H_F\).

## The first function

Let \(x_0=17/16\) and set

\[
 r(x)=
 \begin{cases}
 1,&0<x\leq1,\\
 1-8(x-1),&1\leq x\leq17/16,\\
 1/2,&x\geq17/16.
 \end{cases}
\]

This function is positive, continuous and nonincreasing. Set \(\varphi(x)=x^2\) for \(0<x\leq1\), and for \(x\geq1\) put

\[
 \varphi'(x)=2\exp\left(\int_1^x r(u)\,\frac{du}{u}\right),\qquad
 \varphi(x)=1+\int_1^x\varphi'(v)\,dv.
\]

The matching values at both junctions give a \(C^2\) function with \(\varphi'>0\), \(\varphi''=r\varphi'/x>0\). Near zero \(\varphi=x^2\); at infinity \(\varphi'(x)=C\sqrt{x}\) for a positive constant \(C\), so \(\varphi(x)\sim (2C/3)x^{3/2}\). Thus \(\varphi\) is a bijection satisfying the growth conditions. The quotient \(H_\varphi(x)=x/r(x)\) is superadditive, since \(1/r\) is nondecreasing. Explicitly,

\[
 \frac{x+y}{r(x+y)}\geq \frac{x}{r(x)}+\frac{y}{r(y)}.
\]

The curvature criterion proves concavity of \(\Phi\).

## The conjugate function and strict violation

Let \(B(x)=x\varphi'(x)-\varphi(x)\). It equals \(x^2>0\) for \(x\leq1\), and satisfies \(B'=x\varphi''>0\) afterwards. The parameter \(y=x/\varphi(x)\) is a \(C^2\) decreasing bijection, with derivative \(-B/\varphi^2<0\) and endpoint limits \(\infty,0\). By definition of star conjugation,

\[
 (\varphi^{-1})^*(1/\varphi(x))=y,\qquad
 \psi(y)=1/\varphi(x).
\]

The inverse function theorem and differentiation show

\[
 \psi'(y)=\frac{\varphi'(x)}{B(x)},\qquad
 \psi''(y)=\frac{\varphi''(x)\varphi(x)^3}{B(x)^3}>0.
\]

Indeed \(d\psi/dx=-\varphi'/\varphi^2\) and \(d(\varphi'/B)/dx=-\varphi''\varphi/B^2\). The growth conditions for \(\psi\) follow from \(\psi(y)/y=1/x\). The parameter formula for the ratio, equivalent to Matkowski's Remark 5.12, is

\[
 \frac{H_\psi(y)}{y}=\frac1{r(x)}
 \left(\frac{x\varphi'(x)}{\varphi(x)}-1\right)^2.
\]

When \(x\leq1\), \(y=1/x\geq1\) and \(\psi(y)=y^2\), so \(H_\psi(t)=t\) for \(t\geq1\).

On \(1\leq x\leq x_0\), integrating the logarithmic derivative gives

\[
 2\sqrt{x}\leq\varphi'(x)\leq2x,\qquad
 2x-1\leq\varphi(x)\leq x^2.
\]

In particular \(\varphi(x_0)>x_0\). The parameter \(y_0=x_0/\varphi(x_0)\) satisfies \(16/17\leq y_0<1\), hence \(2y_0>1\), while

\[
 \frac{x_0\varphi'(x_0)}{\varphi(x_0)}
 \geq \frac2{\sqrt{x_0}}\geq\frac{32}{17}.
\]

Since \(r(x_0)=1/2\), we have the exact strict estimate

\[
 \frac{H_\psi(y_0)}{y_0}
 \geq2(32/17-1)^2=450/289>1.
\]

But \(H_\psi(2y_0)=2y_0<2H_\psi(y_0)\). This violates superadditivity and, by the curvature criterion, joint concavity of \(\Psi\). Both numbered questions are therefore answered negatively. \(\square\)

## Related work

Matkowski's star transformation (Definition 3.1), Lemma 5.7, Proposition 5.8, and Remarks 5.12–5.13 establish the calculus ingredients. Example 5.9 provides a specific positive nonpower pair, not a universal result. The brief logarithmic-derivative switch constructed here supplies the counterexample. No other question in the paper, general classification, or measure-space criteria are claimed.

**AI Usage.** OpenAI Dot developed the counterexample, checked the formulas and rational bound, and drafted the proof.

**AI Reviewers.** A separate OpenAI researcher independently checked the exact primary statements, mathematical proof and scoped priority evidence; the coordinating OpenAI Dot also checked the mathematical proof. No formal proof-assistant verification is claimed.

