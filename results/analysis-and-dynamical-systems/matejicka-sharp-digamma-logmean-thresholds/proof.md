# The two sharp digamma thresholds in Matejíčka’s problem (2018)

Note 877. Alexey Kravatskiy. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

## Abstract

We prove that the sharp reverse-inequality cutoff in Matejíčka's digamma-mean problem equals the unique positive zero $c$ of $5\psi'(x)+3x\psi''(x)$. Alzer and Kwong (2023) established the root and the same sharp forward cutoff. Exact ratio comparisons and convexity give both interval signs without local Taylor expansion. The unique transition at each fixed ratio $q>1$ also follows from earlier results; we locate it in $(c/q,c)$.

Let $\psi=(\log\Gamma)'$ on $(0,\infty)$ and put

$$
L(a,b)=\frac{b-a}{\log b-\log a},\qquad
 D(a,b)=(b-L(a,b))\psi(b)+(L(a,b)-a)\psi(a)-(b-a)\psi(\sqrt{ab}).
$$

Chu, Zhang and Tang [2, p. 375, Theorem 1.1 and Conjecture 1.1] proved $D(a,b)>0$ for $b>a\ge2$ in 2008 and conjectured it for every $b>a>0$. Matejíčka refuted the conjecture and asked the following two-sided question: 

> Find the largest $b_0>0$ and the smallest $b_1>0$ such that
>
> $$
> 0<a<b\le b_0\ \Longrightarrow\ D(a,b)<0,\qquad
> 0<b_1\le a<b\ \Longrightarrow\ D(a,b)>0.
> $$
>
> [Matejíčka, Section 3.5, Open Problem 2, p. 11 (2018), paraphrased](https://link.springer.com/content/pdf/10.1186/s13660-018-1936-z.pdf#page=11).

Matejíčka [3, Note 1, p. 11] recorded $b_0\ge0.4$ and $b_1\le2$. Alzer and Kwong [1, Theorem 1.1, p. 3] found the sharp $b_1=c\approx0.5615594$. We prove the remaining sharp reverse threshold by an interval argument and give a different derivation of the forward sign.

**Theorem 1.** *Let $c>0$ be the unique positive zero of $5\psi'(c)+3c\psi''(c)$. The exact admissible values of the lower-scale cutoff are $b_0\in(0,c]$, and of the upper-scale cutoff are $b_1\in[c,\infty)$. Thus both best constants equal $c$. For every fixed $q>1$ the function $a\mapsto D(a,aq)$ has a unique positive zero in $(c/q,c)$, with negative values before it and positive values after it.*

*Proof.* Write $J(x)=5\psi'(x)+3x\psi''(x)$. Alzer and Kwong [1, pp. 4--5, Lemma 2.1] proved that $J$ has the unique positive zero $c$, is negative on $(0,c)$, and positive on $(c,\infty)$. We use this result, together with the classical integral for the trigamma function, explicitly given in [1, p. 14, before (3.1)]:

$$
\psi'(x)=\int_0^\infty e^{-xt}\frac{t}{1-e^{-t}}\,dt,\qquad x>0.
$$

The logarithmic-derivative definition and meromorphic continuation give smoothness on $(0,\infty)$ [4, Section 5.2(i), (5.2.1)--(5.2.2)]. The integral gives $\psi'>0$.

*The ratio of the two weights.* The following elementary comparison is the link between the logarithmic mean and the slope of $\psi$. Let $s=\log a$, $h=\frac12\log(b/a)>0$, and $r=e^h$. Then $a=e^s$, $b=e^{s+2h}$ and $\sqrt{ab}=e^{s+h}$. Set

$$
T(h)=\frac{r^2-1-2h}{2hr^2-r^2+1}.
$$

The numerator and denominator are positive: $e^{2h}>1+2h$, and $e^{-2h}>1-2h$. We claim

$$
e^{-2h/3}<T(h)<\frac{1+2e^{-h}}3.\tag{1}
$$

For the lower bound substitute $x=e^{2h/3}>1$, so $r^2=x^3$ and $2h=3\log x$. Clearing positive factors shows that this bound is equivalent to

$$
\log x<\frac{(x+1)(x^3-1)}{3(x+x^3)}.
$$

The right side minus the left vanishes at $1$ and has derivative $(x-1)^4(x^2+x+1)/(3x^2(x^2+1)^2)>0$ for $x>1$. For the upper bound clearing positive factors instead gives

$$
\frac{(r^2-1)(2r+1)}{r(r^2+2r+3)}<\log r.
$$

Again the right side minus the left vanishes at $1$, and its derivative is $(r-1)^3(r+1)(r+3)/(r(r^2+2r+3))^2>0$. This proves (1).

Define $F(s)=\psi(e^s)$ and $H(s)=F'(s)=e^s\psi'(e^s)>0$. Put

$$
\Delta_1=F(s+h)-F(s),\qquad \Delta_2=F(s+2h)-F(s+h).
$$

Both increments are positive. Substituting the logarithmic mean and grouping terms gives the exact identity

$$
D(e^s,e^{s+2h})=
\frac{e^s}{2h}(2hr^2-r^2+1)
\bigl(\Delta_2-T(h)\Delta_1\bigr).\tag{2}
$$

Thus it suffices to compare successive increments rather than the three digamma values directly.

*The small-argument sign.* Suppose first that $b\le c$. The identity

$$
H'(t)+\frac23H(t)=\frac{e^t}{3}J(e^t)
$$

shows that $t\mapsto e^{2t/3}H(t)$ is nonincreasing throughout $[s,s+2h]$. In particular, on $[s,s+h]$,

$$
H(t+h)\le e^{-2h/3}H(t).
$$

The derivative of $F(t+h)-e^{-2h/3}F(t)$ is therefore nonpositive there. Comparing its endpoint values gives $\Delta_2\le e^{-2h/3}\Delta_1$. Combining this with the strict lower bound in (1), positive $\Delta_1$, and (2) proves $D(a,b)<0$, including when $b=c$.

*The large-argument sign.* For the other sign, define $G(y)=\psi'(1/y)/y$ for $y>0$. A change of variable in the trigamma integral yields

$$
G(y)=\int_0^\infty e^{-t}k(ty)\,dt,
\qquad k(z)=\frac{z}{1-e^{-z}}.
$$

Since $e^{-z}\ge1-z$ and $e^z\ge1+z$, one has $1\le k(z)\le1+z$ for $z>0$. These bounds ensure integrability and positivity. Moreover,

$$
k''(z)=\frac{e^{-z}(z-2+(z+2)e^{-z})}{(1-e^{-z})^3}\ge0.
$$

Indeed, the numerator expression in parentheses vanishes at zero and has derivative $1-(z+1)e^{-z}\ge0$. Therefore $k$ is convex on $(0,\infty)$, and integrating its convexity inequality against the positive weight $e^{-t}$ proves the convexity of $G$.

Now suppose $a\ge c$. For $t\in[s,s+h]$ put $y=e^{-t}$ and $z=ye^{-h}<y$. The identity

$$
yG'(y)-\frac23 G(y)=-\frac{J(1/y)}{3y}
$$

and $1/y=e^t\ge c$ give $yG'(y)\le\frac23G(y)$. By convexity,

$$
G(z)\ge G(y)-(y-z)G'(y)
\ge\frac{1+2e^{-h}}3G(y).
$$

Using $H(t)=G(e^{-t})$ and comparing endpoint values of $F(t+h)-\frac{1+2e^{-h}}3F(t)$, this time a nondecreasing function, gives $\Delta_2\ge\frac{1+2e^{-h}}3\Delta_1$. The upper bound in (1) and (2) prove $D(a,b)>0$, including when $a=c$.

*Optimality and the transition at a fixed ratio.* These strict inequalities on both sides already prove optimality: any proposed $b_0>c$ fails at $a=c$, $b=b_0$, and any proposed positive $b_1<c$ fails at $a=b_1$, $b=c$. No limiting Taylor argument is needed. Thus the admissible lower cutoffs are precisely $(0,c]$, and the admissible upper cutoffs are precisely $[c,\infty)$.

Finally, for every fixed $q>1$, Alzer and Kwong [1, Section 3, p. 14, (3.1)] proved that $a\mapsto D(a,aq)/a$ is strictly increasing on $(0,\infty)$. It is continuous there and negative at $a=c/q$, positive at $a=c$. Hence it has exactly one zero between these two scales, with strict negative and positive signs on the respective sides. Multiplication by $a>0$ preserves these signs. ◻

## Related work and scope

The critical-root statement and exact positive cutoff are those of Alzer and Kwong [1, Lemma 2.1 and Theorem 1.1]; their strict monotonicity of the normalized dilation in [1, Section 3] and their positive sign, together with Matejíčka's small-scale bound, already imply the unique fixed-ratio sign transition. We use these earlier results explicitly. The exact small-scale cutoff additionally gives the interval $(c/q,c)$ for the transition. Our argument uses ordinary convexity of $G$ and the critical-sign derivative inequality rather than deriving a local expansion. The arithmetic-mean companion of [1, Theorem 1.2] is distinct from this geometric-mean reversal.

The companion [Note 616 (22 December 2026)](https://github.com/alexlegeartis/MathNotSlop/blob/f97b9521085daf2277cdb455b7ca9c3274bc6639/results/analysis/matejicka-digamma-comparison-thresholds/note.pdf) treats the same remaining cutoff via a normalized digamma-series comparison. This note gives a different interval argument for the same question.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/284274f600f7c00de1659f54a2834140a6632977/results/analysis-and-dynamical-systems/matejicka-sharp-digamma-logmean-thresholds/lean) verifies the exact cutoff statements, their sharpness and the fixed-ratio transition for the real digamma function $\psi=(\log\Gamma)'$. It uses four explicitly stated established inputs: twice continuous differentiability on the positive half-line from the classical digamma definition [4, Section 5.2(i)], the trigamma integral, the critical-root sign characterization, and strict normalized-dilation monotonicity from [1, p. 14 and Lemma 2.1]. The last input is used only for the fixed-ratio transition; neither interval inequality is assumed. The kernel convexity, integral substitution and integrability, ratio bounds, all endpoint signs and optimality are checked directly. All 12 modules were independently replayed successfully; the seven main axiom reports use standard Lean axioms, with the four established results stated as explicit premises.

Mathlib already defines the [complex digamma and proves meromorphicity and recurrence properties](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean#L34). This is related library groundwork, not a proof of the threshold statements or the four premises; its digamma module is not imported here.

## AI Usage

OpenAI Dot developed the proof and Lean code under Alexey Kravatskiy's direction.

## AI Reviewers

AI reviewers checked the sources, proof and formalization and independently replayed Lean. No human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/7ff3ceb9bd7623dfcf509f69f0f543a39c44d659/results/analysis-and-dynamical-systems/matejicka-sharp-digamma-logmean-thresholds/note.pdf) used a Taylor argument. We now use exact endpoint estimates and clarify the attribution. The conclusions are unchanged.

## References

1. Horst Alzer and Man Kam Kwong. Mean value inequalities for the digamma function. *Analysis Mathematica*, 49(1):1–17, 2023. [doi:10.1007/s10476-023-0206-6](https://doi.org/10.1007/s10476-023-0206-6)
2. Yuming Chu, Xiaoming Zhang, and Xiaomin Tang. [An elementary inequality for psi function](https://www.math.sinica.edu.tw/bulletins/20083/2008302.pdf). *Bulletin of the Institute of Mathematics, Academia Sinica (New Series)*, 3(3):373–380, 2008.
3. Ladislav Matejíčka. Notes on three conjectures involving the digamma and generalized digamma functions. *Journal of Inequalities and Applications*, 2018:Article 342, 2018. [doi:10.1186/s13660-018-1936-z](https://doi.org/10.1186/s13660-018-1936-z)
4. NIST Digital Library of Mathematical Functions. [Gamma function](https://dlmf.nist.gov/5.2). Chapter 5.
